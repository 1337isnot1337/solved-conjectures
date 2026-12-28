import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-!
# Vertex-transitive Seymour orientations

Every finite vertex-transitive orientation in which no vertex has more vertices at
directed distance two than out-neighbours is an iterated lexicographic product of
edgeless graphs, powers of directed cycles and vertex-transitive regular tournaments,
and conversely (`classification`, `secondSphere_eq_of_iterated`).

A digraph is a relation `A : V → V → Prop`, with `A x y` meaning an arc from `x` to `y`.
The reverse digraph is `flip A`. The sphere inequality used is the finite, oriented case
of Hamidoune's Theorem 5(i) (arXiv:0902.1680), proved here (`moser_bound`).

Also proved: the divisibility of fragment sizes (`fragment_divisibility`), the Cayley case
(`cayley_classification`) and the structure of vertex-transitive orientations with equality
in the directed girth bound for girth at least four (`girth_equality`).
-/

namespace TransitiveSpheres

open Finset
open scoped Classical

noncomputable section

universe u

variable {V : Type u}

/-! ## Definitions -/

/-- No loops and no pairs of opposite arcs. -/
def IsOrientation (A : V → V → Prop) : Prop := ∀ x y, A x y → ¬ A y x

/-- The automorphism group is transitive on vertices. -/
def IsVertexTransitive (A : V → V → Prop) : Prop := ∀ x y, ∃ e : A ≃r A, e x = y

/-- Lexicographic product: a copy of `H` at every vertex of `Q`, and all arcs from one
copy to another when `Q` has that arc. -/
def lexProd {α β : Type*} (Q : α → α → Prop) (H : β → β → Prop) : α × β → α × β → Prop :=
  fun a b => Q a.1 b.1 ∨ (a.1 = b.1 ∧ H a.2 b.2)

/-- The `k`th power of the directed cycle of length `n`: steps `1, …, k`. -/
def cyclePower (n k : ℕ) : ZMod n → ZMod n → Prop :=
  fun x y => ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ y = x + j

/-- A vertex-transitive regular tournament. -/
def IsRegularTournament (A : V → V → Prop) : Prop :=
  IsOrientation A ∧ IsVertexTransitive A ∧ (∀ x y, x ≠ y → A x y ∨ A y x) ∧
    ∃ d : ℕ, ∀ x, {y | A x y}.ncard = d ∧ {y | A y x}.ncard = d

/-- Iterated lexicographic products of finite edgeless graphs, powers of directed cycles
(`1 ≤ k`, `2 * k < n`) and vertex-transitive regular tournaments, up to isomorphism. -/
inductive IsIterated : ∀ {V : Type u}, (V → V → Prop) → Prop
  | edgeless {V : Type u} [Finite V] {A : V → V → Prop} (h : ∀ x y, ¬ A x y) : IsIterated A
  | cycle {V : Type u} {A : V → V → Prop} (n k : ℕ) (hk : 1 ≤ k) (hn : 2 * k < n)
      (e : V ≃ ZMod n) (h : ∀ x y, A x y ↔ cyclePower n k (e x) (e y)) : IsIterated A
  | tournament {V : Type u} [Finite V] {A : V → V → Prop} (h : IsRegularTournament A) :
      IsIterated A
  | lex {V α β : Type u} {A : V → V → Prop} {Q : α → α → Prop} {H : β → β → Prop}
      (hQ : IsIterated Q) (hH : IsIterated H) (e : V ≃ α × β)
      (h : ∀ x y, A x y ↔ lexProd Q H (e x) (e y)) : IsIterated A

/-- Reversal of an automorphism. -/
def flipIso {A : V → V → Prop} (e : A ≃r A) : flip A ≃r flip A :=
  ⟨e.toEquiv, fun {_ _} => e.map_rel_iff⟩

lemma IsOrientation.flip {A : V → V → Prop} (h : IsOrientation A) :
    IsOrientation (_root_.flip A) := fun x y hxy => h y x hxy

lemma IsVertexTransitive.flip {A : V → V → Prop} (h : IsVertexTransitive A) :
    IsVertexTransitive (_root_.flip A) := fun x y => by
  obtain ⟨e, he⟩ := h x y
  exact ⟨flipIso e, he⟩

lemma IsOrientation.irrefl {A : V → V → Prop} (h : IsOrientation A) (x : V) : ¬ A x x :=
  fun hx => h x x hx hx

/-- The class of iterated products is closed under reversal. -/
lemma IsIterated.reverse {V : Type u} {A : V → V → Prop} (h : IsIterated A) :
    IsIterated (flip A) := by
  induction h with
  | edgeless h => exact .edgeless fun x y => h y x
  | @cycle V A n k hk hn e h =>
    refine .cycle n k hk hn (e.trans (Equiv.neg _)) fun x y => ?_
    change A y x ↔ _
    rw [h]
    constructor <;> rintro ⟨j, h1, h2, h3⟩ <;> refine ⟨j, h1, h2, ?_⟩
    · simp only [Equiv.trans_apply, Equiv.neg_apply]; rw [h3]; ring
    · simp only [Equiv.trans_apply, Equiv.neg_apply] at h3; linear_combination h3
  | tournament h =>
    obtain ⟨h1, h2, h3, d, h4⟩ := h
    exact .tournament ⟨h1.flip, h2.flip, fun x y hxy => (h3 x y hxy).symm, d,
      fun x => ⟨(h4 x).2, (h4 x).1⟩⟩
  | @lex V α β A Q H _ _ e h ihQ ihH =>
    refine .lex ihQ ihH e fun x y => ?_
    change A y x ↔ _
    rw [h]
    simp only [lexProd, flip, eq_comm]

/-! ## Spheres -/

variable [Fintype V]

/-- Open out-neighbourhood. -/
def out (A : V → V → Prop) (x : V) : Finset V := univ.filter (fun y => A x y)

/-- Closed out-neighbourhood of a set. -/
def F (A : V → V → Prop) (X : Finset V) : Finset V := X ∪ X.biUnion (out A)

/-- The vertices at directed distance exactly two from `x`. -/
def secondSphere (A : V → V → Prop) (x : V) : Finset V :=
  univ.filter (fun z => z ≠ x ∧ ¬ A x z ∧ ∃ y, A x y ∧ A y z)

/-- The size of the boundary of `X`. -/
def bd (A : V → V → Prop) (X : Finset V) : ℕ := (F A X \ X).card

variable {A : V → V → Prop}

@[simp] lemma mem_out {x y : V} : y ∈ out A x ↔ A x y := by simp [out]

lemma mem_F {X : Finset V} {z : V} : z ∈ F A X ↔ z ∈ X ∨ ∃ x ∈ X, A x z := by simp [F]

lemma subset_F (X : Finset V) : X ⊆ F A X := subset_union_left

lemma F_mono {X Y : Finset V} (h : X ⊆ Y) : F A X ⊆ F A Y := by
  intro z hz
  rcases mem_F.1 hz with hz | ⟨x, hx, ha⟩
  · exact mem_F.2 (.inl (h hz))
  · exact mem_F.2 (.inr ⟨x, h hx, ha⟩)

lemma F_union (X Y : Finset V) : F A (X ∪ Y) = F A X ∪ F A Y := by
  ext z
  simp only [mem_F, mem_union]
  constructor
  · rintro ((h | h) | ⟨x, h | h, ha⟩)
    exacts [.inl (.inl h), .inr (.inl h), .inl (.inr ⟨x, h, ha⟩), .inr (.inr ⟨x, h, ha⟩)]
  · rintro ((h | ⟨x, h, ha⟩) | (h | ⟨x, h, ha⟩))
    exacts [.inl (.inl h), .inr ⟨x, .inl h, ha⟩, .inl (.inr h), .inr ⟨x, .inr h, ha⟩]

lemma card_F (X : Finset V) : (F A X).card = X.card + bd A X := by
  have := card_sdiff_add_card_eq_card (subset_F (A := A) X)
  unfold bd; omega

lemma F_singleton (x : V) : F A {x} = insert x (out A x) := by
  ext z; simp [mem_F]

lemma card_F_singleton (hA : IsOrientation A) (x : V) :
    (F A {x}).card = (out A x).card + 1 := by
  rw [F_singleton, card_insert_of_notMem]
  simpa using hA.irrefl x

lemma bd_submodular (X Y : Finset V) :
    bd A (X ∪ Y) + bd A (X ∩ Y) ≤ bd A X + bd A Y := by
  have h1 := card_F (A := A) (X ∪ Y)
  have h2 := card_F (A := A) (X ∩ Y)
  have h3 := card_F (A := A) X
  have h4 := card_F (A := A) Y
  have h5 := card_union_add_card_inter X Y
  have h6 := card_union_add_card_inter (F A X) (F A Y)
  rw [← F_union] at h6
  have h7 : (F A (X ∩ Y)).card ≤ (F A X ∩ F A Y).card :=
    card_le_card (subset_inter (F_mono inter_subset_left) (F_mono inter_subset_right))
  omega

/-! ## Automorphisms and degrees -/

/-- Image of a vertex set under an automorphism. -/
abbrev img (e : A ≃r A) (X : Finset V) : Finset V := X.map e.toEquiv.toEmbedding

omit [Fintype V] in
lemma mem_img {e : A ≃r A} {X : Finset V} {z : V} : z ∈ img e X ↔ e.symm z ∈ X := by
  rw [img, mem_map_equiv]; rfl

omit [Fintype V] in
@[simp] lemma apply_mem_img {e : A ≃r A} {X : Finset V} {z : V} : e z ∈ img e X ↔ z ∈ X := by
  rw [mem_img, e.symm_apply_apply]

omit [Fintype V] in
lemma iso_symm_iff (e : A ≃r A) (x y : V) : A x (e.symm y) ↔ A (e x) y := by
  have h := e.map_rel_iff (a := x) (b := e.symm y)
  rw [e.apply_symm_apply] at h
  exact h.symm

lemma out_img (e : A ≃r A) (x : V) : out A (e x) = img e (out A x) := by
  ext z; rw [mem_img, mem_out, mem_out]; exact (iso_symm_iff e x z).symm

lemma F_img (e : A ≃r A) (X : Finset V) : F A (img e X) = img e (F A X) := by
  ext z
  obtain ⟨w, rfl⟩ := e.surjective z
  rw [apply_mem_img, mem_F, mem_F, apply_mem_img]
  apply or_congr_right
  constructor
  · rintro ⟨x, hx, ha⟩
    obtain ⟨y, rfl⟩ := e.surjective x
    exact ⟨y, apply_mem_img.1 hx, e.map_rel_iff.1 ha⟩
  · rintro ⟨x, hx, ha⟩
    exact ⟨e x, apply_mem_img.2 hx, e.map_rel_iff.2 ha⟩

lemma bd_img (e : A ≃r A) (X : Finset V) : bd A (img e X) = bd A X := by
  have h1 := card_F (A := A) (img e X)
  have h2 := card_F (A := A) X
  rw [F_img, show (img e (F A X)).card = (F A X).card from card_map _,
    show (img e X).card = X.card from card_map _] at h1
  omega

lemma sum_card_filter_comm (R : V → V → Prop) :
    ∑ x, (univ.filter (fun y => R x y)).card = ∑ y, (univ.filter (fun x => R x y)).card := by
  simp only [card_filter]
  exact sum_comm

lemma sum_card_comm (S : V → Finset V) :
    ∑ x, (S x).card = ∑ y, (univ.filter (fun x => y ∈ S x)).card := by
  have h := sum_card_filter_comm (fun x y => y ∈ S x)
  convert h using 3 with x
  · ext; simp
  · congr

/-- In a finite vertex-transitive digraph every in-degree equals every out-degree. -/
lemma degree_eq (hv : IsVertexTransitive A) (x y : V) :
    (out A x).card = (out A y).card ∧ (out (flip A) y).card = (out A x).card := by
  have c : ∀ (B : V → V → Prop), IsVertexTransitive B → ∀ a b, (out B a).card = (out B b).card := by
    intro B hB a b
    obtain ⟨e, rfl⟩ := hB a b
    rw [out_img, img, card_map]
  refine ⟨c A hv x y, ?_⟩
  have h := sum_card_filter_comm A
  have h1 : ∑ a, (out A a).card = ∑ _a : V, (out A x).card := sum_congr rfl fun a _ => c A hv a x
  have h2 : ∑ a, (out (flip A) a).card = ∑ _a : V, (out (flip A) y).card :=
    sum_congr rfl fun a _ => c _ hv.flip a y
  have h3 : ∑ a, (out A a).card = ∑ a, (out (flip A) a).card := h
  rw [h1, h2] at h3
  simp only [sum_const, smul_eq_mul] at h3
  have : 0 < (univ : Finset V).card := card_pos.2 ⟨x, mem_univ _⟩
  exact (Nat.eq_of_mul_eq_mul_left this h3).symm

lemma exists_degree (hv : IsVertexTransitive A) [Nonempty V] :
    ∃ d, (∀ x, (out A x).card = d) ∧ ∀ x, (out (flip A) x).card = d := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact ⟨(out A v).card, fun x => (degree_eq hv x v).1, fun x => (degree_eq hv v x).2⟩

/-! ## The sphere inequality -/

/-- Hamidoune's Theorem 5(i) for finite orientations: if `B` contains `v` and no
in-neighbour of `v`, then the boundary of `B` is at least the degree. -/
theorem moser_bound (hA : IsOrientation A) (hv : IsVertexTransitive A) {d : ℕ}
    (hd : ∀ x, (out A x).card = d) {v : V} {B : Finset V} (hvB : v ∈ B)
    (hB : ∀ b ∈ B, ¬ A b v) : d ≤ bd A B := by
  let M : V → Finset V → Prop := fun w X => w ∈ X ∧ ∀ b ∈ X, ¬ A b w
  have hsing : ∀ w, M w {w} := fun w => ⟨mem_singleton_self _, fun b hb => by
    rw [mem_singleton.1 hb]; exact hA.irrefl w⟩
  have hex : ∀ w, ∃ X, M w X ∧ (∀ Y, M w Y → bd A X ≤ bd A Y) ∧
      ∀ Y, M w Y → bd A Y = bd A X → X.card ≤ Y.card := by
    intro w
    obtain ⟨X, hX, hmin⟩ := exists_min_image (univ.filter (M w))
      (fun X => toLex (bd A X, X.card)) ⟨{w}, mem_filter.2 ⟨mem_univ _, hsing w⟩⟩
    refine ⟨X, (mem_filter.1 hX).2, fun Y hY => ?_, fun Y hY he => ?_⟩
    · have := Prod.Lex.toLex_le_toLex.1 (hmin Y (mem_filter.2 ⟨mem_univ _, hY⟩))
      omega
    · have := Prod.Lex.toLex_le_toLex.1 (hmin Y (mem_filter.2 ⟨mem_univ _, hY⟩))
      omega
  choose K hKM hKmin hKcard using hex
  have htrans : ∀ a b, bd A (K b) ≤ bd A (K a) ∧ (K b).card ≤ (K a).card := by
    have step : ∀ a b, ∃ Y, M b Y ∧ bd A Y = bd A (K a) ∧ Y.card = (K a).card := by
      intro a b
      obtain ⟨e, rfl⟩ := hv a b
      refine ⟨img e (K a), ⟨apply_mem_img.2 (hKM a).1, fun c hc => ?_⟩, bd_img e _, card_map _⟩
      obtain ⟨c', rfl⟩ := e.surjective c
      rw [e.map_rel_iff]
      exact (hKM a).2 c' (apply_mem_img.1 hc)
    have le : ∀ a b, bd A (K b) ≤ bd A (K a) := by
      intro a b
      obtain ⟨Y, hY, h1, _⟩ := step a b
      exact h1 ▸ hKmin b Y hY
    intro a b
    obtain ⟨Y, hY, h1, h2⟩ := step a b
    exact ⟨le a b, h2 ▸ hKcard b Y hY (h1.trans (le_antisymm (le b a) (le a b)))⟩
  have hsum : ∑ u, (out A u ∩ K u).card =
      ∑ u, (univ.filter (fun y => A y u ∧ u ∈ K y)).card := by
    have : ∀ u, out A u ∩ K u = univ.filter (fun y => A u y ∧ y ∈ K u) := by
      intro u; ext z; simp
    simp only [this]
    convert sum_card_filter_comm (fun u y => A u y ∧ y ∈ K u)
  obtain ⟨u, -, hu'⟩ := exists_le_of_sum_le ⟨v, mem_univ v⟩ hsum.le
  have hu : (out A u ∩ K u).card ≤ (univ.filter (fun y => A y u ∧ u ∈ K y)).card := hu'
  have hΘ : univ.filter (fun y => A y u ∧ u ∈ K y) ⊆ (F A (K u) \ K u) \ out A u := by
    intro y hy
    obtain ⟨-, hyu, huy⟩ := mem_filter.1 hy
    have hyK : y ∉ K u := fun h => (hKM u).2 y h hyu
    refine mem_sdiff.2 ⟨mem_sdiff.2 ⟨?_, hyK⟩, by simpa using hA y u hyu⟩
    by_contra hyF
    have hU : M y (K u ∪ K y) := by
      refine ⟨mem_union_right _ (hKM y).1, fun b hb hby => ?_⟩
      rcases mem_union.1 hb with hb | hb
      · exact hyF (mem_F.2 (.inr ⟨b, hb, hby⟩))
      · exact (hKM y).2 b hb hby
    have hI : M u (K u ∩ K y) :=
      ⟨mem_inter.2 ⟨(hKM u).1, huy⟩, fun b hb => (hKM u).2 b (mem_inter.1 hb).1⟩
    have h1 := hKmin y _ hU
    have h2 := hKmin u _ hI
    have h3 := bd_submodular (A := A) (K u) (K y)
    have h4 := (htrans u y).1
    have h5 := hKcard u _ hI (by omega)
    have h6 : K u ∩ K y = K u := eq_of_subset_of_card_le inter_subset_left h5
    have h7 : K u = K y :=
      eq_of_subset_of_card_le (h6 ▸ inter_subset_right) (htrans u y).2
    exact hyK (h7 ▸ (hKM y).1)
  have h1 : (univ.filter (fun y => A y u ∧ u ∈ K y)) ∪ (out A u \ K u) ⊆ F A (K u) \ K u := by
    refine union_subset (hΘ.trans sdiff_subset) fun z hz => ?_
    obtain ⟨hz1, hz2⟩ := mem_sdiff.1 hz
    exact mem_sdiff.2 ⟨mem_F.2 (.inr ⟨u, (hKM u).1, mem_out.1 hz1⟩), hz2⟩
  have h2 : Disjoint (univ.filter (fun y => A y u ∧ u ∈ K y)) (out A u \ K u) :=
    disjoint_left.2 fun z hz hz' => (mem_sdiff.1 (hΘ hz)).2 (mem_sdiff.1 hz').1
  have h3 := card_le_card h1
  rw [card_union_of_disjoint h2] at h3
  have h4 := card_sdiff_add_card_inter (out A u) (K u)
  have h5 := (htrans v u).1
  have h6 := hKmin v B ⟨hvB, hB⟩
  have h7 := hd u
  unfold bd at h5 h6 ⊢
  omega

/-- The closed ball of radius two has at least `2 * d + 1` vertices. -/
theorem two_ball_bound (hA : IsOrientation A) (hv : IsVertexTransitive A) {d : ℕ}
    (hd : ∀ x, (out A x).card = d) (x : V) : 2 * d + 1 ≤ (F A (F A {x})).card := by
  have h := moser_bound hA hv hd (v := x) (B := F A {x}) (subset_F _ (mem_singleton_self _))
    (fun b hb hbx => by
      rw [F_singleton] at hb
      rcases mem_insert.1 hb with rfl | hb
      · exact hA.irrefl _ hbx
      · exact hA _ _ (mem_out.1 hb) hbx)
  have h1 := card_F (A := A) (F A {x})
  have h2 := card_F_singleton hA x
  have h3 := hd x
  omega

/-- Tightness through distance two, in terms of closed balls. -/
def Tight (A : V → V → Prop) (d : ℕ) : Prop := ∀ x, (F A (F A {x})).card = 2 * d + 1

lemma secondSphere_eq (x : V) : secondSphere A x = F A (F A {x}) \ F A {x} := by
  ext z
  rw [secondSphere, mem_filter, mem_sdiff, mem_F (X := F A {x}), F_singleton]
  simp only [mem_univ, true_and, mem_insert, mem_out, not_or]
  constructor
  · rintro ⟨h1, h2, y, h3, h4⟩
    exact ⟨.inr ⟨y, .inr h3, h4⟩, h1, h2⟩
  · rintro ⟨h | ⟨y, rfl | h3, h4⟩, h1, h2⟩
    · exact absurd h (not_or.2 ⟨h1, h2⟩)
    · exact absurd h4 h2
    · exact ⟨h1, h2, y, h3, h4⟩

lemma card_secondSphere (hA : IsOrientation A) (x : V) :
    (secondSphere A x).card + (out A x).card + 1 = (F A (F A {x})).card := by
  rw [secondSphere_eq, add_assoc, ← card_F_singleton hA]
  exact card_sdiff_add_card_eq_card (subset_F _)

/-- Every second sphere of a vertex-transitive orientation is at least as large as the
out-neighbourhood. -/
theorem card_out_le_card_secondSphere (hA : IsOrientation A) (hv : IsVertexTransitive A) (x : V) :
    (out A x).card ≤ (secondSphere A x).card := by
  have h1 := two_ball_bound hA hv (fun y => (degree_eq hv y x).1) x
  have h2 := card_secondSphere hA x
  omega

lemma tight_of_seymour (hA : IsOrientation A) (hv : IsVertexTransitive A) {d : ℕ}
    (hd : ∀ x, (out A x).card = d) (hs : ∀ x, (secondSphere A x).card ≤ (out A x).card) :
    Tight A d := by
  intro x
  have h1 := two_ball_bound hA hv hd x
  have h2 := card_secondSphere hA x
  have h3 := hs x
  have h4 := hd x
  omega

lemma mem_two_ball {x z : V} :
    z ∈ F A (F A {x}) ↔ x ∈ F (flip A) (F (flip A) {z}) := by
  have key : ∀ (B : V → V → Prop) (a c : V),
      c ∈ F B (F B {a}) ↔ c = a ∨ B a c ∨ ∃ y, B a y ∧ B y c := by
    intro B a c
    rw [mem_F, F_singleton]
    simp only [mem_insert, mem_out]
    constructor
    · rintro ((h | h) | ⟨y, rfl | h, h'⟩)
      exacts [.inl h, .inr (.inl h), .inr (.inl h'), .inr (.inr ⟨y, h, h'⟩)]
    · rintro (h | h | ⟨y, h, h'⟩)
      exacts [.inl (.inl h), .inl (.inr h), .inr ⟨y, .inr h, h'⟩]
  rw [key, key]
  simp only [flip]
  refine or_congr eq_comm (or_congr_right (exists_congr fun y => and_comm))

lemma tight_flip (hA : IsOrientation A) (hv : IsVertexTransitive A) {d : ℕ}
    (hd : ∀ x, (out A x).card = d) (ht : Tight (flip A) d) : Tight A d := by
  have hsum : ∑ x, (F A (F A {x})).card = ∑ _x : V, (2 * d + 1) := by
    have h : ∑ x, (F A (F A {x})).card =
        ∑ z, (univ.filter (fun x => z ∈ F A (F A {x}))).card := by
      exact sum_card_comm _
    rw [h]
    refine sum_congr rfl fun z _ => ?_
    have : univ.filter (fun x => z ∈ F A (F A {x})) = F (flip A) (F (flip A) {z}) := by
      ext x; simp [mem_two_ball (A := A)]
    rw [this, ht z]
  intro x
  exact ((sum_eq_sum_iff_of_le fun y _ => two_ball_bound hA hv hd y).1 hsum.symm x
    (mem_univ _)).symm

/-! ## Invariant partitions -/

/-- The class of `x`. -/
def cls (r : Setoid V) (x : V) : Finset V := univ.filter (fun y => r x y)

/-- The partition is preserved by every automorphism. -/
def Inv (A : V → V → Prop) (r : Setoid V) : Prop := ∀ (e : A ≃r A) x y, r (e x) (e y) ↔ r x y

/-- A union of classes. -/
def Saturated (r : Setoid V) (X : Finset V) : Prop := ∀ x ∈ X, ∀ y, r x y → y ∈ X

@[simp] lemma mem_cls {r : Setoid V} {x y : V} : y ∈ cls r x ↔ r x y := by simp [cls]

lemma self_mem_cls (r : Setoid V) (x : V) : x ∈ cls r x := mem_cls.2 (r.refl' x)

lemma cls_eq {r : Setoid V} {x y : V} (h : r x y) : cls r x = cls r y := by
  ext z
  simp only [mem_cls]
  exact ⟨fun hz => r.trans' (r.symm' h) hz, fun hz => r.trans' h hz⟩

lemma cls_img {r : Setoid V} (hr : Inv A r) (e : A ≃r A) (x : V) :
    cls r (e x) = img e (cls r x) := by
  ext z
  obtain ⟨w, rfl⟩ := e.surjective z
  rw [apply_mem_img, mem_cls, mem_cls, hr]

lemma card_cls {r : Setoid V} (hv : IsVertexTransitive A) (hr : Inv A r) (x y : V) :
    (cls r x).card = (cls r y).card := by
  obtain ⟨e, rfl⟩ := hv x y
  rw [cls_img hr, img, card_map]

lemma Saturated.dvd {r : Setoid V} {h : ℕ} (hc : ∀ x, (cls r x).card = h) {X : Finset V}
    (hX : Saturated r X) : h ∣ X.card := by
  induction X using Finset.strongInduction with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    have hsub : cls r x ⊆ X := fun y hy => hX x hx y (mem_cls.1 hy)
    have hlt : X \ cls r x ⊂ X :=
      sdiff_ssubset hsub ⟨x, self_mem_cls r x⟩
    have hs : Saturated r (X \ cls r x) := by
      intro a ha b hab
      obtain ⟨ha1, ha2⟩ := mem_sdiff.1 ha
      refine mem_sdiff.2 ⟨hX a ha1 b hab, fun hb => ?_⟩
      exact ha2 (mem_cls.2 (r.trans' (mem_cls.1 hb) (r.symm' hab)))
    have h1 := ih _ hlt hs
    have h2 := card_sdiff_add_card_eq_card hsub
    rw [hc x] at h2
    rw [← h2]
    exact dvd_add h1 dvd_rfl

/-- Incidence count: each vertex lies in the boundary of the classes of as many vertices
as the boundary of a class has, and this number is divisible by the class size. -/
lemma incidence {r : Setoid V} (hv : IsVertexTransitive A) (hr : Inv A r) {h L : ℕ}
    (hc : ∀ x, (cls r x).card = h) (hL : ∀ x, bd A (cls r x) = L) (v : V) :
    (univ.filter (fun x => v ∈ F A (cls r x) \ cls r x)).card = L ∧ h ∣ L := by
  set S : V → Finset V := fun v => univ.filter (fun x => v ∈ F A (cls r x) \ cls r x) with hS
  have hconst : ∀ w, (S w).card = (S v).card := by
    intro w
    obtain ⟨e, rfl⟩ := hv v w
    have : S (e v) = img e (S v) := by
      ext z
      obtain ⟨x, rfl⟩ := e.surjective z
      simp only [hS, apply_mem_img, mem_filter, mem_univ, true_and, mem_sdiff, cls_img hr,
        F_img]
    rw [this, img, card_map]
  have hsum : ∑ x, (F A (cls r x) \ cls r x).card = ∑ w, (S w).card := by
    exact sum_card_comm _
  have h1 : ∑ x, (F A (cls r x) \ cls r x).card = ∑ _x : V, L := sum_congr rfl fun x _ => hL x
  have h2 : ∑ w, (S w).card = ∑ _w : V, (S v).card := sum_congr rfl fun w _ => hconst w
  rw [h1, h2] at hsum
  simp only [sum_const, smul_eq_mul] at hsum
  have hpos : 0 < (univ : Finset V).card := card_pos.2 ⟨v, mem_univ _⟩
  have h3 : (S v).card = L := (Nat.eq_of_mul_eq_mul_left hpos hsum).symm
  refine ⟨h3, h3 ▸ Saturated.dvd hc fun x hx y hxy => ?_⟩
  simp only [hS, mem_filter, mem_univ, true_and] at hx ⊢
  rwa [← cls_eq hxy]

/-- The digraph induced on the class of `v`. -/
def sub (A : V → V → Prop) (r : Setoid V) (v : V) : {z // r v z} → {z // r v z} → Prop :=
  fun a b => A a.1 b.1

omit [Fintype V] in
lemma sub_orientation (hA : IsOrientation A) (r : Setoid V) (v : V) :
    IsOrientation (sub A r v) := fun x y h => hA x.1 y.1 h

omit [Fintype V] in
/-- An automorphism which moves a member of a class to a member preserves the class. -/
lemma cls_stable {r : Setoid V} (hr : Inv A r) {v a b : V} (ha : r v a) (e : A ≃r A)
    (hab : e a = b) (hb : r v b) (z : V) : r v (e z) ↔ r v z := by
  have h1 : r b (e z) ↔ r a z := hab ▸ hr e a z
  constructor
  · intro h
    exact r.trans' ha (h1.1 (r.trans' (r.symm' hb) h))
  · intro h
    exact r.trans' hb (h1.2 (r.trans' (r.symm' ha) h))

omit [Fintype V] in
lemma sub_transitive {r : Setoid V} (hv : IsVertexTransitive A) (hr : Inv A r) (v : V) :
    IsVertexTransitive (sub A r v) := by
  intro x y
  obtain ⟨e, he⟩ := hv x.1 y.1
  have hs := cls_stable hr x.2 e he y.2
  refine ⟨⟨e.toEquiv.subtypeEquiv (p := fun z => r v z) (q := fun z => r v z)
    (fun z => (hs z).symm), fun {a b} => e.map_rel_iff⟩, Subtype.ext he⟩

lemma card_out_sub (r : Setoid V) (v : V) (x : {z // r v z}) :
    (out (sub A r v) x).card = (out A x.1 ∩ cls r x.1).card := by
  rw [← card_map (Function.Embedding.subtype _)]
  congr 1
  ext z
  simp only [mem_map, mem_out, sub, Function.Embedding.subtype_apply, mem_inter, mem_cls]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨ha, r.trans' (r.symm' x.2) a.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨z, r.trans' x.2 h2⟩, h1, rfl⟩

omit [Fintype V] in
lemma Inv.flip {r : Setoid V} (hr : Inv A r) : Inv (_root_.flip A) r :=
  fun e x y => hr (flipIso (A := _root_.flip A) e) x y

/-- The common internal degree of the classes, in both directions. -/
lemma sub_degree {r : Setoid V} (hA : IsOrientation A) (hv : IsVertexTransitive A)
    (hr : Inv A r) (v : V) :
    ∃ b, (∀ x, (out A x ∩ cls r x).card = b) ∧ (∀ x, (out (flip A) x ∩ cls r x).card = b) ∧
      2 * b + 1 ≤ (cls r v).card := by
  have : Nonempty {z // r v z} := ⟨⟨v, r.refl' v⟩⟩
  obtain ⟨b, hb, hb'⟩ := exists_degree (sub_transitive hv hr v)
  have hb0 : (out A v ∩ cls r v).card = b := (card_out_sub r v ⟨v, r.refl' v⟩).symm.trans (hb _)
  have hb1 : (out (flip A) v ∩ cls r v).card = b :=
    (card_out_sub (A := flip A) r v ⟨v, r.refl' v⟩).symm.trans (hb' _)
  have trans : ∀ (B : V → V → Prop), IsVertexTransitive A → (∀ e : A ≃r A, ∀ x,
      out B (e x) = img e (out B x)) → ∀ x, (out B x ∩ cls r x).card = (out B v ∩ cls r v).card := by
    intro B hv' hB x
    obtain ⟨e, rfl⟩ := hv' v x
    rw [hB, cls_img hr, img, img, ← map_inter, card_map]
  refine ⟨b, fun x => (trans A hv (fun e x => out_img e x) x).trans hb0,
    fun x => (trans (flip A) hv (fun e x => out_img (flipIso e) x) x).trans hb1, ?_⟩
  have h1 : insert v ((out A v ∩ cls r v) ∪ (out (flip A) v ∩ cls r v)) ⊆ cls r v :=
    insert_subset (self_mem_cls r v) (union_subset inter_subset_right inter_subset_right)
  have h2 : Disjoint (out A v ∩ cls r v) (out (flip A) v ∩ cls r v) := by
    refine disjoint_left.2 fun z hz hz' => ?_
    have h1 : A v z := mem_out.1 (mem_inter.1 hz).1
    have h2 : A z v := (mem_out (A := flip A)).1 (mem_inter.1 hz').1
    exact hA _ _ h1 h2
  have h3 : v ∉ (out A v ∩ cls r v) ∪ (out (flip A) v ∩ cls r v) := by
    simp only [mem_union, mem_inter, mem_out, flip]
    rintro (h | h) <;> exact hA.irrefl v h.1
  have h4 := card_le_card h1
  rw [card_insert_of_notMem h3, card_union_of_disjoint h2, hb0, hb1] at h4
  omega

omit [Fintype V] in
/-- A partition with all arcs between two classes present or absent in blocks gives a
lexicographic product of the quotient and a class. -/
lemma iterated_of_blocks {r : Setoid V} (hv : IsVertexTransitive A) (hr : Inv A r)
    {Q : Quotient r → Quotient r → Prop}
    (hQ : ∀ x y, Q (Quotient.mk r x) (Quotient.mk r y) ↔ ¬ r x y ∧ A x y)
    (v : V) (hQi : IsIterated Q) (hHi : IsIterated (sub A r v)) : IsIterated A := by
  have key : ∀ q : Quotient r, ∃ e : A ≃r A, Quotient.mk r (e v) = q := by
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
      obtain ⟨e, he⟩ := hv v x
      exact ⟨e, by rw [he]⟩
  choose E hE using key
  have hrel : ∀ x, r (E (Quotient.mk r x) v) x := fun x => Quotient.exact (hE _)
  have hmem : ∀ x, r v ((E (Quotient.mk r x)).symm x) := by
    intro x
    have := (hr (E (Quotient.mk r x)) v ((E (Quotient.mk r x)).symm x))
    rw [RelIso.apply_symm_apply] at this
    exact this.1 (hrel x)
  have hfwd : ∀ (q : Quotient r) (z : {z // r v z}), Quotient.mk r (E q z.1) = q := by
    intro q z
    exact (Quotient.sound (r.symm' ((hr (E q) v z.1).2 z.2))).trans (hE q)
  let φ : V ≃ Quotient r × {z // r v z} :=
    { toFun := fun x => (Quotient.mk r x, ⟨(E (Quotient.mk r x)).symm x, hmem x⟩)
      invFun := fun p => E p.1 p.2.1
      left_inv := fun x => RelIso.apply_symm_apply _ _
      right_inv := fun p => by
        refine Prod.ext (hfwd p.1 p.2) (Subtype.ext ?_)
        change (E (Quotient.mk r (E p.1 p.2.1))).symm (E p.1 p.2.1) = p.2.1
        rw [hfwd, RelIso.symm_apply_apply] }
  refine .lex hQi hHi φ fun x y => ?_
  change A x y ↔ Q (Quotient.mk r x) (Quotient.mk r y) ∨ (Quotient.mk r x = Quotient.mk r y ∧
    A ((E (Quotient.mk r x)).symm x) ((E (Quotient.mk r y)).symm y))
  rw [hQ]
  by_cases h : r x y
  · have e : Quotient.mk r x = Quotient.mk r y := Quotient.sound h
    rw [← e]
    simp only [h, not_true, false_and, true_and, false_or]
    exact (RelIso.map_rel_iff (E (Quotient.mk r x)).symm).symm
  · have e : Quotient.mk r x ≠ Quotient.mk r y := fun e => h (Quotient.exact e)
    simp [h, e]

/-! ## Strong connectivity and fragments -/

/-- No arc leaves `X`. -/
def Closed (A : V → V → Prop) (X : Finset V) : Prop := ∀ x ∈ X, ∀ y, A x y → y ∈ X

/-- Strong connectivity. -/
def Strong (A : V → V → Prop) : Prop := ∀ X : Finset V, X.Nonempty → Closed A X → X = univ

lemma Strong.flip (h : Strong A) : Strong (_root_.flip A) := by
  intro X hX hc
  by_contra hne
  have h1 : Closed A Xᶜ := by
    intro x hx y hxy
    rw [mem_compl] at hx ⊢
    exact fun hy => hx (hc y hy x hxy)
  have h2 : Xᶜ.Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, compl_eq_empty_iff]; exact hne
  have h3 := h Xᶜ h2 h1
  rw [compl_eq_univ_iff] at h3
  exact hX.ne_empty h3

/-- Nonempty sets whose closed out-neighbourhood is not everything. -/
def Adm (A : V → V → Prop) (X : Finset V) : Prop := X.Nonempty ∧ F A X ≠ univ

/-- `k` bounds the boundary of admissible sets in both directions. -/
def MinB (A : V → V → Prop) (k : ℕ) : Prop :=
  (∀ X, Adm A X → k ≤ bd A X) ∧ ∀ X, Adm (flip A) X → k ≤ bd (flip A) X

/-- An admissible set with minimum boundary. -/
def Frag (A : V → V → Prop) (k : ℕ) (X : Finset V) : Prop := Adm A X ∧ bd A X = k

lemma MinB.flip {k : ℕ} (h : MinB A k) : MinB (_root_.flip A) k := ⟨h.2, h.1⟩

lemma exterior {X : Finset V} (h : Adm A X) :
    Adm (flip A) (F A X)ᶜ ∧ F (flip A) (F A X)ᶜ ⊆ Xᶜ ∧ bd (flip A) (F A X)ᶜ ≤ bd A X := by
  have hsub : F (flip A) (F A X)ᶜ ⊆ Xᶜ := by
    intro z hz
    rw [mem_compl]
    intro hzX
    rcases mem_F.1 hz with hz | ⟨y, hy, hyz⟩
    · exact mem_compl.1 hz (subset_F _ hzX)
    · exact mem_compl.1 hy (mem_F.2 (.inr ⟨z, hzX, hyz⟩))
  refine ⟨⟨?_, fun hu => ?_⟩, hsub, ?_⟩
  · rw [nonempty_iff_ne_empty, Ne, compl_eq_empty_iff]; exact h.2
  · obtain ⟨x, hx⟩ := h.1
    exact mem_compl.1 (hsub (hu ▸ mem_univ x)) hx
  · refine card_le_card fun z hz => ?_
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hz
    have := mem_compl.1 (hsub h1)
    rw [mem_compl, not_not] at h2
    exact mem_sdiff.2 ⟨h2, this⟩

lemma mem_exterior {X : Finset V} {w : V} : w ∈ (F A X)ᶜ ↔ w ∉ F A X := mem_compl

/-- The exterior of a fragment is a fragment in the other direction. -/
lemma Frag.exterior {k : ℕ} {X : Finset V} (hm : MinB A k) (h : Frag A k X) :
    Frag (flip A) k (F A X)ᶜ ∧ (F A X)ᶜ.card + k + X.card = Fintype.card V := by
  obtain ⟨h1, -, h3⟩ := TransitiveSpheres.exterior h.1
  have h4 := hm.2 _ h1
  have h5 : bd (flip A) (F A X)ᶜ = k := le_antisymm (h3.trans h.2.le) h4
  refine ⟨⟨h1, h5⟩, ?_⟩
  have h6 := card_compl_add_card (F A X)
  have h7 := card_F (A := A) X
  have h8 := h.2
  omega

/-- A smallest fragment in either direction, taken forward, lies inside every forward
fragment which one of its translates meets. -/
lemma atom_subset (hA : IsOrientation A) {d k : ℕ}
    (hd : ∀ x, (out A x).card = d) (hm : MinB A k) (hk : k < d) {H : Finset V} (hH : Frag A k H)
    (hmin : ∀ X, Frag A k X ∨ Frag (flip A) k X → H.card ≤ X.card)
    (e : A ≃r A) {X : Finset V} (hX : Frag A k X) (hne : (img e H ∩ X).Nonempty) :
    img e H ⊆ X := by
  obtain ⟨w, hw⟩ := hne
  obtain ⟨hw1, hw2⟩ := mem_inter.1 hw
  have he : bd A (img e H) = k := by rw [bd_img]; exact hH.2
  have hcard : (img e H).card = H.card := card_map _
  have hinter : d + 1 ≤ (F A (img e H) ∩ F A X).card := by
    rw [← hd w, ← card_F_singleton hA]
    exact card_le_card (subset_inter (F_mono (singleton_subset_iff.2 hw1))
      (F_mono (singleton_subset_iff.2 hw2)))
  have hU : (F A (img e H ∪ X)).card < Fintype.card V := by
    have h1 := card_union_add_card_inter (F A (img e H)) (F A X)
    rw [← F_union] at h1
    have h2 := card_F (A := A) (img e H)
    have h3 := card_F (A := A) X
    obtain ⟨h4, h5⟩ := hX.exterior hm
    have h6 := hmin _ (.inr h4)
    have h7 := hX.2
    omega
  have hUa : Adm A (img e H ∪ X) := by
    refine ⟨⟨w, mem_union_left _ hw1⟩, fun h => ?_⟩
    rw [h, card_univ] at hU
    omega
  have hIa : Adm A (img e H ∩ X) := by
    refine ⟨⟨w, hw⟩, fun h => hX.1.2 ?_⟩
    exact univ_subset_iff.1 (h ▸ F_mono inter_subset_right)
  have h1 := hm.1 _ hUa
  have h2 := hm.1 _ hIa
  have h3 := bd_submodular (A := A) (img e H) X
  have h4 := hX.2
  have h5 := hmin _ (.inl ⟨hIa, by omega⟩)
  have h6 : img e H ∩ X = img e H := eq_of_subset_of_card_le inter_subset_left (hcard ▸ h5)
  exact h6 ▸ inter_subset_right

/-- The translates of a smallest fragment form an invariant partition of which every
forward fragment is a union. -/
lemma atom_partition (hA : IsOrientation A) (hv : IsVertexTransitive A) {d k : ℕ}
    (hd : ∀ x, (out A x).card = d) (hm : MinB A k) (hk : k < d) {H : Finset V} (hH : Frag A k H)
    (hmin : ∀ X, Frag A k X ∨ Frag (flip A) k X → H.card ≤ X.card) :
    ∃ r : Setoid V, Inv A r ∧ (∀ x, (cls r x).card = H.card) ∧ (∀ x, Frag A k (cls r x)) ∧
      (∀ X, Frag A k X → Saturated r X) ∧ 1 < H.card := by
  have htr : ∀ e : A ≃r A, Frag A k (img e H) := by
    intro e
    refine ⟨⟨hH.1.1.map, fun h => hH.1.2 ?_⟩, by rw [bd_img]; exact hH.2⟩
    rw [F_img] at h
    refine eq_univ_of_card _ ?_
    have := congrArg card h
    simpa only [img, card_map, card_univ] using this
  have heq : ∀ e f : A ≃r A, ∀ x, x ∈ img e H → x ∈ img f H → img e H = img f H := by
    intro e f x h1 h2
    refine eq_of_subset_of_card_le
      (atom_subset hA hd hm hk hH hmin e (htr f) ⟨x, mem_inter.2 ⟨h1, h2⟩⟩) ?_
    simp [img]
  obtain ⟨x0, hx0⟩ := hH.1.1
  have hcover : ∀ x, ∃ e : A ≃r A, x ∈ img e H := by
    intro x
    obtain ⟨e, rfl⟩ := hv x0 x
    exact ⟨e, apply_mem_img.2 hx0⟩
  let r : Setoid V :=
    { r := fun x y => ∃ e : A ≃r A, x ∈ img e H ∧ y ∈ img e H
      iseqv :=
        { refl := fun x => (hcover x).imp fun _ h => ⟨h, h⟩
          symm := fun ⟨e, h1, h2⟩ => ⟨e, h2, h1⟩
          trans := fun ⟨e, h1, h2⟩ ⟨f, h3, h4⟩ => ⟨e, h1, heq f e _ h3 h2 ▸ h4⟩ } }
  have hclass : ∀ (e : A ≃r A) x, x ∈ img e H → cls r x = img e H := by
    intro e x hx
    ext y
    rw [mem_cls]
    constructor
    · rintro ⟨f, h1, h2⟩
      exact heq f e x h1 hx ▸ h2
    · exact fun hy => ⟨e, hx, hy⟩
  have himg : ∀ (g e : A ≃r A) z, g z ∈ img (e.trans g) H ↔ z ∈ img e H := by
    intro g e z
    rw [mem_img, mem_img]
    change e.symm (g.symm (g z)) ∈ H ↔ _
    rw [g.symm_apply_apply]
  have hinv : Inv A r := by
    intro g x y
    constructor
    · rintro ⟨f, h1, h2⟩
      have e1 : (f.trans g.symm).trans g = f := by
        ext z; exact g.apply_symm_apply _
      rw [← e1, himg] at h1 h2
      exact ⟨_, h1, h2⟩
    · rintro ⟨e, h1, h2⟩
      exact ⟨e.trans g, (himg g e x).2 h1, (himg g e y).2 h2⟩
  refine ⟨r, hinv, fun x => ?_, fun x => ?_, fun X hX x hx y hxy => ?_, ?_⟩
  · obtain ⟨e, he⟩ := hcover x
    rw [hclass e x he]; exact card_map _
  · obtain ⟨e, he⟩ := hcover x
    rw [hclass e x he]; exact htr e
  · obtain ⟨e, h1, h2⟩ := hxy
    exact atom_subset hA hd hm hk hH hmin e hX ⟨x, mem_inter.2 ⟨h1, hx⟩⟩ h2
  · by_contra hle
    have h1 : H.card = 1 := by
      have := hH.1.1.card_pos
      omega
    obtain ⟨a, rfl⟩ := card_eq_one.1 h1
    have h2 := hH.2
    have h3 := card_F (A := A) {a}
    rw [card_F_singleton hA, hd, card_singleton] at h3
    omega

/-- Fragment classes with boundary below the degree have arcs inside them. -/
lemma internal_arcs (hA : IsOrientation A) (hv : IsVertexTransitive A) {d k : ℕ}
    (hd : ∀ x, (out A x).card = d) {r : Setoid V} (hr : Inv A r)
    (hfr : ∀ x, Frag A k (cls r x)) (hk : k < d) (a : V) :
    (∃ c, r a c ∧ A c a) ∧ ∃ c, r a c ∧ A a c := by
  obtain ⟨b, hb, hb', -⟩ := sub_degree hA hv hr a
  have hpos : 0 < b := by
    have h1 := card_sdiff_add_card_inter (out A a) (cls r a)
    rw [hd, hb] at h1
    have h2 : (out A a \ cls r a).card ≤ k := by
      rw [← (hfr a).2]
      refine card_le_card fun z hz => ?_
      obtain ⟨hz1, hz2⟩ := mem_sdiff.1 hz
      exact mem_sdiff.2 ⟨mem_F.2 (.inr ⟨a, self_mem_cls r a, mem_out.1 hz1⟩), hz2⟩
    omega
  obtain ⟨c, hc⟩ := card_pos.1 ((hb' a).symm ▸ hpos)
  obtain ⟨c', hc'⟩ := card_pos.1 ((hb a).symm ▸ hpos)
  obtain ⟨h1, h2⟩ := mem_inter.1 hc
  obtain ⟨h3, h4⟩ := mem_inter.1 hc'
  exact ⟨⟨c, mem_cls.1 h2, (mem_out (A := flip A)).1 h1⟩, c', mem_cls.1 h4, mem_out.1 h3⟩

/-- The class size of a partition into fragments, of which every forward fragment is a
union, divides the order, the minimum boundary and every fragment size. -/
lemma partition_divisibility (hv : IsVertexTransitive A) {k : ℕ} (hm : MinB A k)
    {r : Setoid V} (hr : Inv A r) {h : ℕ} (hc : ∀ x, (cls r x).card = h)
    (hfr : ∀ x, Frag A k (cls r x)) (hsat : ∀ X, Frag A k X → Saturated r X) [Nonempty V] :
    h ∣ Fintype.card V ∧ h ∣ k ∧ ∀ X, Frag A k X ∨ Frag (flip A) k X → h ∣ X.card := by
  obtain ⟨x⟩ := ‹Nonempty V›
  have h4 : h ∣ Fintype.card V := Saturated.dvd hc (X := univ) fun _ _ _ _ => mem_univ _
  have hhk : h ∣ k := (incidence hv hr hc (fun z => (hfr z).2) x).2
  refine ⟨h4, hhk, fun X hX => ?_⟩
  rcases hX with hX | hX
  · exact Saturated.dvd hc (hsat _ hX)
  obtain ⟨h1, h2⟩ := hX.exterior hm.flip
  have h3 : h ∣ (F (flip A) X)ᶜ.card := Saturated.dvd hc (hsat _ h1)
  rw [← h2] at h4
  exact (Nat.dvd_add_right (dvd_add h3 hhk)).1 h4

/-- Divisibility of fragment sizes: for a smallest fragment `H` of either direction, taken
forward, `H.card` divides the order, the minimum boundary and the size of every fragment. -/
theorem fragment_divisibility (hA : IsOrientation A) (hv : IsVertexTransitive A) {d k : ℕ}
    (hd : ∀ x, (out A x).card = d) (hm : MinB A k) (hk : k < d) {H : Finset V} (hH : Frag A k H)
    (hmin : ∀ X, Frag A k X ∨ Frag (flip A) k X → H.card ≤ X.card) :
    H.card ∣ Fintype.card V ∧ H.card ∣ k ∧
      ∀ X, Frag A k X ∨ Frag (flip A) k X → H.card ∣ X.card := by
  obtain ⟨r, hr, hc, hfr, hsat, -⟩ := atom_partition hA hv hd hm hk hH hmin
  have : Nonempty V := ⟨hH.1.1.choose⟩
  exact partition_divisibility hv hm hr hc hfr hsat

/-! ## Minimum boundary below the degree: common external successors -/

/-- In the tight strongly connected case with minimum boundary below the degree, the
members of a class have the same successors outside it. -/

lemma common_successors (hA : IsOrientation A) (hv : IsVertexTransitive A) (hs : Strong A)
    {d k : ℕ} (hd : ∀ x, (out A x).card = d) (ht : Tight (flip A) d)
    (hm : MinB A k) (hk : k < d) {r : Setoid V} (hr : Inv A r) {h : ℕ}
    (hc : ∀ x, (cls r x).card = h) (hfr : ∀ x, Frag A k (cls r x))
    (hsat : ∀ X, Frag A k X → Saturated r X) :
    ∀ x x' y, r x x' → ¬ r x y → A x y → A x' y := by
  intro x x' y hxx' hxy ha
  set K := cls r x with hK
  set E := F A K \ K with hE
  have hEc : E.card = k := (hfr x).2
  obtain ⟨b, hb, hb', h2b⟩ := sub_degree hA hv hr x
  rw [hc] at h2b
  have hind : ∀ z, (out (flip A) z).card = d := fun z => (degree_eq hv z z).2.trans (hd z)
  have hhk : h ∣ k := (incidence hv hr hc (fun z => (hfr z).2) x).2
  have hk0 : 0 < k := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have hE0 : E = ∅ := card_eq_zero.1 (hEc.trans h0)
    have hcl : Closed A K := by
      intro a haK c hac
      by_contra hcK
      have : c ∈ E := mem_sdiff.2 ⟨mem_F.2 (.inr ⟨a, haK, hac⟩), hcK⟩
      simp [hE0] at this
    have hu := hs K ⟨x, self_mem_cls r x⟩ hcl
    exact (hfr x).1.2 (univ_subset_iff.1 (hu ▸ subset_F K))
  have hhk' : h ≤ k := Nat.le_of_dvd hk0 hhk
  have : Nonempty V := ⟨x⟩
  have hdiv : ∀ X, Frag (flip A) k X → h ∣ X.card := fun X hX =>
    (partition_divisibility hv hm hr hc hfr hsat).2.2 X (.inr hX)
  -- the block `K` and a vertex `z` of it
  have hext : ∀ z ∈ K, out A z \ K ⊆ E ∧ (out A z \ K).card + b = d := by
    intro z hz
    refine ⟨fun w hw => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := mem_sdiff.1 hw
      exact mem_sdiff.2 ⟨mem_F.2 (.inr ⟨z, hz, mem_out.1 h1⟩), h2⟩
    · have := card_sdiff_add_card_inter (out A z) K
      rw [hK, cls_eq (mem_cls.1 hz), hb, hd] at this
      rwa [hK, cls_eq (mem_cls.1 hz)]
  -- every member misses no vertex of `E`
  have hfull : ∀ z ∈ K, out A z \ K = E := by
    intro z hz
    have hzK : cls r z = K := (cls_eq (mem_cls.1 hz)).symm
    obtain ⟨hsub, hcard⟩ := hext z hz
    refine eq_of_subset_of_card_le hsub ?_
    set δ := k + b - d with hδ
    have hδk : (out A z \ K).card + δ = k := by
      have := card_le_card hsub
      omega
    set X := out (flip A) z \ (K ∪ E) with hX
    have hXc : k ≤ X.card + 2 * δ := by
      have h1 := card_sdiff_add_card_inter (out (flip A) z) (K ∪ E)
      rw [← hX, hind] at h1
      have h2 : out (flip A) z ∩ (K ∪ E) ⊆ (out (flip A) z ∩ K) ∪ (E \ (out A z \ K)) := by
        intro w hw
        obtain ⟨hw1, hw2⟩ := mem_inter.1 hw
        rcases mem_union.1 hw2 with hw2 | hw2
        · exact mem_union_left _ (mem_inter.2 ⟨hw1, hw2⟩)
        · refine mem_union_right _ (mem_sdiff.2 ⟨hw2, fun h => ?_⟩)
          exact hA _ _ ((mem_out (A := flip A)).1 hw1) (mem_out.1 (mem_sdiff.1 h).1)
      have h3 := (card_le_card h2).trans (card_union_le _ _)
      have h4 : (out (flip A) z ∩ K).card = b := hzK ▸ hb' z
      have h5 := card_sdiff_add_card_eq_card hsub
      omega
    have hBX : Disjoint (F (flip A) X) K := by
      refine disjoint_left.2 fun w hw hwK => ?_
      rcases mem_F.1 hw with hw | ⟨c, hc', hcw⟩
      · exact (mem_sdiff.1 hw).2 (mem_union_left _ hwK)
      · obtain ⟨-, hcKE⟩ := mem_sdiff.1 hc'
        rw [mem_union, not_or] at hcKE
        exact hcKE.2 (mem_sdiff.2 ⟨mem_F.2 (.inr ⟨w, hwK, hcw⟩), hcKE.1⟩)
    have hXa : Adm (flip A) X := by
      refine ⟨card_pos.1 (by omega), fun hu => ?_⟩
      exact disjoint_left.1 hBX (hu ▸ mem_univ z) hz
    have hBXge := hm.2 _ hXa
    -- the radius-two ball inside the block
    have hinner : ∃ I ⊆ K, I ⊆ F (flip A) (F (flip A) {z}) ∧ 2 * b + 1 ≤ I.card := by
      have : Nonempty {w // r x w} := ⟨⟨x, r.refl' x⟩⟩
      set z' : {w // r x w} := ⟨z, mem_cls.1 hz⟩ with hz'
      have hdeg : ∀ w, (out (flip (sub A r x)) w).card = b := by
        intro w
        exact (card_out_sub (A := flip A) r x w).trans (hb' _)
      have h2 := two_ball_bound (sub_orientation hA r x).flip (sub_transitive hv hr x).flip
        hdeg z'
      refine ⟨(F (flip (sub A r x)) (F (flip (sub A r x)) {z'})).map
        (Function.Embedding.subtype _), ?_, ?_, by rw [card_map]; exact h2⟩
      · intro w hw
        obtain ⟨u, -, rfl⟩ := mem_map.1 hw
        exact mem_cls.2 u.2
      · intro w hw
        obtain ⟨u, hu, rfl⟩ := mem_map.1 hw
        have lift : ∀ (Y : Finset {w // r x w}) (Z : Finset V),
            (∀ a ∈ Y, a.1 ∈ Z) → ∀ a ∈ F (flip (sub A r x)) Y, a.1 ∈ F (flip A) Z := by
          intro Y Z hYZ a ha
          rcases mem_F.1 ha with ha | ⟨c, hc', hca⟩
          · exact mem_F.2 (.inl (hYZ a ha))
          · exact mem_F.2 (.inr ⟨c.1, hYZ c hc', hca⟩)
        refine lift _ _ (fun a ha => lift _ _ (fun c hc' => ?_) a ha) u hu
        rw [mem_singleton.1 hc']
        exact mem_singleton_self _
    obtain ⟨I, hIK, hIB, hIc⟩ := hinner
    have hBXB : F (flip A) X ⊆ F (flip A) (F (flip A) {z}) := by
      refine F_mono fun w hw => ?_
      rw [F_singleton]
      exact mem_insert_of_mem (mem_sdiff.1 hw).1
    have htot := card_le_card (union_subset hIB hBXB)
    rw [card_union_of_disjoint (disjoint_of_subset_left hIK hBX.symm), ht z, card_F] at htot
    have hbdX : bd (flip A) X = k := by omega
    have hXk : X.card + 2 * δ = k := by omega
    have hXd := hdiv X ⟨hXa, hbdX⟩
    have h2δ : h ∣ 2 * δ := by
      refine (Nat.dvd_add_right hXd).1 ?_
      rw [hXk]; exact hhk
    have : 2 * δ = 0 := Nat.eq_zero_of_dvd_of_lt h2δ (by omega)
    omega
  have hyE : y ∈ E := by
    refine mem_sdiff.2 ⟨mem_F.2 (.inr ⟨x, self_mem_cls r x, ha⟩), ?_⟩
    rwa [hK, mem_cls]
  have := hfull x' (mem_cls.2 hxx')
  rw [← this] at hyE
  exact mem_out.1 (mem_sdiff.1 hyE).1

/-! ## From common external successors to a product -/

/-- The induction hypothesis of the classification. -/
def Smaller (n : ℕ) : Prop :=
  ∀ (W : Type u) [Fintype W] (B : W → W → Prop), Fintype.card W < n → IsOrientation B →
    IsVertexTransitive B → (∀ x, (secondSphere B x).card ≤ (out B x).card) → IsIterated B

lemma Smaller.apply {n : ℕ} (ih : Smaller.{u} n) {W : Type u} [Fintype W] {B : W → W → Prop}
    (hW : Fintype.card W < n) (hB : IsOrientation B) (hv : IsVertexTransitive B) {d : ℕ}
    (hd : ∀ x, (out B x).card = d) (ht : Tight B d) : IsIterated B := by
  refine ih W B hW hB hv fun x => ?_
  have h1 := card_secondSphere hB x
  rw [ht x, hd] at h1
  rw [hd]; omega

/-- Given the classification for smaller orders: a strongly connected vertex-transitive
orientation, tight in reverse, with an invariant partition into at least two classes of
size at least two, whose members have the same external successors, as many as the minimum
boundary, is an iterated product. -/
theorem product_step (hA : IsOrientation A) (hv : IsVertexTransitive A) (hs : Strong A)
    {d k : ℕ} (hd : ∀ x, (out A x).card = d) (ht : Tight (flip A) d) (hm : MinB A k)
    {r : Setoid V} (hr : Inv A r) {h : ℕ} (hc : ∀ x, (cls r x).card = h) (h1h : 1 < h)
    (htwo : ∃ x y, ¬ r x y)
    (hcom : ∀ x x' y, r x x' → ¬ r x y → A x y → A x' y)
    (hbd : ∀ x, bd A (cls r x) = k) (ih : Smaller.{u} (Fintype.card V)) : IsIterated A := by
  let _ : DecidableEq (Quotient r) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨x0, x1, h01⟩ := htwo
  obtain ⟨b, hb, hb', -⟩ := sub_degree hA hv hr x0
  have hout : ∀ x, out A x \ cls r x = F A (cls r x) \ cls r x := by
    intro x
    ext z
    simp only [mem_sdiff, mem_out, mem_F]
    constructor
    · exact fun h => ⟨.inr ⟨x, self_mem_cls r x, h.1⟩, h.2⟩
    · rintro ⟨h | ⟨w, hw, hwz⟩, h2⟩
      · exact absurd h h2
      refine ⟨hcom w x z (r.symm' (mem_cls.1 hw)) (fun h => h2 ?_) hwz, h2⟩
      exact mem_cls.2 (r.trans' (mem_cls.1 hw) h)
  have hdk : d = b + k := by
    have h1 := card_sdiff_add_card_inter (out A x0) (cls r x0)
    rw [hout, hd, hb] at h1
    have h2 : (F A (cls r x0) \ cls r x0).card = k := hbd x0
    omega
  -- the quotient
  let Q : Quotient r → Quotient r → Prop := fun a c =>
    a ≠ c ∧ ∃ x y, Quotient.mk r x = a ∧ Quotient.mk r y = c ∧ A x y
  have hQ : ∀ x y, Q (Quotient.mk r x) (Quotient.mk r y) ↔ ¬ r x y ∧ ∃ y', r y y' ∧ A x y' := by
    intro x y
    constructor
    · rintro ⟨hne, x', y', hx, hy, ha⟩
      have hxx : r x' x := Quotient.exact hx
      have hyy : r y' y := Quotient.exact hy
      have hn : ¬ r x y := fun h => hne (Quotient.sound h)
      refine ⟨hn, y', r.symm' hyy, hcom x' x y' hxx (fun h => hn ?_) ha⟩
      exact r.trans' (r.trans' (r.symm' hxx) h) hyy
    · rintro ⟨hn, y', hy, ha⟩
      exact ⟨fun h => hn (Quotient.exact h), x, y', rfl, Quotient.sound (r.symm' hy), ha⟩
  have hQo : IsOrientation Q := by
    rintro a c ⟨hne, x, y, rfl, rfl, hxy⟩ ⟨-, y2, x2, hy2, hx2, hyx⟩
    have hyy : r y2 y := Quotient.exact hy2
    have hxx : r x2 x := Quotient.exact hx2
    have hn : ¬ r x y := fun h => hne (Quotient.sound h)
    have h1 : A x2 y := hcom x x2 y (r.symm' hxx) hn hxy
    have h2 : A y x2 := hcom y2 y x2 hyy
      (fun h => hn (r.trans' (r.symm' hxx) (r.trans' (r.symm' h) hyy))) hyx
    exact hA _ _ h1 h2
  have hQv : IsVertexTransitive Q := by
    intro a c
    induction a, c using Quotient.inductionOn₂ with
    | h x y =>
      obtain ⟨e, he⟩ := hv x y
      let ε : Quotient r ≃ Quotient r := Quotient.congr e.toEquiv fun a b => (hr e a b).symm
      have hε : ∀ z, ε (Quotient.mk r z) = Quotient.mk r (e z) := fun z => rfl
      refine ⟨⟨ε, fun {a c} => ?_⟩, by change ε (Quotient.mk r x) = Quotient.mk r y; rw [hε, he]⟩
      constructor
      · rintro ⟨hne, u, w, hu, hw, ha⟩
        refine ⟨fun h => hne (h ▸ rfl), e.symm u, e.symm w, ε.injective ?_, ε.injective ?_,
          e.symm.map_rel_iff.2 ha⟩
        · rw [hε, e.apply_symm_apply, hu]
        · rw [hε, e.apply_symm_apply, hw]
      · rintro ⟨hne, u, w, rfl, rfl, ha⟩
        exact ⟨fun h => hne (ε.injective h), e u, e w, rfl, rfl, e.map_rel_iff.2 ha⟩
  let pre : Finset (Quotient r) → Finset V := fun Z => univ.filter (fun x => Quotient.mk r x ∈ Z)
  have mem_pre : ∀ Z x, x ∈ pre Z ↔ Quotient.mk r x ∈ Z := fun Z x => by simp [pre]
  have card_pre : ∀ Z, (pre Z).card = h * Z.card := by
    intro Z
    rw [card_eq_sum_card_fiberwise (f := Quotient.mk r) (t := Z)
      (fun x hx => (mem_pre Z x).1 hx), mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun a ha => ?_
    induction a using Quotient.inductionOn with
    | h y =>
      rw [← hc y]
      congr 1
      ext x
      simp only [mem_filter, mem_pre, mem_cls]
      constructor
      · exact fun h => r.symm' (Quotient.exact h.2)
      · intro h
        have e : Quotient.mk r x = Quotient.mk r y := Quotient.sound (r.symm' h)
        exact ⟨e ▸ ha, e⟩
  have hk0 : 0 < k := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have hE0 : F A (cls r x0) \ cls r x0 = ∅ := card_eq_zero.1 ((hbd x0).trans h0)
    have hcl : Closed A (cls r x0) := by
      intro a haK c hac
      by_contra hcK
      have : c ∈ F A (cls r x0) \ cls r x0 := mem_sdiff.2 ⟨mem_F.2 (.inr ⟨a, haK, hac⟩), hcK⟩
      simp [hE0] at this
    have hu := hs _ ⟨x0, self_mem_cls r x0⟩ hcl
    exact h01 (mem_cls.1 (hu ▸ mem_univ x1))
  obtain ⟨q, hq⟩ : h ∣ k := (incidence hv hr hc hbd x0).2
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun h => by simp [h] at hq; omega
  have hQm : MinB Q q := by
    have key : ∀ (B : V → V → Prop) (R : Quotient r → Quotient r → Prop),
        (∀ X, Adm B X → k ≤ bd B X) →
        (∀ x y, B x y → r x y ∨ R (Quotient.mk r x) (Quotient.mk r y)) →
        ∀ Z, Adm R Z → q ≤ bd R Z := by
      intro B R hB hBR Z hZ
      have hsub : F B (pre Z) ⊆ pre (F R Z) := by
        intro w hw
        rw [mem_pre, mem_F]
        rcases mem_F.1 hw with hw | ⟨x, hx, hxw⟩
        · exact .inl ((mem_pre _ _).1 hw)
        · rcases hBR x w hxw with h | h
          · exact .inl (Quotient.sound (r.symm' h) ▸ (mem_pre _ _).1 hx)
          · exact .inr ⟨_, (mem_pre _ _).1 hx, h⟩
      have hadm : Adm B (pre Z) := by
        refine ⟨?_, fun hu => hZ.2 (eq_univ_of_forall fun a => ?_)⟩
        · obtain ⟨a, ha⟩ := hZ.1
          induction a using Quotient.inductionOn with
          | h y => exact ⟨y, (mem_pre _ _).2 ha⟩
        · induction a using Quotient.inductionOn with
          | h y => exact (mem_pre _ _).1 (hsub (hu ▸ mem_univ y))
      have h1 := hB _ hadm
      have h2 := card_le_card hsub
      rw [card_F, card_pre, card_pre, card_F, mul_add] at h2
      exact Nat.le_of_mul_le_mul_left (show h * q ≤ h * bd R Z by omega) (by omega)
    refine ⟨key A Q hm.1 fun x y hxy => ?_, key (flip A) (flip Q) hm.2 fun x y hxy => ?_⟩
    · by_cases h : r x y
      · exact .inl h
      · exact .inr ⟨fun e => h (Quotient.exact e), x, y, rfl, rfl, hxy⟩
    · by_cases h : r x y
      · exact .inl h
      · exact .inr ⟨fun e => h (r.symm' (Quotient.exact e)), y, x, rfl, rfl, hxy⟩
  have : Nonempty (Quotient r) := ⟨Quotient.mk r x0⟩
  obtain ⟨p, hp, hp'⟩ := exists_degree hQv
  -- the blocks sending to `y`
  let P : V → Finset (Quotient r) := fun y =>
    univ.filter (fun a => a ≠ Quotient.mk r y ∧ ∃ x, Quotient.mk r x = a ∧ A x y)
  have mem_P : ∀ y a, a ∈ P y ↔ a ≠ Quotient.mk r y ∧ ∃ x, Quotient.mk r x = a ∧ A x y :=
    fun y a => by simp [P]
  have to_y : ∀ y x, Quotient.mk r x ∈ P y → A x y := by
    intro y x hx
    obtain ⟨hne, w, hw, hwy⟩ := (mem_P _ _).1 hx
    have hwx : r w x := Quotient.exact hw
    refine hcom w x y hwx (fun h => hne ?_) hwy
    exact hw ▸ Quotient.sound h
  have hPc : ∀ y, (P y).card = q := by
    intro y
    have h1 := (incidence hv hr hc hbd y).1
    have h2 : univ.filter (fun x => y ∈ F A (cls r x) \ cls r x) = pre (P y) := by
      ext x
      rw [mem_filter, mem_pre]
      simp only [mem_univ, true_and]
      rw [← hout x, mem_sdiff, mem_out, mem_cls]
      constructor
      · exact fun h => (mem_P _ _).2 ⟨fun e => h.2 (Quotient.exact e), x, rfl, h.1⟩
      · exact fun h => ⟨to_y y x h, fun e => ((mem_P _ _).1 h).1 (Quotient.sound e)⟩
    rw [h2, card_pre, hq] at h1
    exact Nat.eq_of_mul_eq_mul_left (by omega) h1
  have hPQ : ∀ y, P y ⊆ out (flip Q) (Quotient.mk r y) := by
    intro y a ha
    obtain ⟨hne, x, hx, hxy⟩ := (mem_P _ _).1 ha
    exact mem_out.2 ⟨hne, x, y, hx, rfl, hxy⟩
  have hqp : q ≤ p := hPc x0 ▸ hp' (Quotient.mk r x0) ▸ card_le_card (hPQ x0)
  have homit : ∀ y, Quotient.mk r y ∉ F (flip Q) (P y) := by
    intro y hy
    rcases mem_F.1 hy with hy | ⟨a, ha, haQ⟩
    · exact ((mem_P _ _).1 hy).1 rfl
    · exact hQo _ _ haQ ((mem_out (A := flip Q)).1 (hPQ y ha))
  have hPfrag : ∀ y, Frag (flip Q) q (P y) ∧ (F (flip Q) (P y)).card = 2 * q ∧
      ∀ I : Finset V, I ⊆ cls r y → I ⊆ F (flip A) (F (flip A) {y}) → I.card ≤ 2 * b + 1 := by
    intro y
    have hadm : Adm (flip Q) (P y) :=
      ⟨card_pos.1 (hPc y ▸ hq0), fun hu => homit y (hu ▸ mem_univ _)⟩
    have hge := hQm.2 _ hadm
    have hreach : pre (F (flip Q) (P y)) ⊆ F (flip A) (F (flip A) {y}) := by
      intro z hz
      rw [mem_pre] at hz
      have h1 : ∀ w, A w y → w ∈ F (flip A) {y} := fun w hw => by
        rw [F_singleton]; exact mem_insert_of_mem (mem_out.2 hw)
      rcases mem_F.1 hz with hz | ⟨a, ha, haQ⟩
      · exact subset_F _ (h1 z (to_y y z hz))
      · obtain ⟨hne, u, w, hu, hw, huw⟩ := haQ
        subst hw
        have huz : r u z := Quotient.exact hu
        have hzw : A z w := hcom u z w huz (fun h => hne (by rw [← hu]; exact
          (Quotient.sound h))) huw
        exact mem_F.2 (.inr ⟨w, h1 w (to_y y w ha), hzw⟩)
    have hI : ∀ I : Finset V, I ⊆ cls r y → I ⊆ F (flip A) (F (flip A) {y}) →
        I.card + h * (F (flip Q) (P y)).card ≤ 2 * d + 1 := by
      intro I hIK hIB
      have hdis : Disjoint I (pre (F (flip Q) (P y))) := by
        refine disjoint_left.2 fun z hz hz' => homit y ?_
        rw [mem_pre] at hz'
        have e : Quotient.mk r y = Quotient.mk r z := Quotient.sound (mem_cls.1 (hIK hz))
        rwa [e]
      have := card_le_card (union_subset hIB hreach)
      rwa [card_union_of_disjoint hdis, card_pre, ht y] at this
    have hinner : ∃ I ⊆ cls r y, I ⊆ F (flip A) (F (flip A) {y}) ∧ 2 * b + 1 ≤ I.card := by
      have : Nonempty {w // r y w} := ⟨⟨y, r.refl' y⟩⟩
      set y' : {w // r y w} := ⟨y, r.refl' y⟩ with hy'
      have hdeg : ∀ w, (out (flip (sub A r y)) w).card = b := fun w =>
        (card_out_sub (A := flip A) r y w).trans (hb' _)
      have h2 := two_ball_bound (sub_orientation hA r y).flip (sub_transitive hv hr y).flip
        hdeg y'
      refine ⟨(F (flip (sub A r y)) (F (flip (sub A r y)) {y'})).map
        (Function.Embedding.subtype _), ?_, ?_, by rw [card_map]; exact h2⟩
      · intro w hw
        obtain ⟨u, -, rfl⟩ := mem_map.1 hw
        exact mem_cls.2 u.2
      · intro w hw
        obtain ⟨u, hu, rfl⟩ := mem_map.1 hw
        have lift : ∀ (Y : Finset {w // r y w}) (Z : Finset V),
            (∀ a ∈ Y, a.1 ∈ Z) → ∀ a ∈ F (flip (sub A r y)) Y, a.1 ∈ F (flip A) Z := by
          intro Y Z hYZ a ha
          rcases mem_F.1 ha with ha | ⟨c, hc', hca⟩
          · exact mem_F.2 (.inl (hYZ a ha))
          · exact mem_F.2 (.inr ⟨c.1, hYZ c hc', hca⟩)
        refine lift _ _ (fun a ha => lift _ _ (fun c hc' => ?_) a ha) u hu
        rw [mem_singleton.1 hc']
        exact mem_singleton_self _
    obtain ⟨I, hIK, hIB, hIc⟩ := hinner
    have htot := hI I hIK hIB
    have hcardF := card_F (A := flip Q) (P y)
    rw [hPc] at hcardF
    have hle : (F (flip Q) (P y)).card ≤ 2 * q := by
      refine Nat.le_of_mul_le_mul_left (c := h) ?_ (by omega)
      have e : h * (2 * q) = 2 * k := by rw [hq]; ring
      omega
    have h2q : (F (flip Q) (P y)).card = 2 * q := by omega
    refine ⟨⟨hadm, by omega⟩, h2q, fun J hJK hJB => ?_⟩
    have hJ := hI J hJK hJB
    have e : h * (2 * q) = 2 * k := by rw [hq]; ring
    rw [h2q] at hJ
    omega
  have hpq : p = q := by
    by_contra hne
    have hlt : q < p := lt_of_le_of_ne hqp (Ne.symm hne)
    obtain ⟨H, hH, hHmin⟩ := exists_min_image
      (univ.filter (fun X => Frag Q q X ∨ Frag (flip Q) q X)) card
      ⟨P x0, mem_filter.2 ⟨mem_univ _, .inr (hPfrag x0).1⟩⟩
    have hmin : ∀ X, Frag Q q X ∨ Frag (flip Q) q X → H.card ≤ X.card :=
      fun X hX => hHmin X (mem_filter.2 ⟨mem_univ _, hX⟩)
    -- a partition of the quotient, and a predecessor of each block inside its part
    have main : ∃ s : Setoid (Quotient r), (∀ a, ∃ c, s a c ∧ Q c a) ∧
        ∀ y c, s (Quotient.mk r y) c → c ∉ P y := by
      have inner : ∀ R : Quotient r → Quotient r → Prop, IsOrientation R → IsVertexTransitive R →
          (∀ a, (out R a).card = p) → MinB R q → Frag R q H →
          (∀ X, Frag R q X ∨ Frag (flip R) q X → H.card ≤ X.card) →
          ∃ s : Setoid (Quotient r),
            (∀ a, (∃ c, s a c ∧ R c a) ∧ (∃ c, s a c ∧ R a c)) ∧
            ∀ X, Frag R q X → Saturated s X := by
        intro R hRo hRv hRd hRm hRH hRmin
        obtain ⟨s, hs1, hs2, hs3, hs4, -⟩ := atom_partition hRo hRv hRd hRm hlt hRH hRmin
        refine ⟨s, fun a => ?_, hs4⟩
        exact internal_arcs hRo hRv hRd hs1 hs3 hlt a
      rcases (mem_filter.1 hH).2 with hHf | hHr
      · obtain ⟨s, hs1, hs2⟩ := inner Q hQo hQv hp hQm hHf hmin
        refine ⟨s, fun a => (hs1 a).1, fun y c hyc hcP => ?_⟩
        have hext := ((hPfrag y).1.exterior hQm.flip).1
        exact (mem_exterior.1 (hs2 _ hext _ (mem_exterior.2 (homit y)) _ hyc))
          (subset_F _ hcP)
      · obtain ⟨s, hs1, hs2⟩ := inner (flip Q) hQo.flip hQv.flip hp' hQm.flip hHr
          (fun X hX => hmin X hX.symm)
        refine ⟨s, fun a => (hs1 a).2, fun y c hyc hcP => ?_⟩
        exact ((mem_P _ _).1 (hs2 _ (hPfrag y).1 _ hcP _ (s.symm' hyc))).1 rfl
    obtain ⟨s, hs1, hs2⟩ := main
    obtain ⟨c, hsc, hcne, u, w, hu, hw, huw⟩ := hs1 (Quotient.mk r x0)
    have h1 : Quotient.mk r w = Quotient.mk r x0 := hw
    exact hs2 w c (h1 ▸ hsc) ((mem_P _ _).2 ⟨h1.symm ▸ hcne, u, hu, huw⟩)
  have hPin : ∀ y, P y = out (flip Q) (Quotient.mk r y) := fun y =>
    eq_of_subset_of_card_le (hPQ y) (by rw [hPc, hp', hpq])
  have huni : ∀ x x' y y', r x x' → r y y' → ¬ r x y → A x y → A x' y' := by
    intro x x' y y' hxx hyy hn ha
    have h1 : Quotient.mk r x ∈ out (flip Q) (Quotient.mk r y') := by
      rw [← (Quotient.sound hyy : Quotient.mk r y = Quotient.mk r y')]
      exact mem_out.2 ⟨fun e => hn (Quotient.exact e), x, y, rfl, rfl, ha⟩
    rw [← hPin] at h1
    have h2 : A x y' := to_y y' x h1
    exact hcom x x' y' hxx (fun h => hn (r.trans' h (r.symm' hyy))) h2
  have hQ' : ∀ x y, Q (Quotient.mk r x) (Quotient.mk r y) ↔ ¬ r x y ∧ A x y := by
    intro x y
    rw [hQ]
    constructor
    · rintro ⟨hn, y', hy, ha⟩
      refine ⟨hn, huni x x y' y (r.refl' x) (r.symm' hy) (fun h => hn ?_) ha⟩
      exact r.trans' h (r.symm' hy)
    · exact fun h => ⟨h.1, y, r.refl' y, h.2⟩
  -- the factors
  have hQt : Tight (flip Q) p := by
    intro a
    induction a using Quotient.inductionOn with
    | h y =>
      have h1 : F (flip Q) {Quotient.mk r y} = insert (Quotient.mk r y) (P y) := by
        rw [F_singleton, hPin]
      have h2 : F (flip Q) (insert (Quotient.mk r y) (P y)) =
          insert (Quotient.mk r y) (F (flip Q) (P y)) := by
        rw [insert_eq, F_union, h1, insert_eq, union_assoc,
          union_eq_right.2 (subset_F (P y))]
        ext; simp
      rw [h1, h2, card_insert_of_notMem (homit y), (hPfrag y).2.1, hpq]
  have hQlt : Fintype.card (Quotient r) < Fintype.card V := by
    have h1 := card_pre univ
    have h2 : pre univ = univ := by ext; simp [pre]
    rw [h2, card_univ, card_univ] at h1
    have h3 : 0 < Fintype.card (Quotient r) := Fintype.card_pos
    rw [h1]
    exact lt_mul_of_one_lt_left h3 h1h
  have hQi : IsIterated Q :=
    ih.apply hQlt hQo hQv hp (tight_flip hQo hQv hp hQt)
  have hsubd : ∀ w, (out (sub A r x0) w).card = b := fun w => (card_out_sub r x0 w).trans (hb _)
  have hsubt : Tight (flip (sub A r x0)) b := by
    intro w
    have : Nonempty {z // r x0 z} := ⟨w⟩
    have hdeg : ∀ w, (out (flip (sub A r x0)) w).card = b := fun w =>
      (card_out_sub (A := flip A) r x0 w).trans (hb' _)
    refine le_antisymm ?_
      (two_ball_bound (sub_orientation hA r x0).flip (sub_transitive hv hr x0).flip hdeg w)
    have lift : ∀ (Y : Finset {z // r x0 z}) (Z : Finset V),
        (∀ a ∈ Y, a.1 ∈ Z) → ∀ a ∈ F (flip (sub A r x0)) Y, a.1 ∈ F (flip A) Z := by
      intro Y Z hYZ a ha
      rcases mem_F.1 ha with ha | ⟨c, hc', hca⟩
      · exact mem_F.2 (.inl (hYZ a ha))
      · exact mem_F.2 (.inr ⟨c.1, hYZ c hc', hca⟩)
    rw [← card_map (Function.Embedding.subtype _)]
    refine (hPfrag w.1).2.2 _ (fun z hz => ?_) (fun z hz => ?_)
    · obtain ⟨u, -, rfl⟩ := mem_map.1 hz
      exact mem_cls.2 (r.trans' (r.symm' w.2) u.2)
    · obtain ⟨u, hu, rfl⟩ := mem_map.1 hz
      refine lift _ _ (fun a ha => lift _ _ (fun c hc' => ?_) a ha) u hu
      rw [mem_singleton.1 hc']
      exact mem_singleton_self _
  have hslt : Fintype.card {z // r x0 z} < Fintype.card V :=
    Fintype.card_subtype_lt h01
  have hHi : IsIterated (sub A r x0) :=
    ih.apply hslt (sub_orientation hA r x0) (sub_transitive hv hr x0) hsubd
      (tight_flip (sub_orientation hA r x0) (sub_transitive hv hr x0) hsubd hsubt)
  exact iterated_of_blocks hv hr hQ' x0 hQi hHi

/-! ## Minimum boundary equal to the degree -/

/-- The successor permutation case: the digraph is a power of a directed cycle. -/
lemma cycle_case (hA : IsOrientation A) (hv : IsVertexTransitive A) (hs : Strong A)
    {d : ℕ} (hd : ∀ x, (out A x).card = d) (hd0 : 0 < d) (hm : MinB A d)
    (hn : 2 * d < Fintype.card V)
    (harc : ∃ x y, A x y ∧ ∀ z, A x z → z ≠ y → A y z) : IsIterated A := by
  obtain ⟨x0, y0, h0, h1⟩ := harc
  have hex : ∀ x, ∃ y, A x y ∧ ∀ z, A x z → z ≠ y → A y z := by
    intro x
    obtain ⟨e, rfl⟩ := hv x0 x
    refine ⟨e y0, e.map_rel_iff.2 h0, fun z hz hne => ?_⟩
    obtain ⟨w, rfl⟩ := e.surjective z
    exact e.map_rel_iff.2 (h1 w (e.map_rel_iff.1 hz) fun h => hne (h ▸ rfl))
  choose f hf1 hf2 using hex
  have hfe : ∀ (e : A ≃r A) x, f (e x) = e (f x) := by
    intro e x
    by_contra hne
    have h2 : A (e x) (e (f x)) := e.map_rel_iff.2 (hf1 x)
    have h3 : A (f (e x)) (e (f x)) := hf2 _ _ h2 (Ne.symm hne)
    obtain ⟨w, hw⟩ := e.surjective (f (e x))
    rw [← hw] at h3 hne
    have h4 : A x w := e.map_rel_iff.1 (hw ▸ hf1 (e x))
    have h5 : A (f x) w := hf2 x w h4 fun h => hne (h ▸ rfl)
    exact hA _ _ h3 (e.map_rel_iff.2 h5)
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨e, he⟩ := hv (f x0) z
    exact ⟨e x0, by rw [hfe, he]⟩
  let σ : Equiv.Perm V := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩
  have hσ : ∀ x, σ x = f x := fun x => rfl
  have hstep : ∀ x z, A x z → z ≠ σ x → A (σ x) z := fun x z => hf2 x z
  have hcomm : ∀ (e : A ≃r A) (i : ℕ) x, (σ ^ i) (e x) = e ((σ ^ i) x) := by
    intro e i x
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hσ, hσ, hfe]
  let r : Setoid V := Equiv.Perm.SameCycle.setoid σ
  have hr_iff : ∀ x y, r x y ↔ ∃ i : ℕ, (σ ^ i) x = y := by
    intro x y
    constructor
    · exact fun h => h.exists_nat_pow_eq
    · rintro ⟨i, hi⟩
      exact ⟨i, by simpa using hi⟩
  have hr : Inv A r := by
    intro e x y
    rw [hr_iff, hr_iff]
    exact exists_congr fun i => by rw [hcomm, e.injective.eq_iff]
  have hcom : ∀ x x' z, r x x' → ¬ r x z → A x z → A x' z := by
    intro x x' z hxx hxz ha
    obtain ⟨i, rfl⟩ := (hr_iff _ _).1 hxx
    clear hxx
    induction i with
    | zero => simpa using ha
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hstep _ _ ih fun h => hxz ((hr_iff _ _).2 ⟨i + 1, by
        rw [pow_succ', Equiv.Perm.mul_apply, h]⟩)
  have hone : ∀ x y, r x y := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x, y, hxy⟩ := hcon
    set h := (cls r x).card with hh
    have hc : ∀ z, (cls r z).card = h := fun z => card_cls hv hr z x
    set L := bd A (cls r x) with hL
    have hbdL : ∀ z, bd A (cls r z) = L := by
      intro z
      obtain ⟨e, rfl⟩ := hv x z
      rw [cls_img hr, bd_img]
    have hdvd : h ∣ L := (incidence hv hr hc hbdL x).2
    have hsub : F A (cls r x) \ cls r x ⊆ out A x \ cls r x := by
      intro z hz
      obtain ⟨hz1, hz2⟩ := mem_sdiff.1 hz
      rcases mem_F.1 hz1 with hz1 | ⟨w, hw, hwz⟩
      · exact absurd hz1 hz2
      refine mem_sdiff.2 ⟨mem_out.2 (hcom w x z (r.symm' (mem_cls.1 hw)) (fun h => hz2 ?_) hwz),
        hz2⟩
      exact mem_cls.2 (r.trans' (mem_cls.1 hw) h)
    have hLd : L < d := by
      have h1 := card_le_card hsub
      have h2 : (out A x \ cls r x).card < (out A x).card := by
        refine card_lt_card ((ssubset_iff_of_subset sdiff_subset).2 ⟨f x, ?_, fun h => ?_⟩)
        · exact mem_out.2 (hf1 x)
        · exact (mem_sdiff.1 h).2 (mem_cls.2 ((hr_iff _ _).2 ⟨1, by simp [hσ]⟩))
      rw [hd] at h2
      exact lt_of_le_of_lt h1 h2
    have hL0 : 0 < L := by
      refine Nat.pos_of_ne_zero fun h0 => ?_
      have hE0 : F A (cls r x) \ cls r x = ∅ := card_eq_zero.1 h0
      have hcl : Closed A (cls r x) := by
        intro a haK c hac
        by_contra hcK
        have : c ∈ F A (cls r x) \ cls r x := mem_sdiff.2 ⟨mem_F.2 (.inr ⟨a, haK, hac⟩), hcK⟩
        simp [hE0] at this
      have hu := hs _ ⟨x, self_mem_cls r x⟩ hcl
      exact hxy (mem_cls.1 (hu ▸ mem_univ y))
    have hhL : h ≤ L := Nat.le_of_dvd hL0 hdvd
    have hadm : Adm A (cls r x) := by
      refine ⟨⟨x, self_mem_cls r x⟩, fun hu => ?_⟩
      have h1 := card_F (A := A) (cls r x)
      rw [hu, card_univ] at h1
      omega
    have := hm.1 _ hadm
    omega
  -- a single cycle
  set n := Fintype.card V with hnV
  have hn0 : NeZero n := ⟨by omega⟩
  have hcyc : σ.IsCycleOn (univ : Finset V) := by
    refine ⟨by simp [Set.bijOn_univ], fun a _ b _ => hone a b⟩
  have hinj : Function.Injective (fun j : ZMod n => (σ ^ j.val) x0) := by
    intro i j hij
    have := (hcyc.pow_apply_eq_pow_apply (mem_univ x0)).1 hij
    rw [card_univ, ← hnV] at this
    exact ZMod.val_injective n (Nat.ModEq.eq_of_lt_of_lt this (ZMod.val_lt i) (ZMod.val_lt j))
  have hbij : Function.Bijective (fun j : ZMod n => (σ ^ j.val) x0) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by rw [ZMod.card]⟩
  let φ : ZMod n ≃ V := Equiv.ofBijective _ hbij
  have hpow : ∀ (x : V) (a : ℕ), (σ ^ a) x = (σ ^ (a % n)) x := by
    intro x a
    have := (hcyc.pow_apply_eq_pow_apply (mem_univ x) (m := a) (n := a % n)).2
    rw [card_univ, ← hnV] at this
    exact this (Nat.mod_modEq a n).symm
  -- the predecessors of a vertex form an interval
  have hback : ∀ (x : V) (j i : ℕ), j < n → i < j → A x ((σ ^ j) x) →
      A ((σ ^ i) x) ((σ ^ j) x) := by
    intro x j i hj hij ha
    induction i with
    | zero => simpa using ha
    | succ i ih =>
      have h1 := ih (by omega)
      rw [pow_succ', Equiv.Perm.mul_apply]
      refine hstep _ _ h1 fun h => ?_
      rw [← Equiv.Perm.mul_apply, ← pow_succ'] at h
      have := (hcyc.pow_apply_eq_pow_apply (mem_univ x)).1 h
      rw [card_univ, ← hnV] at this
      have := Nat.ModEq.eq_of_lt_of_lt this hj (by omega)
      omega
  have hpred : ∀ z : V, ∀ m, 1 ≤ m → m ≤ d → A ((σ ^ (n - m)) z) z := by
    intro z
    let P := (range n).filter (fun m => 1 ≤ m ∧ A ((σ ^ (n - m)) z) z)
    have hcancel : ∀ a b, a + b = n → (σ ^ a) ((σ ^ b) z) = z := by
      intro a b h
      rw [← Equiv.Perm.mul_apply, ← pow_add, h, hpow z n, Nat.mod_self]
      rfl
    have hdown : ∀ m ∈ P, ∀ m', 1 ≤ m' → m' ≤ m → m' ∈ P := by
      intro m hm' m' h1 h2
      obtain ⟨hmn, hm1, ha⟩ := mem_filter.1 hm'
      rw [mem_range] at hmn
      have e1 : (σ ^ m) ((σ ^ (n - m)) z) = z := hcancel _ _ (by omega)
      have := hback ((σ ^ (n - m)) z) m (m - m') hmn (by omega) (by rwa [e1])
      rw [e1, ← Equiv.Perm.mul_apply, ← pow_add,
        show m - m' + (n - m) = n - m' by omega] at this
      exact mem_filter.2 ⟨mem_range.2 (by omega), h1, this⟩
    have hPc : P.card = d := by
      have hin : (out (flip A) z).card = d := (degree_eq hv z z).2.trans (hd z)
      rw [← hin]
      refine card_bij (fun m _ => (σ ^ (n - m)) z) (fun m hm' => ?_) (fun a ha b hb h => ?_)
        (fun w hw => ?_)
      · exact mem_out.2 (mem_filter.1 hm').2.2
      · obtain ⟨ha1, ha2, -⟩ := mem_filter.1 ha
        obtain ⟨hb1, hb2, -⟩ := mem_filter.1 hb
        rw [mem_range] at ha1 hb1
        have := (hcyc.pow_apply_eq_pow_apply (mem_univ z)).1 h
        rw [card_univ, ← hnV] at this
        have := Nat.ModEq.eq_of_lt_of_lt this (by omega) (by omega)
        omega
      · have hwz : A w z := (mem_out (A := flip A)).1 hw
        obtain ⟨m, hm'⟩ := (hr_iff _ _).1 (hone w z)
        rw [hpow] at hm'
        set j := m % n with hj
        have hjn : j < n := Nat.mod_lt _ (by omega)
        have hj0 : j ≠ 0 := by
          intro h
          rw [h] at hm'
          exact hA.irrefl z (by rwa [show w = z from hm'] at hwz)
        have e1 : (σ ^ (n - j)) z = w := by
          rw [← hm', ← Equiv.Perm.mul_apply, ← pow_add, show n - j + j = n by omega, hpow w n,
            Nat.mod_self]
          rfl
        exact ⟨j, mem_filter.2 ⟨mem_range.2 hjn, by omega, e1 ▸ hwz⟩, e1⟩
    intro m h1 h2
    refine (mem_filter.1 (?_ : m ∈ P)).2.2
    by_contra hm'
    have : P ⊆ Ico 1 m := by
      intro a ha
      have ha1 := (mem_filter.1 ha).2.1
      refine mem_Ico.2 ⟨ha1, ?_⟩
      by_contra h
      exact hm' (hdown a ha m h1 (by omega))
    have := card_le_card this
    rw [Nat.card_Ico, hPc] at this
    omega
  have hsucc : ∀ (x : V) (m : ℕ), 1 ≤ m → m ≤ d → A x ((σ ^ m) x) := by
    intro x m h1 h2
    have := hpred ((σ ^ m) x) m h1 h2
    rwa [← Equiv.Perm.mul_apply, ← pow_add, show n - m + m = n by omega, hpow x n,
      Nat.mod_self, pow_zero, Equiv.Perm.one_apply] at this
  have hchar : ∀ x y, A x y ↔ ∃ m, 1 ≤ m ∧ m ≤ d ∧ y = (σ ^ m) x := by
    intro x y
    have hsub : (Icc 1 d).image (fun m => (σ ^ m) x) = out A x := by
      refine eq_of_subset_of_card_le (fun z hz => ?_) ?_
      · obtain ⟨m, hm', rfl⟩ := mem_image.1 hz
        obtain ⟨h1, h2⟩ := mem_Icc.1 hm'
        exact mem_out.2 (hsucc x m h1 h2)
      · rw [card_image_of_injOn, Nat.card_Icc, hd]
        · omega
        intro a ha b hb h
        simp only [coe_Icc, Set.mem_Icc] at ha hb
        have := (hcyc.pow_apply_eq_pow_apply (mem_univ x)).1 h
        rw [card_univ, ← hnV] at this
        exact Nat.ModEq.eq_of_lt_of_lt this (by omega) (by omega)
    rw [← mem_out (A := A), ← hsub, mem_image]
    constructor
    · rintro ⟨m, hm', rfl⟩
      exact ⟨m, (mem_Icc.1 hm').1, (mem_Icc.1 hm').2, rfl⟩
    · rintro ⟨m, h1, h2, rfl⟩
      exact ⟨m, mem_Icc.2 ⟨h1, h2⟩, rfl⟩
  have hφ : ∀ j : ZMod n, φ j = (σ ^ j.val) x0 := fun j => rfl
  have hshift : ∀ (j : ZMod n) (m : ℕ), (σ ^ m) (φ j) = φ (j + m) := by
    intro j m
    rw [hφ, hφ, ← Equiv.Perm.mul_apply, ← pow_add, hpow]
    congr 3
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod, add_comm]
  refine .cycle n d hd0 hn φ.symm fun x y => ?_
  obtain ⟨i, rfl⟩ := φ.surjective x
  obtain ⟨j, rfl⟩ := φ.surjective y
  rw [hchar, φ.symm_apply_apply, φ.symm_apply_apply]
  refine exists_congr fun m => and_congr_right' (and_congr_right' ?_)
  rw [hshift, φ.injective.eq_iff]

/-- With more than `2 * d + 1` vertices and minimum boundary `d`, either the digraph or its
reverse has two vertices with the same out-neighbourhood, or an arc `x → y` with every other
successor of `x` a successor of `y`. -/
lemma twin_or_arc (hA : IsOrientation A) (hv : IsVertexTransitive A) {d : ℕ}
    (hd : ∀ x, (out A x).card = d) (ht : Tight A d) (ht' : Tight (flip A) d) (hm : MinB A d)
    (hd0 : 0 < d) (hn : 2 * d + 2 ≤ Fintype.card V) :
    ∃ R : V → V → Prop, (R = A ∨ R = flip A) ∧
      ((∃ x y, x ≠ y ∧ out R x = out R y) ∨
        ∃ x y, R x y ∧ ∀ z, R x z → z ≠ y → R y z) := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨x0⟩ := this
  have hd' : ∀ x, (out (flip A) x).card = d := fun x => (degree_eq hv x x).2.trans (hd x)
  by_cases hsmall : Fintype.card V = 2 * d + 2
  · have h1 : F A (F A {x0}) ≠ univ := by
      intro h
      have := ht x0
      rw [h, card_univ] at this
      omega
    obtain ⟨y, hy⟩ : ∃ y, y ∉ F A (F A {x0}) := by
      by_contra h
      push Not at h
      exact h1 (eq_univ_of_forall h)
    have hdis : Disjoint (F A {x0}) (F (flip A) {y}) := by
      refine disjoint_left.2 fun z hz hz' => hy ?_
      rw [F_singleton] at hz'
      rcases mem_insert.1 hz' with rfl | h
      · exact subset_F _ hz
      · exact mem_F.2 (.inr ⟨z, hz, (mem_out (A := flip A)).1 h⟩)
    have hun : F A {x0} ∪ F (flip A) {y} = univ := by
      refine eq_univ_of_card _ ?_
      rw [card_union_of_disjoint hdis, card_F_singleton hA, card_F_singleton hA.flip, hd, hd']
      omega
    have hyx : y ≠ x0 := fun h => hy (h ▸ subset_F _ (subset_F _ (mem_singleton_self _)))
    have hsub : out A y ⊆ F A {x0} := by
      intro z hz
      rcases mem_union.1 (hun.symm ▸ mem_univ z) with h | h
      · exact h
      rw [F_singleton] at h
      rcases mem_insert.1 h with rfl | h
      · exact absurd (mem_out.1 hz) (hA.irrefl _)
      · exact absurd (mem_out.1 h) (hA _ _ (mem_out.1 hz))
    refine ⟨A, .inl rfl, ?_⟩
    rw [F_singleton] at hsub
    by_cases h : A y x0
    · refine .inr ⟨y, x0, h, fun z hz hne => ?_⟩
      rcases mem_insert.1 (hsub (mem_out.2 hz)) with h' | h'
      · exact absurd h' hne
      · exact mem_out.1 h'
    · refine .inl ⟨y, x0, hyx, eq_of_subset_of_card_le (fun z hz => ?_) (by rw [hd, hd])⟩
      rcases mem_insert.1 (hsub hz) with rfl | h'
      · exact absurd (mem_out.1 hz) h
      · exact h'
  -- at least `2 * d + 3` vertices
  · let C : (V → V → Prop) → Finset V → Prop := fun R X => Frag R d X ∧ 2 ≤ X.card
    have hFx : Frag A d (F A {x0}) := by
      have h1 := card_F (A := A) (F A {x0})
      rw [ht, card_F_singleton hA, hd] at h1
      refine ⟨⟨⟨x0, subset_F _ (mem_singleton_self _)⟩, fun h => ?_⟩, by omega⟩
      have := ht x0
      rw [h, card_univ] at this
      omega
    obtain ⟨hext, hextc⟩ := hFx.exterior hm
    rw [card_F_singleton hA, hd] at hextc
    obtain ⟨X, hX, hXmin⟩ := exists_min_image
      (univ.filter (fun X => C A X ∨ C (flip A) X)) card
      ⟨(F A (F A {x0}))ᶜ, mem_filter.2 ⟨mem_univ _, .inr ⟨hext, by omega⟩⟩⟩
    have hXsmall : X.card + 2 * d + 1 ≤ Fintype.card V := by
      have := hXmin (F A (F A {x0}))ᶜ (mem_filter.2 ⟨mem_univ _, .inr ⟨hext, by omega⟩⟩)
      omega
    have main : ∀ R : V → V → Prop, IsOrientation R → IsVertexTransitive R →
        (∀ x, (out R x).card = d) → Tight R d → MinB R d → C R X →
        (∀ Y, C R Y → X.card ≤ Y.card) →
        (∃ x y, x ≠ y ∧ out R x = out R y) ∨
          ∃ x y, R x y ∧ ∀ z, R x z → z ≠ y → R y z := by
      intro R hR hRv hRd hRt hRm hRX hmin
      have hinside : ∀ x ∈ X, ∀ y ∈ X, R x y → X ⊆ F R {x} := by
        intro x hx y hy hxy
        have hxF : x ∈ F R {x} := subset_F _ (mem_singleton_self _)
        have hyF : y ∈ F R {x} := by
          rw [F_singleton]; exact mem_insert_of_mem (mem_out.2 hxy)
        have hne : x ≠ y := fun h => hR.irrefl y (h ▸ hxy)
        have h2 : 2 ≤ (X ∩ F R {x}).card :=
          one_lt_card.2 ⟨x, mem_inter.2 ⟨hx, hxF⟩, y, mem_inter.2 ⟨hy, hyF⟩, hne⟩
        have hFF : bd R (F R {x}) = d := by
          have h1 := card_F (A := R) (F R {x})
          rw [hRt, card_F_singleton hR, hRd] at h1
          omega
        have hU : (F R (X ∪ F R {x})).card < Fintype.card V := by
          have h1 := card_union_add_card_inter (F R X) (F R (F R {x}))
          rw [← F_union] at h1
          have h3 : d + 1 ≤ (F R X ∩ F R (F R {x})).card := by
            rw [← hRd x, ← card_F_singleton hR]
            exact card_le_card (subset_inter (F_mono (singleton_subset_iff.2 hx)) (subset_F _))
          have h4 := card_F (A := R) X
          have h5 := hRX.1.2
          have h6 := hRt x
          omega
        have hUa : Adm R (X ∪ F R {x}) := by
          refine ⟨⟨x, mem_union_left _ hx⟩, fun h => ?_⟩
          rw [h, card_univ] at hU
          omega
        have hIa : Adm R (X ∩ F R {x}) := by
          refine ⟨card_pos.1 (by omega), fun h => hRX.1.1.2 ?_⟩
          exact univ_subset_iff.1 (h ▸ F_mono inter_subset_left)
        have h3 := hRm.1 _ hUa
        have h4 := hRm.1 _ hIa
        have h5 := bd_submodular (A := R) X (F R {x})
        have h6 := hRX.1.2
        have h7 := hmin _ ⟨⟨hIa, by omega⟩, h2⟩
        have h8 : X ∩ F R {x} = X := eq_of_subset_of_card_le inter_subset_left h7
        exact h8 ▸ inter_subset_right
      -- vertices without successors inside `X` see exactly the boundary
      have hsink : ∀ u ∈ X, (∀ w ∈ X, ¬ R u w) → out R u = F R X \ X := by
        intro u hu hno
        refine eq_of_subset_of_card_le (fun w hw => ?_) ?_
        · exact mem_sdiff.2 ⟨mem_F.2 (.inr ⟨u, hu, mem_out.1 hw⟩),
            fun h => hno w h (mem_out.1 hw)⟩
        · rw [hRd]; exact hRX.1.2.le
      have honly : ∀ x ∈ X, ∀ y ∈ X, R x y → ∀ u ∈ X, u ≠ x → ∀ w ∈ X, ¬ R u w := by
        intro x hx y hy hxy u hu hux w hw huw
        have h1 := hinside x hx y hy hxy hu
        have h2 := hinside u hu w hw huw hx
        rw [F_singleton, mem_insert, mem_out] at h1 h2
        exact hR _ _ (h1.resolve_left hux) (h2.resolve_left (Ne.symm hux))
      have htwin : ∀ u ∈ X, ∀ w ∈ X, u ≠ w → (∀ z ∈ X, ¬ R u z) → (∀ z ∈ X, ¬ R w z) →
          ∃ x y, x ≠ y ∧ out R x = out R y := fun u hu w hw hne h1 h2 =>
        ⟨u, w, hne, (hsink u hu h1).trans (hsink w hw h2).symm⟩
      by_cases harc : ∃ x ∈ X, ∃ y ∈ X, R x y
      · obtain ⟨x, hx, y, hy, hxy⟩ := harc
        have hne : y ≠ x := fun h => hR.irrefl x (h ▸ hxy)
        rcases hRX.2.lt_or_eq with h3 | h2
        · have : 1 < (X.erase x).card := by
            rw [card_erase_of_mem hx]; omega
          obtain ⟨u, hu, w, hw, huw⟩ := one_lt_card.1 this
          rw [mem_erase] at hu hw
          exact .inl (htwin u hu.2 w hw.2 huw (honly x hx y hy hxy u hu.2 hu.1)
            (honly x hx y hy hxy w hw.2 hw.1))
        · have hXeq : {x, y} = X :=
            eq_of_subset_of_card_le (by
              intro z hz
              rcases mem_insert.1 hz with rfl | hz
              · exact hx
              · rw [mem_singleton.1 hz]; exact hy)
              (by rw [card_pair hne.symm]; omega)
          refine .inr ⟨x, y, hxy, fun z hz hzy => mem_out.1 ?_⟩
          rw [hsink y hy (honly x hx y hy hxy y hy hne)]
          refine mem_sdiff.2 ⟨mem_F.2 (.inr ⟨x, hx, hz⟩), fun h => ?_⟩
          rw [← hXeq, mem_insert, mem_singleton] at h
          rcases h with rfl | rfl
          · exact hR.irrefl _ hz
          · exact hzy rfl
      · push Not at harc
        obtain ⟨u, hu, w, hw, huw⟩ := one_lt_card.1 hRX.2
        exact .inl (htwin u hu w hw huw (harc u hu) (harc w hw))
    rcases (mem_filter.1 hX).2 with h | h
    · exact ⟨A, .inl rfl, main A hA hv hd ht hm h fun Y hY =>
        hXmin Y (mem_filter.2 ⟨mem_univ _, .inl hY⟩)⟩
    · exact ⟨flip A, .inr rfl, main (flip A) hA.flip hv.flip hd' ht' hm.flip h fun Y hY =>
        hXmin Y (mem_filter.2 ⟨mem_univ _, .inr hY⟩)⟩

/-! ## The classification -/

lemma strong_case (hA : IsOrientation A) (hv : IsVertexTransitive A) (hs : Strong A)
    {d : ℕ} (hd : ∀ x, (out A x).card = d) (hd0 : 0 < d) (ht : Tight A d)
    [Nonempty V] (ih : Smaller.{u} (Fintype.card V)) : IsIterated A := by
  obtain ⟨x0⟩ := ‹Nonempty V›
  have hd' : ∀ x, (out (flip A) x).card = d := fun x => (degree_eq hv x x).2.trans (hd x)
  have ht' : Tight (flip A) d := tight_flip hA.flip hv.flip hd' ht
  have hsing : Adm A {x0} := by
    refine ⟨singleton_nonempty _, fun h => ?_⟩
    obtain ⟨y, hy⟩ := card_pos.1 ((hd' x0).symm ▸ hd0)
    have hy' : A y x0 := (mem_out (A := flip A)).1 hy
    have : y ∈ F A {x0} := h ▸ mem_univ y
    rw [F_singleton, mem_insert, mem_out] at this
    rcases this with rfl | h'
    · exact hA.irrefl _ hy'
    · exact hA _ _ h' hy'
  obtain ⟨X0, hX0, hXmin⟩ := exists_min_image (univ.filter (Adm A)) (bd A)
    ⟨{x0}, mem_filter.2 ⟨mem_univ _, hsing⟩⟩
  set k := bd A X0 with hk
  have hmin : ∀ X, Adm A X → k ≤ bd A X := fun X hX => hXmin X (mem_filter.2 ⟨mem_univ _, hX⟩)
  have hm : MinB A k := by
    refine ⟨hmin, fun Y hY => ?_⟩
    obtain ⟨h1, -, h3⟩ := exterior hY
    exact (hmin _ h1).trans h3
  have hX0f : Frag A k X0 := ⟨(mem_filter.1 hX0).2, rfl⟩
  have hkd : k ≤ d := by
    have h1 := hmin _ hsing
    have h2 := card_F (A := A) {x0}
    rw [card_F_singleton hA, hd, card_singleton] at h2
    omega
  rcases hkd.lt_or_eq with hlt | heq
  · obtain ⟨H, hH, hHmin⟩ := exists_min_image
      (univ.filter (fun X => Frag A k X ∨ Frag (flip A) k X)) card
      ⟨X0, mem_filter.2 ⟨mem_univ _, .inl hX0f⟩⟩
    have hmin' : ∀ X, Frag A k X ∨ Frag (flip A) k X → H.card ≤ X.card :=
      fun X hX => hHmin X (mem_filter.2 ⟨mem_univ _, hX⟩)
    have main : ∀ R : V → V → Prop, IsOrientation R → IsVertexTransitive R → Strong R →
        (∀ x, (out R x).card = d) → Tight (flip R) d → MinB R k → Frag R k H →
        (∀ X, Frag R k X ∨ Frag (flip R) k X → H.card ≤ X.card) → IsIterated R := by
      intro R hR hRv hRs hRd hRt hRm hRH hRmin
      obtain ⟨r, hr, hc, hfr, hsat, h1⟩ := atom_partition hR hRv hRd hRm hlt hRH hRmin
      have hcom := common_successors hR hRv hRs hRd hRt hRm hlt hr hc hfr hsat
      have htwo : ∃ x y, ¬ r x y := by
        by_contra h
        push Not at h
        refine (hfr x0).1.2 (univ_subset_iff.1 fun y _ => subset_F _ (mem_cls.2 (h x0 y)))
      exact product_step hR hRv hRs hRd hRt hRm hr hc h1 htwo hcom (fun x => (hfr x).2) ih
    rcases (mem_filter.1 hH).2 with h | h
    · exact main A hA hv hs hd ht' hm h hmin'
    · exact (main (flip A) hA.flip hv.flip hs.flip hd' ht hm.flip h
        fun X hX => hmin' X hX.symm).reverse
  · rw [heq] at hm
    have hge : 2 * d + 1 ≤ Fintype.card V := by
      rw [← ht x0]; exact card_le_univ _
    by_cases htour : Fintype.card V = 2 * d + 1
    · refine .tournament ⟨hA, hv, fun x y hxy => ?_, d, fun x => ?_⟩
      · have h1 : insert x (out A x ∪ out (flip A) x) = univ := by
          refine eq_univ_of_card _ ?_
          rw [card_insert_of_notMem, card_union_of_disjoint, hd, hd']
          · omega
          · exact disjoint_left.2 fun z hz hz' => hA _ _ (mem_out.1 hz) ((mem_out (A := flip A)).1 hz')
          · simp only [mem_union, mem_out, flip, or_self]; exact hA.irrefl x
        have h2 : y ∈ insert x (out A x ∪ out (flip A) x) := h1 ▸ mem_univ y
        rcases mem_insert.1 h2 with h2 | h2
        · exact absurd h2.symm hxy
        rcases mem_union.1 h2 with h2 | h2
        · exact .inl (mem_out.1 h2)
        · exact .inr ((mem_out (A := flip A)).1 h2)
      · constructor
        · rw [← hd x, ← Set.ncard_coe_finset]; congr 1; ext; simp
        · rw [← hd' x, ← Set.ncard_coe_finset]; congr 1; ext; simp [flip]
    · have hn : 2 * d + 2 ≤ Fintype.card V := by omega
      obtain ⟨R, hR, hcase⟩ := twin_or_arc hA hv hd ht ht' hm hd0 hn
      have main : ∀ R : V → V → Prop, IsOrientation R → IsVertexTransitive R → Strong R →
          (∀ x, (out R x).card = d) → Tight (flip R) d → MinB R d →
          ((∃ x y, x ≠ y ∧ out R x = out R y) ∨
            ∃ x y, R x y ∧ ∀ z, R x z → z ≠ y → R y z) → IsIterated R := by
        intro R hR hRv hRs hRd hRt hRm hcase
        rcases hcase with ⟨x, y, hxy, he⟩ | harc
        swap
        · exact cycle_case hR hRv hRs hRd hd0 hRm (by omega) harc
        let r : Setoid V := Setoid.ker (out R)
        have hr_iff : ∀ a b, r a b ↔ out R a = out R b := fun a b => Iff.rfl
        have hr : Inv R r := by
          intro e a b
          rw [hr_iff, hr_iff, out_img, out_img]
          exact (map_injective _).eq_iff
        have hind : ∀ a b, r a b → ¬ R a b := by
          intro a b hab h
          have : b ∈ out R b := (hr_iff _ _).1 hab ▸ mem_out.2 h
          exact hR.irrefl b (mem_out.1 this)
        have hbd : ∀ a, bd R (cls r a) = d := by
          intro a
          have : F R (cls r a) \ cls r a = out R a := by
            ext z
            rw [mem_sdiff, mem_F]
            constructor
            · rintro ⟨h | ⟨w, hw, hwz⟩, h2⟩
              · exact absurd h h2
              rw [(hr_iff _ _).1 (mem_cls.1 hw)]
              exact mem_out.2 hwz
            · intro h
              exact ⟨.inr ⟨a, self_mem_cls r a, mem_out.1 h⟩,
                fun h' => hind a z (mem_cls.1 h') (mem_out.1 h)⟩
          rw [bd, this, hRd]
        have h1 : 1 < (cls r x).card :=
          one_lt_card.2 ⟨x, self_mem_cls r x, y, mem_cls.2 ((hr_iff _ _).2 he), hxy⟩
        have htwo : ∃ a b, ¬ r a b := by
          obtain ⟨z, hz⟩ := card_pos.1 ((hRd x).symm ▸ hd0)
          exact ⟨x, z, fun h => hind x z h (mem_out.1 hz)⟩
        refine product_step hR hRv hRs hRd hRt hRm hr (fun a => card_cls hRv hr a x) h1 htwo
          (fun a a' b haa _ hab => ?_) hbd ih
        exact mem_out.1 ((hr_iff _ _).1 haa ▸ mem_out.2 hab)
      rcases hR with rfl | rfl
      · exact main R hA hv hs hd ht' hm hcase
      · exact (main (flip A) hA.flip hv.flip hs.flip hd' ht hm.flip hcase).reverse

theorem iterated_of_seymour {V : Type u} [Fintype V] {A : V → V → Prop} (hA : IsOrientation A)
    (hv : IsVertexTransitive A) (hsey : ∀ x, (secondSphere A x).card ≤ (out A x).card) :
    IsIterated A := by
  have main : ∀ n, ∀ (W : Type u) [Fintype W] (B : W → W → Prop), Fintype.card W = n →
      IsOrientation B → IsVertexTransitive B →
      (∀ x, (secondSphere B x).card ≤ (out B x).card) → IsIterated B := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro W _ B hW hB hBv hBs
      have ih : Smaller.{u} (Fintype.card W) := by
        intro W' _ B' h1 h2 h3 h4
        exact ihn _ (hW ▸ h1) W' B' rfl h2 h3 h4
      rcases isEmpty_or_nonempty W with hE | hne
      · exact .edgeless fun x => (hE.false x).elim
      obtain ⟨d, hd, hd'⟩ := exists_degree hBv
      rcases Nat.eq_zero_or_pos d with rfl | hd0
      · refine .edgeless fun x y h => ?_
        have : y ∈ out B x := mem_out.2 h
        rw [card_eq_zero.1 (hd x)] at this
        simp at this
      have ht := tight_of_seymour hB hBv hd hBs
      by_cases hs : Strong B
      · exact strong_case hB hBv hs hd hd0 ht ih
      -- not strong: there are no arcs between strong components
      have hback : ∀ X : Finset W, Closed B X → ∀ x y, B x y → y ∈ X → x ∈ X := by
        intro X hX x y hxy hy
        by_contra hx
        have h1 : ∑ a ∈ X, (out B a).card = ∑ _a ∈ X, d := sum_congr rfl fun a _ => hd a
        have h2 : ∑ a ∈ X, (out (flip B) a).card = ∑ _a ∈ X, d := sum_congr rfl fun a _ => hd' a
        have h3 : ∑ a ∈ X, (out B a).card = ∑ c ∈ X, (out (flip B) c ∩ X).card := by
          have e1 : ∀ a ∈ X, (out B a).card = ∑ c ∈ X, if B a c then 1 else 0 := by
            intro a ha
            rw [← card_filter]
            congr 1
            ext c
            rw [mem_out, mem_filter]
            exact ⟨fun h => ⟨hX a ha c h, h⟩, fun h => h.2⟩
          have e2 : ∀ c ∈ X, (out (flip B) c ∩ X).card = ∑ a ∈ X, if B a c then 1 else 0 := by
            intro c _
            rw [← card_filter]
            congr 1
            ext a
            rw [mem_inter, mem_out, mem_filter]
            exact and_comm
          rw [sum_congr rfl e1, sum_congr rfl e2]
          exact sum_comm
        have h4 : ∑ c ∈ X, (out (flip B) c ∩ X).card < ∑ c ∈ X, (out (flip B) c).card := by
          refine sum_lt_sum (fun c _ => card_le_card inter_subset_left) ⟨y, hy, ?_⟩
          refine card_lt_card ((ssubset_iff_of_subset inter_subset_left).2 ⟨x, ?_, fun h => ?_⟩)
          · exact mem_out.2 hxy
          · exact hx (mem_inter.1 h).2
        omega
      let r : Setoid W :=
        { r := fun x y => ∀ X : Finset W, Closed B X → (x ∈ X ↔ y ∈ X)
          iseqv :=
            { refl := fun _ _ _ => Iff.rfl
              symm := fun h X hX => (h X hX).symm
              trans := fun h h' X hX => (h X hX).trans (h' X hX) } }
      have harc : ∀ x y, B x y → r x y := fun x y hxy X hX =>
        ⟨fun h => hX x h y hxy, fun h => hback X hX x y hxy h⟩
      have hr : Inv B r := by
        have step : ∀ (e : B ≃r B) x y, r x y → r (e x) (e y) := by
          intro e x y h X hX
          have hX' : Closed B (img e.symm X) := by
            intro a ha b hab
            rw [mem_img] at ha ⊢
            exact hX _ ha _ (e.symm.symm.map_rel_iff.2 hab)
          have := h _ hX'
          rwa [mem_img, mem_img] at this
        intro e x y
        refine ⟨fun h => ?_, step e x y⟩
        have := step e.symm _ _ h
        rwa [e.symm_apply_apply, e.symm_apply_apply] at this
      obtain ⟨X, hXne, hXc, hXu⟩ : ∃ X : Finset W, X.Nonempty ∧ Closed B X ∧ X ≠ univ := by
        unfold Strong at hs
        push Not at hs
        exact hs
      obtain ⟨x0, hx0⟩ := hXne
      obtain ⟨x1, hx1⟩ : ∃ x1, x1 ∉ X := by
        by_contra h
        push Not at h
        exact hXu (eq_univ_of_forall h)
      have h01 : ¬ r x0 x1 := fun h => hx1 ((h X hXc).1 hx0)
      have hcl : Closed B (cls r x0) := fun a ha b hab =>
        mem_cls.2 (r.trans' (mem_cls.1 ha) (harc a b hab))
      have hsubd : ∀ w, (out (sub B r x0) w).card = d := by
        intro w
        rw [card_out_sub, inter_eq_left.2, hd]
        exact fun z hz => mem_cls.2 (harc _ _ (mem_out.1 hz))
      have hsubt : Tight (sub B r x0) d := by
        intro w
        refine le_antisymm ?_ (two_ball_bound (sub_orientation hB r x0)
          (sub_transitive hBv hr x0) hsubd w)
        have lift : ∀ (Y : Finset {z // r x0 z}) (Z : Finset W),
            (∀ a ∈ Y, a.1 ∈ Z) → ∀ a ∈ F (sub B r x0) Y, a.1 ∈ F B Z := by
          intro Y Z hYZ a ha
          rcases mem_F.1 ha with ha | ⟨c, hc', hca⟩
          · exact mem_F.2 (.inl (hYZ a ha))
          · exact mem_F.2 (.inr ⟨c.1, hYZ c hc', hca⟩)
        rw [← ht w.1, ← card_map (Function.Embedding.subtype _)]
        refine card_le_card fun z hz => ?_
        obtain ⟨a, ha, rfl⟩ := mem_map.1 hz
        refine lift _ _ (fun a ha => lift _ _ (fun c hc' => ?_) a ha) a ha
        rw [mem_singleton.1 hc']
        exact mem_singleton_self _
      have h1 : 1 < (cls r x0).card := by
        obtain ⟨y, hy⟩ := card_pos.1 ((hd x0).symm ▸ hd0)
        refine one_lt_card.2 ⟨x0, self_mem_cls r x0, y, mem_cls.2 (harc _ _ (mem_out.1 hy)), ?_⟩
        rintro rfl
        exact hB.irrefl _ (mem_out.1 hy)
      let Q : Quotient r → Quotient r → Prop := fun _ _ => False
      have hQ : ∀ x y, Q (Quotient.mk r x) (Quotient.mk r y) ↔ ¬ r x y ∧ B x y := fun x y =>
        ⟨False.elim, fun h => h.1 (harc x y h.2)⟩
      exact iterated_of_blocks hBv hr hQ x0
        (.edgeless fun _ _ h => h)
        (ih.apply (Fintype.card_subtype_lt h01) (sub_orientation hB r x0)
          (sub_transitive hBv hr x0) hsubd hsubt)
  exact main _ V A rfl hA hv hsey

/-! ## The converse -/

lemma card_cycle_interval {n a b : ℕ} [NeZero n] (x : ZMod n) (h : a + b ≤ n) :
    ((Ico a (a + b)).image (fun j : ℕ => x + (j : ZMod n))).card = b := by
  rw [card_image_of_injOn, Nat.card_Ico]
  · omega
  intro i hi j hj hij
  simp only [coe_Ico, Set.mem_Ico] at hi hj
  have h1 := (ZMod.natCast_eq_natCast_iff i j n).1 (add_left_cancel hij)
  exact Nat.ModEq.eq_of_lt_of_lt h1 (by omega) (by omega)

/-- The three properties of the converse. -/
def Good (A : V → V → Prop) : Prop :=
  IsOrientation A ∧ IsVertexTransitive A ∧ ∃ d, (∀ x, (out A x).card = d) ∧ Tight A d

lemma good_of_iterated {V : Type u} {A : V → V → Prop} (h : IsIterated A) :
    ∀ [Fintype V], Good A := by
  induction h with
  | @edgeless V _ A h =>
    intro _
    have ho : ∀ x, out A x = ∅ := fun x => by
      ext; simp [h]
    have hF : ∀ X, F A X = X := fun X => by
      ext; simp [mem_F, h]
    refine ⟨fun x y hxy => (h _ _ hxy).elim, fun x y => ?_, 0, fun x => by rw [ho]; rfl,
      fun x => by simp [hF]⟩
    exact ⟨⟨Equiv.swap x y, fun {a b} => iff_of_false (h _ _) (h _ _)⟩, Equiv.swap_apply_left x y⟩
  | @cycle V A n k hk hn e h =>
    intro _
    have : NeZero n := ⟨by omega⟩
    have hor : IsOrientation A := by
      intro x y hxy hyx
      rw [h] at hxy hyx
      obtain ⟨i, hi1, hi2, hi⟩ := hxy
      obtain ⟨j, hj1, hj2, hj⟩ := hyx
      have h1 : ((i + j : ℕ) : ZMod n) = 0 := by
        push_cast
        linear_combination -hi - hj
      rw [ZMod.natCast_eq_zero_iff] at h1
      have := Nat.le_of_dvd (by omega) h1
      omega
    have hvt : IsVertexTransitive A := by
      intro x y
      let t : V ≃ V := e.trans ((Equiv.addRight (e y - e x)).trans e.symm)
      have ht : ∀ z, e (t z) = e z + (e y - e x) := fun z => by simp [t]
      refine ⟨⟨t, fun {a b} => ?_⟩, e.injective ?_⟩
      · rw [h, h, ht, ht]
        refine exists_congr fun j => and_congr_right' (and_congr_right' ?_)
        constructor
        · intro hh; linear_combination hh
        · intro hh; linear_combination hh
      · change e (t x) = e y
        rw [ht]; ring
    have hmem : ∀ x z, z ∈ F A {x} ↔ e z ∈ (Ico 0 (0 + (k + 1))).image
        (fun j : ℕ => e x + (j : ZMod n)) := by
      intro x z
      rw [F_singleton, mem_insert, mem_out, mem_image, h]
      constructor
      · rintro (rfl | ⟨j, h1, h2, h3⟩)
        · exact ⟨0, mem_Ico.2 (by omega), by simp⟩
        · exact ⟨j, mem_Ico.2 (by omega), h3.symm⟩
      · rintro ⟨j, hj, hz⟩
        rw [mem_Ico] at hj
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · exact .inl (e.injective (by simpa using hz.symm))
        · exact .inr ⟨j, hj0, by omega, hz.symm⟩
    have hcard : ∀ (X : Finset V) (a b : ℕ) (x : V), a + b ≤ n → (∀ z, z ∈ X ↔
        e z ∈ (Ico a (a + b)).image (fun j : ℕ => e x + (j : ZMod n))) → X.card = b := by
      intro X a b x hab hX
      rw [← card_cycle_interval (e x) hab]
      refine card_equiv e fun z => hX z
    have hdeg : ∀ x, (out A x).card = k := by
      intro x
      refine hcard _ 1 k x (by omega) fun z => ?_
      rw [mem_out, mem_image, h]
      constructor
      · rintro ⟨j, h1, h2, h3⟩
        exact ⟨j, mem_Ico.2 (by omega), h3.symm⟩
      · rintro ⟨j, hj, hz⟩
        rw [mem_Ico] at hj
        exact ⟨j, hj.1, by omega, hz.symm⟩
    refine ⟨hor, hvt, k, hdeg, fun x => ?_⟩
    refine hcard _ 0 (2 * k + 1) x (by omega) fun z => ?_
    rw [mem_F, mem_image]
    constructor
    · rintro (hz | ⟨y, hy, hyz⟩)
      · obtain ⟨j, hj, hz'⟩ := mem_image.1 ((hmem x z).1 hz)
        rw [mem_Ico] at hj
        exact ⟨j, mem_Ico.2 (by omega), hz'⟩
      · obtain ⟨j, hj, hy'⟩ := mem_image.1 ((hmem x y).1 hy)
        rw [mem_Ico] at hj
        obtain ⟨i, hi1, hi2, hi⟩ := (h _ _).1 hyz
        refine ⟨j + i, mem_Ico.2 (by omega), ?_⟩
        rw [hi, ← hy']; push_cast; ring
    · rintro ⟨j, hj, hz⟩
      rw [mem_Ico] at hj
      by_cases hjk : j ≤ k
      · exact .inl ((hmem x z).2 (mem_image.2 ⟨j, mem_Ico.2 (by omega), hz⟩))
      · refine .inr ⟨e.symm (e x + (k : ZMod n)), (hmem _ _).2 (mem_image.2
          ⟨k, mem_Ico.2 (by omega), by simp⟩), (h _ _).2 ⟨j - k, by omega, by omega, ?_⟩⟩
        rw [e.apply_symm_apply, ← hz, add_assoc, ← Nat.cast_add]
        congr 3; omega
  | @tournament V _ A hT =>
    intro _
    obtain ⟨hor, hvt, htot, d, hd⟩ := hT
    have hdeg : ∀ x, (out A x).card = d := fun x => by
      rw [← (hd x).1, ← Set.ncard_coe_finset]; congr 1; ext; simp
    refine ⟨hor, hvt, d, hdeg, fun x => ?_⟩
    have hin : (out (flip A) x).card = d := (degree_eq hvt x x).2.trans (hdeg x)
    have hcardV : Fintype.card V ≤ 2 * d + 1 := by
      have : (univ : Finset V) ⊆ insert x (out A x ∪ out (flip A) x) := by
        intro y _
        rw [mem_insert, mem_union, mem_out, mem_out]
        by_cases hxy : y = x
        · exact .inl hxy
        · exact .inr (htot x y (Ne.symm hxy))
      have h1 := (card_le_card this).trans (card_insert_le _ _)
      have h2 := card_union_le (out A x) (out (flip A) x)
      rw [card_univ] at h1
      have h3 := hdeg x
      omega
    exact le_antisymm ((card_le_univ _).trans hcardV) (two_ball_bound hor hvt hdeg x)
  | @lex V α β A Q H hQ hH e h ihQ ihH =>
    intro _
    rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
    · exact ⟨fun x => (hV.false x).elim, fun x => (hV.false x).elim, 0,
        fun x => (hV.false x).elim, fun x => (hV.false x).elim⟩
    have : Finite (α × β) := Finite.of_equiv V e
    have : Nonempty α := ⟨(e v).1⟩
    have : Nonempty β := ⟨(e v).2⟩
    have : Finite α := Finite.prod_left β
    have : Finite β := Finite.prod_right α
    have : Fintype α := Fintype.ofFinite α
    have : Fintype β := Fintype.ofFinite β
    obtain ⟨hQo, hQv, dQ, hQd, hQt⟩ := ihQ
    obtain ⟨hHo, hHv, dH, hHd, hHt⟩ := ihH
    have hor : IsOrientation A := by
      intro x y hxy hyx
      rw [h] at hxy hyx
      rcases hxy with h1 | ⟨h1, h2⟩ <;> rcases hyx with h3 | ⟨h3, h4⟩
      · exact hQo _ _ h1 h3
      · rw [h3] at h1; exact hQo.irrefl _ h1
      · rw [h1] at h3; exact hQo.irrefl _ h3
      · exact hHo _ _ h2 h4
    have hvt : IsVertexTransitive A := by
      intro x y
      obtain ⟨eQ, heQ⟩ := hQv (e x).1 (e y).1
      obtain ⟨eH, heH⟩ := hHv (e x).2 (e y).2
      let t : V ≃ V := e.trans ((eQ.toEquiv.prodCongr eH.toEquiv).trans e.symm)
      have ht : ∀ z, e (t z) = (eQ (e z).1, eH (e z).2) := fun z => by
        change e (e.symm _) = _
        rw [e.apply_symm_apply]; rfl
      refine ⟨⟨t, fun {a b} => ?_⟩, e.injective ?_⟩
      · rw [h, h, ht, ht]
        simp only [lexProd, eQ.map_rel_iff, eH.map_rel_iff, eQ.injective.eq_iff]
      · change e (t x) = e y
        rw [ht, heQ, heH]
    have hdeg : ∀ x, (out A x).card = dH + dQ * Fintype.card β := by
      intro x
      have h1 : (out A x).card = (({(e x).1} : Finset α) ×ˢ out H (e x).2 ∪
          out Q (e x).1 ×ˢ (univ : Finset β)).card := by
        refine card_equiv e fun z => ?_
        rw [mem_out, h, mem_union, mem_product, mem_product, mem_singleton, mem_out, mem_out]
        simp only [lexProd, mem_univ, and_true, eq_comm, or_comm]
      rw [h1, card_union_of_disjoint, card_product, card_product, card_singleton, one_mul,
        hHd, hQd, card_univ]
      refine disjoint_left.2 fun p hp hp' => ?_
      rw [mem_product, mem_singleton] at hp
      rw [mem_product, mem_out, hp.1] at hp'
      exact hQo.irrefl _ hp'.1
    refine ⟨hor, hvt, _, hdeg, fun x => le_antisymm ?_ (two_ball_bound hor hvt hdeg x)⟩
    set a := (e x).1 with ha
    set b := (e x).2 with hb
    set QB := F Q (F Q {a}) with hQB
    have haQB : a ∈ QB := subset_F _ (subset_F _ (mem_singleton_self _))
    set T : Finset (α × β) := ({a} : Finset α) ×ˢ F H (F H {b}) ∪
      QB.erase a ×ˢ (univ : Finset β) with hT
    have hstep : ∀ y z, A y z → Q (e y).1 (e z).1 ∨ ((e y).1 = (e z).1 ∧ H (e y).2 (e z).2) :=
      fun y z hyz => (h y z).1 hyz
    have hone : ∀ y, y ∈ F A {x} → (e y = (a, b)) ∨ Q a (e y).1 ∨
        ((e y).1 = a ∧ H b (e y).2) := by
      intro y hy
      rw [F_singleton, mem_insert, mem_out] at hy
      rcases hy with rfl | hy
      · exact .inl rfl
      rcases hstep _ _ hy with h1 | ⟨h1, h2⟩
      · exact .inr (.inl h1)
      · exact .inr (.inr ⟨h1.symm, h2⟩)
    have hQ1 : ∀ c, Q a c → c ∈ F Q {a} := fun c hc => by
      rw [F_singleton]; exact mem_insert_of_mem (mem_out.2 hc)
    have hH1 : ∀ c, H b c → c ∈ F H {b} := fun c hc => by
      rw [F_singleton]; exact mem_insert_of_mem (mem_out.2 hc)
    have hsub : ∀ z ∈ F A (F A {x}), e z ∈ T := by
      intro z hz
      have key : ((e z).1 = a ∧ (e z).2 ∈ F H (F H {b})) ∨
          ((e z).1 ≠ a ∧ (e z).1 ∈ QB) := by
        have far : ∀ c, c ∈ QB → Q a c ∨ (∃ m, Q a m ∧ Q m c) → (e z).1 = c →
            ((e z).1 = a ∧ (e z).2 ∈ F H (F H {b})) ∨ ((e z).1 ≠ a ∧ (e z).1 ∈ QB) := by
          intro c hcB hc hzc
          refine .inr ⟨fun hza => ?_, hzc ▸ hcB⟩
          rw [hzc] at hza
          rcases hc with hc | ⟨m, h1, h2⟩
          · rw [hza] at hc; exact hQo.irrefl _ hc
          · rw [hza] at h2; exact hQo _ _ h1 h2
        have direct : Q a (e z).1 → ((e z).1 = a ∧ (e z).2 ∈ F H (F H {b})) ∨
            ((e z).1 ≠ a ∧ (e z).1 ∈ QB) := fun hc =>
          far _ (subset_F _ (hQ1 _ hc)) (.inl hc) rfl
        rcases mem_F.1 hz with hz | ⟨y, hy, hyz⟩
        · rcases hone z hz with h1 | h1 | ⟨h1, h2⟩
          · rw [h1]
            exact .inl ⟨rfl, subset_F _ (subset_F _ (mem_singleton_self _))⟩
          · exact direct h1
          · exact .inl ⟨h1, subset_F _ (hH1 _ h2)⟩
        · rcases hstep y z hyz with h1 | ⟨h1, h2⟩
          · rcases hone y hy with h3 | h3 | ⟨h3, h4⟩
            · rw [h3] at h1; exact direct h1
            · exact far _ (mem_F.2 (.inr ⟨_, hQ1 _ h3, h1⟩)) (.inr ⟨_, h3, h1⟩) rfl
            · rw [h3] at h1; exact direct h1
          · rcases hone y hy with h3 | h3 | ⟨h3, h4⟩
            · rw [h3] at h1 h2
              exact .inl ⟨h1.symm, subset_F _ (hH1 _ h2)⟩
            · rw [h1] at h3; exact direct h3
            · exact .inl ⟨h1 ▸ h3, mem_F.2 (.inr ⟨_, hH1 _ h4, h2⟩)⟩
      rw [hT, mem_union, mem_product, mem_product, mem_singleton, mem_erase]
      rcases key with k | k
      · exact .inl k
      · exact .inr ⟨k, mem_univ _⟩
    have h1 : (F A (F A {x})).card ≤ T.card :=
      card_le_card_of_injOn e hsub e.injective.injOn
    have h2 := (h1.trans (card_union_le _ _))
    rw [card_product, card_product, card_singleton, one_mul, card_erase_of_mem haQB,
      hHt, hQt, card_univ] at h2
    refine h2.trans (le_of_eq ?_)
    rw [show 2 * dQ + 1 - 1 = 2 * dQ by omega]
    ring

/-- Every iterated product is a vertex-transitive orientation in which both spheres have
the same size at every vertex. -/
theorem secondSphere_eq_of_iterated {V : Type u} [Fintype V] {A : V → V → Prop}
    (h : IsIterated A) : IsOrientation A ∧ IsVertexTransitive A ∧
      ∀ x, (secondSphere A x).card = (out A x).card := by
  obtain ⟨h1, h2, d, h3, h4⟩ := good_of_iterated h
  refine ⟨h1, h2, fun x => ?_⟩
  have h5 := card_secondSphere h1 x
  rw [h4 x, h3] at h5
  rw [h3]; omega

/-- **Classification.** A finite digraph is a vertex-transitive Seymour orientation exactly
when it is an iterated lexicographic product of edgeless graphs, powers of directed cycles
and vertex-transitive regular tournaments. -/
theorem classification {V : Type u} [Fintype V] (A : V → V → Prop) :
    (IsOrientation A ∧ IsVertexTransitive A ∧
      ∀ x, (secondSphere A x).card ≤ (out A x).card) ↔ IsIterated A := by
  refine ⟨fun h => iterated_of_seymour h.1 h.2.1 h.2.2, fun h => ?_⟩
  obtain ⟨h1, h2, h3⟩ := secondSphere_eq_of_iterated h
  exact ⟨h1, h2, fun x => (h3 x).le⟩

/-! ## Cayley orientations -/

/-- The Cayley digraph of a group with connection set `S`. -/
def cayley {G : Type*} [Group G] (S : Set G) : G → G → Prop := fun x y => x⁻¹ * y ∈ S

lemma cayley_transitive {G : Type*} [Group G] (S : Set G) : IsVertexTransitive (cayley S) := by
  intro x y
  refine ⟨⟨Equiv.mulLeft (y * x⁻¹), fun {a b} => ?_⟩, by simp⟩
  simp only [cayley, Equiv.coe_mulLeft]
  rw [show (y * x⁻¹ * a)⁻¹ * (y * x⁻¹ * b) = a⁻¹ * b by group]

/-- Conjecture 7.3 of Guo, Kang and Zwaneveld: Seymour Cayley orientations are iterated
products. -/
theorem cayley_classification {G : Type u} [Group G] [Fintype G] (S : Set G)
    (hS : ∀ s ∈ S, s⁻¹ ∉ S)
    (hsey : ∀ x, (secondSphere (cayley S) x).card ≤ (out (cayley S) x).card) :
    IsIterated (cayley S) := by
  refine iterated_of_seymour (fun x y hxy hyx => hS _ hxy ?_) (cayley_transitive S) hsey
  simpa [cayley, mul_inv_rev] using hyx

/-! ## Equality in the directed girth bound -/

/-- There is a directed walk of length `m` from `x` to `y`. -/
def Walk (A : V → V → Prop) : ℕ → V → V → Prop
  | 0, x, y => x = y
  | m + 1, x, y => ∃ z, Walk A m x z ∧ A z y

/-- The closed ball of radius `j` about `x`. -/
def ball (A : V → V → Prop) (x : V) : ℕ → Finset V
  | 0 => {x}
  | j + 1 => F A (ball A x j)

lemma exists_walk_of_mem_ball {x y : V} {j : ℕ} (h : y ∈ ball A x j) :
    ∃ m ≤ j, Walk A m x y := by
  induction j generalizing y with
  | zero => exact ⟨0, le_rfl, (mem_singleton.1 h).symm⟩
  | succ j ih =>
    rcases mem_F.1 h with h | ⟨z, hz, hzy⟩
    · obtain ⟨m, hm, hw⟩ := ih h
      exact ⟨m, hm.trans (Nat.le_succ _), hw⟩
    · obtain ⟨m, hm, hw⟩ := ih hz
      exact ⟨m + 1, Nat.succ_le_succ hm, z, hw, hzy⟩

lemma self_mem_ball (x : V) (j : ℕ) : x ∈ ball A x j := by
  induction j with
  | zero => exact mem_singleton_self _
  | succ j ih => exact subset_F _ ih

/-- Every isomorphism of `A` with a lexicographic product has a factor with exactly one
vertex. -/
def IsPrime (A : V → V → Prop) : Prop :=
  ∀ (α β : Type u) (Q : α → α → Prop) (H : β → β → Prop) (e : V ≃ α × β),
    (∀ x y, A x y ↔ lexProd Q H (e x) (e y)) → Nat.card α = 1 ∨ Nat.card β = 1

/-- A prime iterated product is one of the three basic graphs. -/
lemma prime_iterated {V : Type u} {A : V → V → Prop} (h : IsIterated A) :
    ∀ [Fintype V] [Nonempty V], IsPrime A → (∀ x y, ¬ A x y) ∨
      (∃ n k : ℕ, 1 ≤ k ∧ 2 * k < n ∧ ∃ e : V ≃ ZMod n,
        ∀ x y, A x y ↔ cyclePower n k (e x) (e y)) ∨ IsRegularTournament A := by
  induction h with
  | edgeless h => intro _ _ _; exact .inl h
  | cycle n k hk hn e h => intro _ _ _; exact .inr (.inl ⟨n, k, hk, hn, e, h⟩)
  | tournament h => intro _ _ _; exact .inr (.inr h)
  | @lex V α β A Q H hQ hH e h ihQ ihH =>
    intro _ _ hp
    obtain ⟨v⟩ := ‹Nonempty V›
    have : Finite (α × β) := Finite.of_equiv V e
    have : Nonempty α := ⟨(e v).1⟩
    have : Nonempty β := ⟨(e v).2⟩
    have : Finite α := Finite.prod_left β
    have : Finite β := Finite.prod_right α
    have : Fintype α := Fintype.ofFinite α
    have : Fintype β := Fintype.ofFinite β
    have reduce : ∀ (W : Type u) (R : W → W → Prop) (f : V ≃ W),
        (∀ x y, A x y ↔ R (f x) (f y)) →
        (∀ [Fintype W] [Nonempty W], IsPrime R → (∀ x y, ¬ R x y) ∨
          (∃ n k : ℕ, 1 ≤ k ∧ 2 * k < n ∧ ∃ g : W ≃ ZMod n,
            ∀ x y, R x y ↔ cyclePower n k (g x) (g y)) ∨ IsRegularTournament R) →
        (∀ x y, ¬ A x y) ∨ (∃ n k : ℕ, 1 ≤ k ∧ 2 * k < n ∧ ∃ g : V ≃ ZMod n,
          ∀ x y, A x y ↔ cyclePower n k (g x) (g y)) ∨ IsRegularTournament A := by
      intro W R f hf ih
      have : Fintype W := Fintype.ofEquiv V f
      have : Nonempty W := ⟨f v⟩
      have hR : IsPrime R := by
        intro γ δ Q' H' g hg
        exact hp γ δ Q' H' (f.trans g) fun x y => (hf x y).trans (hg _ _)
      rcases ih hR with h1 | ⟨n, k, hk, hn, g, hg⟩ | h1
      · exact .inl fun x y hxy => h1 _ _ ((hf x y).1 hxy)
      · exact .inr (.inl ⟨n, k, hk, hn, f.trans g, fun x y => (hf x y).trans (hg _ _)⟩)
      · obtain ⟨ho, hv', ht, d, hd⟩ := h1
        refine .inr (.inr ⟨fun x y hxy hyx => ho _ _ ((hf x y).1 hxy) ((hf y x).1 hyx),
          fun x y => ?_, fun x y hxy => ?_, d, fun x => ?_⟩)
        · obtain ⟨g, hg⟩ := hv' (f x) (f y)
          have hf' : ∀ a b : W, A (f.symm a) (f.symm b) ↔ R a b := fun a b => by
            rw [hf, f.apply_symm_apply, f.apply_symm_apply]
          refine ⟨⟨f.trans (g.toEquiv.trans f.symm), fun {a b} => ?_⟩, ?_⟩
          · change A (f.symm (g (f a))) (f.symm (g (f b))) ↔ A a b
            rw [hf', g.map_rel_iff, ← hf]
          · change f.symm (g (f x)) = y
            rw [hg, f.symm_apply_apply]
        · rcases ht (f x) (f y) (f.injective.ne hxy) with h2 | h2
          · exact .inl ((hf _ _).2 h2)
          · exact .inr ((hf _ _).2 h2)
        · have h1 : f '' {y | A x y} = {y | R (f x) y} := by
            ext z
            obtain ⟨w, rfl⟩ := f.surjective z
            rw [f.injective.mem_set_image]
            exact hf _ _
          have h2 : f '' {y | A y x} = {y | R y (f x)} := by
            ext z
            obtain ⟨w, rfl⟩ := f.surjective z
            rw [f.injective.mem_set_image]
            exact hf _ _
          rw [← Set.ncard_image_of_injective _ f.injective, h1,
            ← Set.ncard_image_of_injective {y | A y x} f.injective, h2]
          exact hd (f x)
    rcases hp α β Q H e h with h1 | h1
    · obtain ⟨_, ⟨a⟩⟩ := Nat.card_eq_one_iff_unique.1 h1
      have : Unique α := uniqueOfSubsingleton a
      have hQirr : ∀ x y, ¬ Q x y := fun x y hxy => by
        have := (good_of_iterated hQ).1
        rw [Subsingleton.elim y x] at hxy
        exact this.irrefl _ hxy
      refine reduce β H (e.trans (Equiv.uniqueProd β α)) (fun x y => ?_) ihH
      rw [h]
      change Q _ _ ∨ (_ ∧ H (e x).2 (e y).2) ↔ H (e x).2 (e y).2
      simp only [hQirr, false_or, Subsingleton.elim (e x).1 (e y).1, true_and]
    · obtain ⟨_, ⟨b⟩⟩ := Nat.card_eq_one_iff_unique.1 h1
      have : Unique β := uniqueOfSubsingleton b
      have hHirr : ∀ x y, ¬ H x y := fun x y hxy => by
        have := (good_of_iterated hH).1
        rw [Subsingleton.elim y x] at hxy
        exact this.irrefl _ hxy
      refine reduce α Q (e.trans (Equiv.prodUnique α β)) (fun x y => ?_) ihQ
      rw [h]
      change Q (e x).1 (e y).1 ∨ (_ ∧ H (e x).2 (e y).2) ↔ Q (e x).1 (e y).1
      simp only [hHirr, and_false, or_false]

/-- **Equality in the directed girth bound.** A vertex-transitive orientation of degree `d`
with no closed directed walk of positive length below `g ≥ 4` and with `(g - 1) * d + 1`
vertices has balls of size `j * d + 1` for all `j ≤ g - 2`, is Seymour-tight and hence an
iterated product; if it is prime and `0 < d` it is a power of a directed cycle. -/
theorem girth_equality {V : Type u} [Fintype V] {A : V → V → Prop} (hA : IsOrientation A)
    (hv : IsVertexTransitive A) {d g : ℕ} (hd : ∀ x, (out A x).card = d) (hg : 4 ≤ g)
    (hgirth : ∀ m x, 0 < m → m < g → ¬ Walk A m x x)
    (hcard : Fintype.card V = (g - 1) * d + 1) :
    (∀ x, ∀ j ≤ g - 2, (ball A x j).card = j * d + 1) ∧
      (∀ x, (secondSphere A x).card = (out A x).card) ∧ IsIterated A ∧
      (0 < d → IsPrime A → ∃ n k : ℕ, 1 ≤ k ∧ 2 * k < n ∧ ∃ e : V ≃ ZMod n,
        ∀ x y, A x y ↔ cyclePower n k (e x) (e y)) := by
  have hball : ∀ x, ∀ j ≤ g - 2, (ball A x j).card = j * d + 1 := by
    intro x
    have step : ∀ j, j + 2 ≤ g → (ball A x j).card + d ≤ (ball A x (j + 1)).card := by
      intro j hj
      have h1 := moser_bound hA hv hd (B := ball A x j) (self_mem_ball x j) (fun b hb hbx => by
        obtain ⟨m, hm, hw⟩ := exists_walk_of_mem_ball hb
        exact hgirth (m + 1) x (by omega) (by omega) ⟨b, hw, hbx⟩)
      change _ ≤ (F A (ball A x j)).card
      rw [card_F]
      omega
    have low : ∀ i j, i + j ≤ g - 2 →
        (ball A x i).card + j * d ≤ (ball A x (i + j)).card := by
      intro i j
      induction j with
      | zero => simp
      | succ j ih =>
        intro h
        have h1 := ih (by omega)
        have h2 := step (i + j) (by omega)
        rw [add_mul, one_mul, ← add_assoc i]
        omega
    have top : (ball A x (g - 2)).card ≤ (g - 2) * d + 1 := by
      have hdis : Disjoint (ball A x (g - 2)) (out (flip A) x) := by
        refine disjoint_left.2 fun z hz hz' => ?_
        obtain ⟨m, hm, hw⟩ := exists_walk_of_mem_ball hz
        exact hgirth (m + 1) x (by omega) (by omega) ⟨z, hw, (mem_out (A := flip A)).1 hz'⟩
      have h1 := card_le_univ (ball A x (g - 2) ∪ out (flip A) x)
      have h2 : (out (flip A) x).card = d := (degree_eq hv x x).2.trans (hd x)
      rw [card_union_of_disjoint hdis, h2, hcard,
        show g - 1 = (g - 2) + 1 by omega, add_mul, one_mul] at h1
      omega
    intro j hj
    have h1 := low 0 j (by omega)
    have h2 := low j (g - 2 - j) (by omega)
    rw [zero_add] at h1
    rw [show j + (g - 2 - j) = g - 2 by omega] at h2
    have h3 : (ball A x 0).card = 1 := card_singleton _
    have h4 : j * d + (g - 2 - j) * d = (g - 2) * d := by
      rw [← add_mul]; congr 1; omega
    omega
  have htight : ∀ x, (secondSphere A x).card = (out A x).card := by
    intro x
    have h1 := hball x 2 (by omega)
    change (F A (F A {x})).card = 2 * d + 1 at h1
    have h2 := card_secondSphere hA x
    rw [h1, hd] at h2
    rw [hd]; omega
  have hit : IsIterated A := iterated_of_seymour hA hv fun x => (htight x).le
  refine ⟨hball, htight, hit, fun hd0 hp => ?_⟩
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨x⟩ := this
  have : Nonempty V := ⟨x⟩
  obtain ⟨y, hy⟩ := card_pos.1 ((hd x).symm ▸ hd0)
  rcases prime_iterated hit hp with h | h | h
  · exact absurd (mem_out.1 hy) (h x y)
  · exact h
  · exfalso
    obtain ⟨-, -, htot, -⟩ := h
    have h1 : (univ : Finset V) ⊆ insert x (out A x ∪ out (flip A) x) := by
      intro z _
      rw [mem_insert, mem_union, mem_out, mem_out]
      by_cases hxz : z = x
      · exact .inl hxz
      · exact .inr (htot x z (Ne.symm hxz))
    have h2 := (card_le_card h1).trans (card_insert_le _ _)
    have h3 := card_union_le (out A x) (out (flip A) x)
    have h4 : (out (flip A) x).card = d := (degree_eq hv x x).2.trans (hd x)
    have h5 := hd x
    have h6 : 3 * d ≤ (g - 1) * d := Nat.mul_le_mul_right d (by omega)
    rw [card_univ, hcard] at h2
    omega

/-! ## The example: a directed triangle at every vertex of a directed five-cycle -/

theorem example_five_three (x : ZMod 5 × ZMod 3) :
    (out (lexProd (cyclePower 5 1) (cyclePower 3 1)) x).card = 4 ∧
      (secondSphere (lexProd (cyclePower 5 1) (cyclePower 3 1)) x).card = 4 := by
  have hdeg : ∀ x : ZMod 5 × ZMod 3,
      (out (lexProd (cyclePower 5 1) (cyclePower 3 1)) x).card = 4 := by
    intro x
    have key : ∀ (n : ℕ) (a b : ZMod n), cyclePower n 1 a b ↔ b = a + 1 := by
      intro n a b
      constructor
      · rintro ⟨j, h1, h2, h3⟩
        rw [h3, show j = 1 by omega, Nat.cast_one]
      · exact fun h => ⟨1, le_rfl, le_rfl, by rw [h, Nat.cast_one]⟩
    have : out (lexProd (cyclePower 5 1) (cyclePower 3 1)) x =
        ({x.1 + 1} : Finset (ZMod 5)) ×ˢ (univ : Finset (ZMod 3)) ∪ {(x.1, x.2 + 1)} := by
      ext y
      simp only [mem_out, lexProd, key, mem_union, mem_product, mem_singleton, mem_univ,
        and_true, Prod.ext_iff, eq_comm (a := x.1)]
    rw [this, card_union_of_disjoint, card_product, card_singleton, card_singleton, card_univ,
      ZMod.card]
    refine disjoint_singleton_right.2 fun h => ?_
    rw [mem_product, mem_singleton] at h
    have h10 : (1 : ZMod 5) ≠ 0 := by decide
    exact h10 (left_eq_add.1 h.1)
  have hit : IsIterated (lexProd (cyclePower 5 1) (cyclePower 3 1)) :=
    .lex (.cycle 5 1 le_rfl (by omega) (Equiv.refl _) fun _ _ => Iff.rfl)
      (.cycle 3 1 le_rfl (by omega) (Equiv.refl _) fun _ _ => Iff.rfl) (Equiv.refl _)
      fun _ _ => Iff.rfl
  exact ⟨hdeg x, ((secondSphere_eq_of_iterated hit).2.2 x).trans (hdeg x)⟩


/-! ### Reviewer additions -/

omit [Fintype V] in
lemma blocks_decomp {r : Setoid V} (hv : IsVertexTransitive A) (hr : Inv A r)
    {Q : Quotient r → Quotient r → Prop}
    (hQ : ∀ x y, Q (Quotient.mk r x) (Quotient.mk r y) ↔ ¬ r x y ∧ A x y)
    (v : V) : ∃ e : V ≃ Quotient r × {z // r v z},
      ∀ x y, A x y ↔ lexProd Q (sub A r v) (e x) (e y) := by
  have key : ∀ q : Quotient r, ∃ e : A ≃r A, Quotient.mk r (e v) = q := by
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
      obtain ⟨e, he⟩ := hv v x
      exact ⟨e, by rw [he]⟩
  choose E hE using key
  have hrel : ∀ x, r (E (Quotient.mk r x) v) x := fun x => Quotient.exact (hE _)
  have hmem : ∀ x, r v ((E (Quotient.mk r x)).symm x) := by
    intro x
    have := (hr (E (Quotient.mk r x)) v ((E (Quotient.mk r x)).symm x))
    rw [RelIso.apply_symm_apply] at this
    exact this.1 (hrel x)
  have hfwd : ∀ (q : Quotient r) (z : {z // r v z}), Quotient.mk r (E q z.1) = q := by
    intro q z
    exact (Quotient.sound (r.symm' ((hr (E q) v z.1).2 z.2))).trans (hE q)
  let φ : V ≃ Quotient r × {z // r v z} :=
    { toFun := fun x => (Quotient.mk r x, ⟨(E (Quotient.mk r x)).symm x, hmem x⟩)
      invFun := fun p => E p.1 p.2.1
      left_inv := fun x => RelIso.apply_symm_apply _ _
      right_inv := fun p => by
        refine Prod.ext (hfwd p.1 p.2) (Subtype.ext ?_)
        change (E (Quotient.mk r (E p.1 p.2.1))).symm (E p.1 p.2.1) = p.2.1
        rw [hfwd, RelIso.symm_apply_apply] }
  refine ⟨φ, fun x y => ?_⟩
  change A x y ↔ Q (Quotient.mk r x) (Quotient.mk r y) ∨ (Quotient.mk r x = Quotient.mk r y ∧
    A ((E (Quotient.mk r x)).symm x) ((E (Quotient.mk r y)).symm y))
  rw [hQ]
  by_cases h : r x y
  · have e : Quotient.mk r x = Quotient.mk r y := Quotient.sound h
    rw [← e]
    simp only [h, not_true, false_and, true_and, false_or]
    exact (RelIso.map_rel_iff (E (Quotient.mk r x)).symm).symm
  · have e : Quotient.mk r x ≠ Quotient.mk r y := fun e => h (Quotient.exact e)
    simp [h, e]

theorem product_decomp (hA : IsOrientation A) (hv : IsVertexTransitive A) (hs : Strong A)
    {d k : ℕ} (hd : ∀ x, (out A x).card = d) (ht : Tight (flip A) d) (hm : MinB A k)
    {r : Setoid V} (hr : Inv A r) {h : ℕ} (hc : ∀ x, (cls r x).card = h) (h1h : 1 < h)
    (htwo : ∃ x y, ¬ r x y)
    (hcom : ∀ x x' y, r x x' → ¬ r x y → A x y → A x' y)
    (hbd : ∀ x, bd A (cls r x) = k) (x0 : V) :
    ∃ Q : Quotient r → Quotient r → Prop,
      IsOrientation Q ∧ IsVertexTransitive Q ∧
      (∀ x, (secondSphere Q x).card = (out Q x).card) ∧
      IsOrientation (sub A r x0) ∧ IsVertexTransitive (sub A r x0) ∧
      (∀ x, (secondSphere (sub A r x0) x).card = (out (sub A r x0) x).card) ∧
      ∃ e : V ≃ Quotient r × {z // r x0 z},
        ∀ x y, A x y ↔ lexProd Q (sub A r x0) (e x) (e y) := by
  let _ : DecidableEq (Quotient r) := fun a b => Classical.propDecidable (a = b)
  have ih : Smaller.{u} (Fintype.card V) := fun W _ B _ h1 h2 h3 => iterated_of_seymour h1 h2 h3
  obtain ⟨y0, y1, hy01⟩ := htwo
  obtain ⟨x1, h01⟩ : ∃ x1, ¬ r x0 x1 := by
    by_cases h0 : r x0 y0
    · exact ⟨y1, fun h1 => hy01 (r.trans' (r.symm' h0) h1)⟩
    · exact ⟨y0, h0⟩
  obtain ⟨b, hb, hb', -⟩ := sub_degree hA hv hr x0
  have hout : ∀ x, out A x \ cls r x = F A (cls r x) \ cls r x := by
    intro x
    ext z
    simp only [mem_sdiff, mem_out, mem_F]
    constructor
    · exact fun h => ⟨.inr ⟨x, self_mem_cls r x, h.1⟩, h.2⟩
    · rintro ⟨h | ⟨w, hw, hwz⟩, h2⟩
      · exact absurd h h2
      refine ⟨hcom w x z (r.symm' (mem_cls.1 hw)) (fun h => h2 ?_) hwz, h2⟩
      exact mem_cls.2 (r.trans' (mem_cls.1 hw) h)
  have hdk : d = b + k := by
    have h1 := card_sdiff_add_card_inter (out A x0) (cls r x0)
    rw [hout, hd, hb] at h1
    have h2 : (F A (cls r x0) \ cls r x0).card = k := hbd x0
    omega
  -- the quotient
  let Q : Quotient r → Quotient r → Prop := fun a c =>
    a ≠ c ∧ ∃ x y, Quotient.mk r x = a ∧ Quotient.mk r y = c ∧ A x y
  have hQ : ∀ x y, Q (Quotient.mk r x) (Quotient.mk r y) ↔ ¬ r x y ∧ ∃ y', r y y' ∧ A x y' := by
    intro x y
    constructor
    · rintro ⟨hne, x', y', hx, hy, ha⟩
      have hxx : r x' x := Quotient.exact hx
      have hyy : r y' y := Quotient.exact hy
      have hn : ¬ r x y := fun h => hne (Quotient.sound h)
      refine ⟨hn, y', r.symm' hyy, hcom x' x y' hxx (fun h => hn ?_) ha⟩
      exact r.trans' (r.trans' (r.symm' hxx) h) hyy
    · rintro ⟨hn, y', hy, ha⟩
      exact ⟨fun h => hn (Quotient.exact h), x, y', rfl, Quotient.sound (r.symm' hy), ha⟩
  have hQo : IsOrientation Q := by
    rintro a c ⟨hne, x, y, rfl, rfl, hxy⟩ ⟨-, y2, x2, hy2, hx2, hyx⟩
    have hyy : r y2 y := Quotient.exact hy2
    have hxx : r x2 x := Quotient.exact hx2
    have hn : ¬ r x y := fun h => hne (Quotient.sound h)
    have h1 : A x2 y := hcom x x2 y (r.symm' hxx) hn hxy
    have h2 : A y x2 := hcom y2 y x2 hyy
      (fun h => hn (r.trans' (r.symm' hxx) (r.trans' (r.symm' h) hyy))) hyx
    exact hA _ _ h1 h2
  have hQv : IsVertexTransitive Q := by
    intro a c
    induction a, c using Quotient.inductionOn₂ with
    | h x y =>
      obtain ⟨e, he⟩ := hv x y
      let ε : Quotient r ≃ Quotient r := Quotient.congr e.toEquiv fun a b => (hr e a b).symm
      have hε : ∀ z, ε (Quotient.mk r z) = Quotient.mk r (e z) := fun z => rfl
      refine ⟨⟨ε, fun {a c} => ?_⟩, by change ε (Quotient.mk r x) = Quotient.mk r y; rw [hε, he]⟩
      constructor
      · rintro ⟨hne, u, w, hu, hw, ha⟩
        refine ⟨fun h => hne (h ▸ rfl), e.symm u, e.symm w, ε.injective ?_, ε.injective ?_,
          e.symm.map_rel_iff.2 ha⟩
        · rw [hε, e.apply_symm_apply, hu]
        · rw [hε, e.apply_symm_apply, hw]
      · rintro ⟨hne, u, w, rfl, rfl, ha⟩
        exact ⟨fun h => hne (ε.injective h), e u, e w, rfl, rfl, e.map_rel_iff.2 ha⟩
  let pre : Finset (Quotient r) → Finset V := fun Z => univ.filter (fun x => Quotient.mk r x ∈ Z)
  have mem_pre : ∀ Z x, x ∈ pre Z ↔ Quotient.mk r x ∈ Z := fun Z x => by simp [pre]
  have card_pre : ∀ Z, (pre Z).card = h * Z.card := by
    intro Z
    rw [card_eq_sum_card_fiberwise (f := Quotient.mk r) (t := Z)
      (fun x hx => (mem_pre Z x).1 hx), mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun a ha => ?_
    induction a using Quotient.inductionOn with
    | h y =>
      rw [← hc y]
      congr 1
      ext x
      simp only [mem_filter, mem_pre, mem_cls]
      constructor
      · exact fun h => r.symm' (Quotient.exact h.2)
      · intro h
        have e : Quotient.mk r x = Quotient.mk r y := Quotient.sound (r.symm' h)
        exact ⟨e ▸ ha, e⟩
  have hk0 : 0 < k := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have hE0 : F A (cls r x0) \ cls r x0 = ∅ := card_eq_zero.1 ((hbd x0).trans h0)
    have hcl : Closed A (cls r x0) := by
      intro a haK c hac
      by_contra hcK
      have : c ∈ F A (cls r x0) \ cls r x0 := mem_sdiff.2 ⟨mem_F.2 (.inr ⟨a, haK, hac⟩), hcK⟩
      simp [hE0] at this
    have hu := hs _ ⟨x0, self_mem_cls r x0⟩ hcl
    exact h01 (mem_cls.1 (hu ▸ mem_univ x1))
  obtain ⟨q, hq⟩ : h ∣ k := (incidence hv hr hc hbd x0).2
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun h => by simp [h] at hq; omega
  have hQm : MinB Q q := by
    have key : ∀ (B : V → V → Prop) (R : Quotient r → Quotient r → Prop),
        (∀ X, Adm B X → k ≤ bd B X) →
        (∀ x y, B x y → r x y ∨ R (Quotient.mk r x) (Quotient.mk r y)) →
        ∀ Z, Adm R Z → q ≤ bd R Z := by
      intro B R hB hBR Z hZ
      have hsub : F B (pre Z) ⊆ pre (F R Z) := by
        intro w hw
        rw [mem_pre, mem_F]
        rcases mem_F.1 hw with hw | ⟨x, hx, hxw⟩
        · exact .inl ((mem_pre _ _).1 hw)
        · rcases hBR x w hxw with h | h
          · exact .inl (Quotient.sound (r.symm' h) ▸ (mem_pre _ _).1 hx)
          · exact .inr ⟨_, (mem_pre _ _).1 hx, h⟩
      have hadm : Adm B (pre Z) := by
        refine ⟨?_, fun hu => hZ.2 (eq_univ_of_forall fun a => ?_)⟩
        · obtain ⟨a, ha⟩ := hZ.1
          induction a using Quotient.inductionOn with
          | h y => exact ⟨y, (mem_pre _ _).2 ha⟩
        · induction a using Quotient.inductionOn with
          | h y => exact (mem_pre _ _).1 (hsub (hu ▸ mem_univ y))
      have h1 := hB _ hadm
      have h2 := card_le_card hsub
      rw [card_F, card_pre, card_pre, card_F, mul_add] at h2
      exact Nat.le_of_mul_le_mul_left (show h * q ≤ h * bd R Z by omega) (by omega)
    refine ⟨key A Q hm.1 fun x y hxy => ?_, key (flip A) (flip Q) hm.2 fun x y hxy => ?_⟩
    · by_cases h : r x y
      · exact .inl h
      · exact .inr ⟨fun e => h (Quotient.exact e), x, y, rfl, rfl, hxy⟩
    · by_cases h : r x y
      · exact .inl h
      · exact .inr ⟨fun e => h (r.symm' (Quotient.exact e)), y, x, rfl, rfl, hxy⟩
  have : Nonempty (Quotient r) := ⟨Quotient.mk r x0⟩
  obtain ⟨p, hp, hp'⟩ := exists_degree hQv
  -- the blocks sending to `y`
  let P : V → Finset (Quotient r) := fun y =>
    univ.filter (fun a => a ≠ Quotient.mk r y ∧ ∃ x, Quotient.mk r x = a ∧ A x y)
  have mem_P : ∀ y a, a ∈ P y ↔ a ≠ Quotient.mk r y ∧ ∃ x, Quotient.mk r x = a ∧ A x y :=
    fun y a => by simp [P]
  have to_y : ∀ y x, Quotient.mk r x ∈ P y → A x y := by
    intro y x hx
    obtain ⟨hne, w, hw, hwy⟩ := (mem_P _ _).1 hx
    have hwx : r w x := Quotient.exact hw
    refine hcom w x y hwx (fun h => hne ?_) hwy
    exact hw ▸ Quotient.sound h
  have hPc : ∀ y, (P y).card = q := by
    intro y
    have h1 := (incidence hv hr hc hbd y).1
    have h2 : univ.filter (fun x => y ∈ F A (cls r x) \ cls r x) = pre (P y) := by
      ext x
      rw [mem_filter, mem_pre]
      simp only [mem_univ, true_and]
      rw [← hout x, mem_sdiff, mem_out, mem_cls]
      constructor
      · exact fun h => (mem_P _ _).2 ⟨fun e => h.2 (Quotient.exact e), x, rfl, h.1⟩
      · exact fun h => ⟨to_y y x h, fun e => ((mem_P _ _).1 h).1 (Quotient.sound e)⟩
    rw [h2, card_pre, hq] at h1
    exact Nat.eq_of_mul_eq_mul_left (by omega) h1
  have hPQ : ∀ y, P y ⊆ out (flip Q) (Quotient.mk r y) := by
    intro y a ha
    obtain ⟨hne, x, hx, hxy⟩ := (mem_P _ _).1 ha
    exact mem_out.2 ⟨hne, x, y, hx, rfl, hxy⟩
  have hqp : q ≤ p := hPc x0 ▸ hp' (Quotient.mk r x0) ▸ card_le_card (hPQ x0)
  have homit : ∀ y, Quotient.mk r y ∉ F (flip Q) (P y) := by
    intro y hy
    rcases mem_F.1 hy with hy | ⟨a, ha, haQ⟩
    · exact ((mem_P _ _).1 hy).1 rfl
    · exact hQo _ _ haQ ((mem_out (A := flip Q)).1 (hPQ y ha))
  have hPfrag : ∀ y, Frag (flip Q) q (P y) ∧ (F (flip Q) (P y)).card = 2 * q ∧
      ∀ I : Finset V, I ⊆ cls r y → I ⊆ F (flip A) (F (flip A) {y}) → I.card ≤ 2 * b + 1 := by
    intro y
    have hadm : Adm (flip Q) (P y) :=
      ⟨card_pos.1 (hPc y ▸ hq0), fun hu => homit y (hu ▸ mem_univ _)⟩
    have hge := hQm.2 _ hadm
    have hreach : pre (F (flip Q) (P y)) ⊆ F (flip A) (F (flip A) {y}) := by
      intro z hz
      rw [mem_pre] at hz
      have h1 : ∀ w, A w y → w ∈ F (flip A) {y} := fun w hw => by
        rw [F_singleton]; exact mem_insert_of_mem (mem_out.2 hw)
      rcases mem_F.1 hz with hz | ⟨a, ha, haQ⟩
      · exact subset_F _ (h1 z (to_y y z hz))
      · obtain ⟨hne, u, w, hu, hw, huw⟩ := haQ
        subst hw
        have huz : r u z := Quotient.exact hu
        have hzw : A z w := hcom u z w huz (fun h => hne (by rw [← hu]; exact
          (Quotient.sound h))) huw
        exact mem_F.2 (.inr ⟨w, h1 w (to_y y w ha), hzw⟩)
    have hI : ∀ I : Finset V, I ⊆ cls r y → I ⊆ F (flip A) (F (flip A) {y}) →
        I.card + h * (F (flip Q) (P y)).card ≤ 2 * d + 1 := by
      intro I hIK hIB
      have hdis : Disjoint I (pre (F (flip Q) (P y))) := by
        refine disjoint_left.2 fun z hz hz' => homit y ?_
        rw [mem_pre] at hz'
        have e : Quotient.mk r y = Quotient.mk r z := Quotient.sound (mem_cls.1 (hIK hz))
        rwa [e]
      have := card_le_card (union_subset hIB hreach)
      rwa [card_union_of_disjoint hdis, card_pre, ht y] at this
    have hinner : ∃ I ⊆ cls r y, I ⊆ F (flip A) (F (flip A) {y}) ∧ 2 * b + 1 ≤ I.card := by
      have : Nonempty {w // r y w} := ⟨⟨y, r.refl' y⟩⟩
      set y' : {w // r y w} := ⟨y, r.refl' y⟩ with hy'
      have hdeg : ∀ w, (out (flip (sub A r y)) w).card = b := fun w =>
        (card_out_sub (A := flip A) r y w).trans (hb' _)
      have h2 := two_ball_bound (sub_orientation hA r y).flip (sub_transitive hv hr y).flip
        hdeg y'
      refine ⟨(F (flip (sub A r y)) (F (flip (sub A r y)) {y'})).map
        (Function.Embedding.subtype _), ?_, ?_, by rw [card_map]; exact h2⟩
      · intro w hw
        obtain ⟨u, -, rfl⟩ := mem_map.1 hw
        exact mem_cls.2 u.2
      · intro w hw
        obtain ⟨u, hu, rfl⟩ := mem_map.1 hw
        have lift : ∀ (Y : Finset {w // r y w}) (Z : Finset V),
            (∀ a ∈ Y, a.1 ∈ Z) → ∀ a ∈ F (flip (sub A r y)) Y, a.1 ∈ F (flip A) Z := by
          intro Y Z hYZ a ha
          rcases mem_F.1 ha with ha | ⟨c, hc', hca⟩
          · exact mem_F.2 (.inl (hYZ a ha))
          · exact mem_F.2 (.inr ⟨c.1, hYZ c hc', hca⟩)
        refine lift _ _ (fun a ha => lift _ _ (fun c hc' => ?_) a ha) u hu
        rw [mem_singleton.1 hc']
        exact mem_singleton_self _
    obtain ⟨I, hIK, hIB, hIc⟩ := hinner
    have htot := hI I hIK hIB
    have hcardF := card_F (A := flip Q) (P y)
    rw [hPc] at hcardF
    have hle : (F (flip Q) (P y)).card ≤ 2 * q := by
      refine Nat.le_of_mul_le_mul_left (c := h) ?_ (by omega)
      have e : h * (2 * q) = 2 * k := by rw [hq]; ring
      omega
    have h2q : (F (flip Q) (P y)).card = 2 * q := by omega
    refine ⟨⟨hadm, by omega⟩, h2q, fun J hJK hJB => ?_⟩
    have hJ := hI J hJK hJB
    have e : h * (2 * q) = 2 * k := by rw [hq]; ring
    rw [h2q] at hJ
    omega
  have hpq : p = q := by
    by_contra hne
    have hlt : q < p := lt_of_le_of_ne hqp (Ne.symm hne)
    obtain ⟨H, hH, hHmin⟩ := exists_min_image
      (univ.filter (fun X => Frag Q q X ∨ Frag (flip Q) q X)) card
      ⟨P x0, mem_filter.2 ⟨mem_univ _, .inr (hPfrag x0).1⟩⟩
    have hmin : ∀ X, Frag Q q X ∨ Frag (flip Q) q X → H.card ≤ X.card :=
      fun X hX => hHmin X (mem_filter.2 ⟨mem_univ _, hX⟩)
    -- a partition of the quotient, and a predecessor of each block inside its part
    have main : ∃ s : Setoid (Quotient r), (∀ a, ∃ c, s a c ∧ Q c a) ∧
        ∀ y c, s (Quotient.mk r y) c → c ∉ P y := by
      have inner : ∀ R : Quotient r → Quotient r → Prop, IsOrientation R → IsVertexTransitive R →
          (∀ a, (out R a).card = p) → MinB R q → Frag R q H →
          (∀ X, Frag R q X ∨ Frag (flip R) q X → H.card ≤ X.card) →
          ∃ s : Setoid (Quotient r),
            (∀ a, (∃ c, s a c ∧ R c a) ∧ (∃ c, s a c ∧ R a c)) ∧
            ∀ X, Frag R q X → Saturated s X := by
        intro R hRo hRv hRd hRm hRH hRmin
        obtain ⟨s, hs1, hs2, hs3, hs4, -⟩ := atom_partition hRo hRv hRd hRm hlt hRH hRmin
        refine ⟨s, fun a => ?_, hs4⟩
        exact internal_arcs hRo hRv hRd hs1 hs3 hlt a
      rcases (mem_filter.1 hH).2 with hHf | hHr
      · obtain ⟨s, hs1, hs2⟩ := inner Q hQo hQv hp hQm hHf hmin
        refine ⟨s, fun a => (hs1 a).1, fun y c hyc hcP => ?_⟩
        have hext := ((hPfrag y).1.exterior hQm.flip).1
        exact (mem_exterior.1 (hs2 _ hext _ (mem_exterior.2 (homit y)) _ hyc))
          (subset_F _ hcP)
      · obtain ⟨s, hs1, hs2⟩ := inner (flip Q) hQo.flip hQv.flip hp' hQm.flip hHr
          (fun X hX => hmin X hX.symm)
        refine ⟨s, fun a => (hs1 a).2, fun y c hyc hcP => ?_⟩
        exact ((mem_P _ _).1 (hs2 _ (hPfrag y).1 _ hcP _ (s.symm' hyc))).1 rfl
    obtain ⟨s, hs1, hs2⟩ := main
    obtain ⟨c, hsc, hcne, u, w, hu, hw, huw⟩ := hs1 (Quotient.mk r x0)
    have h1 : Quotient.mk r w = Quotient.mk r x0 := hw
    exact hs2 w c (h1 ▸ hsc) ((mem_P _ _).2 ⟨h1.symm ▸ hcne, u, hu, huw⟩)
  have hPin : ∀ y, P y = out (flip Q) (Quotient.mk r y) := fun y =>
    eq_of_subset_of_card_le (hPQ y) (by rw [hPc, hp', hpq])
  have huni : ∀ x x' y y', r x x' → r y y' → ¬ r x y → A x y → A x' y' := by
    intro x x' y y' hxx hyy hn ha
    have h1 : Quotient.mk r x ∈ out (flip Q) (Quotient.mk r y') := by
      rw [← (Quotient.sound hyy : Quotient.mk r y = Quotient.mk r y')]
      exact mem_out.2 ⟨fun e => hn (Quotient.exact e), x, y, rfl, rfl, ha⟩
    rw [← hPin] at h1
    have h2 : A x y' := to_y y' x h1
    exact hcom x x' y' hxx (fun h => hn (r.trans' h (r.symm' hyy))) h2
  have hQ' : ∀ x y, Q (Quotient.mk r x) (Quotient.mk r y) ↔ ¬ r x y ∧ A x y := by
    intro x y
    rw [hQ]
    constructor
    · rintro ⟨hn, y', hy, ha⟩
      refine ⟨hn, huni x x y' y (r.refl' x) (r.symm' hy) (fun h => hn ?_) ha⟩
      exact r.trans' h (r.symm' hy)
    · exact fun h => ⟨h.1, y, r.refl' y, h.2⟩
  -- the factors
  have hQt : Tight (flip Q) p := by
    intro a
    induction a using Quotient.inductionOn with
    | h y =>
      have h1 : F (flip Q) {Quotient.mk r y} = insert (Quotient.mk r y) (P y) := by
        rw [F_singleton, hPin]
      have h2 : F (flip Q) (insert (Quotient.mk r y) (P y)) =
          insert (Quotient.mk r y) (F (flip Q) (P y)) := by
        rw [insert_eq, F_union, h1, insert_eq, union_assoc,
          union_eq_right.2 (subset_F (P y))]
        ext; simp
      rw [h1, h2, card_insert_of_notMem (homit y), (hPfrag y).2.1, hpq]
  have hQlt : Fintype.card (Quotient r) < Fintype.card V := by
    have h1 := card_pre univ
    have h2 : pre univ = univ := by ext; simp [pre]
    rw [h2, card_univ, card_univ] at h1
    have h3 : 0 < Fintype.card (Quotient r) := Fintype.card_pos
    rw [h1]
    exact lt_mul_of_one_lt_left h3 h1h
  have hQi : IsIterated Q :=
    ih.apply hQlt hQo hQv hp (tight_flip hQo hQv hp hQt)
  have hsubd : ∀ w, (out (sub A r x0) w).card = b := fun w => (card_out_sub r x0 w).trans (hb _)
  have hsubt : Tight (flip (sub A r x0)) b := by
    intro w
    have : Nonempty {z // r x0 z} := ⟨w⟩
    have hdeg : ∀ w, (out (flip (sub A r x0)) w).card = b := fun w =>
      (card_out_sub (A := flip A) r x0 w).trans (hb' _)
    refine le_antisymm ?_
      (two_ball_bound (sub_orientation hA r x0).flip (sub_transitive hv hr x0).flip hdeg w)
    have lift : ∀ (Y : Finset {z // r x0 z}) (Z : Finset V),
        (∀ a ∈ Y, a.1 ∈ Z) → ∀ a ∈ F (flip (sub A r x0)) Y, a.1 ∈ F (flip A) Z := by
      intro Y Z hYZ a ha
      rcases mem_F.1 ha with ha | ⟨c, hc', hca⟩
      · exact mem_F.2 (.inl (hYZ a ha))
      · exact mem_F.2 (.inr ⟨c.1, hYZ c hc', hca⟩)
    rw [← card_map (Function.Embedding.subtype _)]
    refine (hPfrag w.1).2.2 _ (fun z hz => ?_) (fun z hz => ?_)
    · obtain ⟨u, -, rfl⟩ := mem_map.1 hz
      exact mem_cls.2 (r.trans' (r.symm' w.2) u.2)
    · obtain ⟨u, hu, rfl⟩ := mem_map.1 hz
      refine lift _ _ (fun a ha => lift _ _ (fun c hc' => ?_) a ha) u hu
      rw [mem_singleton.1 hc']
      exact mem_singleton_self _
  have hslt : Fintype.card {z // r x0 z} < Fintype.card V :=
    Fintype.card_subtype_lt h01
  have hHi : IsIterated (sub A r x0) :=
    ih.apply hslt (sub_orientation hA r x0) (sub_transitive hv hr x0) hsubd
      (tight_flip (sub_orientation hA r x0) (sub_transitive hv hr x0) hsubd hsubt)
  have T : ∀ {W : Type u} [Fintype W] (B : W → W → Prop), IsIterated B →
      ∀ x, (secondSphere B x).card = (out B x).card :=
    fun B hB => (secondSphere_eq_of_iterated hB).2.2
  exact ⟨Q, hQo, hQv, T _ hQi, sub_orientation hA r x0, sub_transitive hv hr x0, T _ hHi,
    blocks_decomp hv hr hQ' x0⟩

lemma cycle_power_case (hA : IsOrientation A) (hv : IsVertexTransitive A) (hs : Strong A)
    {d : ℕ} (hd : ∀ x, (out A x).card = d) (hd0 : 0 < d) (hm : MinB A d)
    (hn : 2 * d < Fintype.card V)
    (harc : ∃ x y, A x y ∧ ∀ z, A x z → z ≠ y → A y z) :
    ∃ n : ℕ, n = Fintype.card V ∧ 2 * d < n ∧ ∃ e : V ≃ ZMod n,
      ∀ x y, A x y ↔ cyclePower n d (e x) (e y) := by
  obtain ⟨x0, y0, h0, h1⟩ := harc
  have hex : ∀ x, ∃ y, A x y ∧ ∀ z, A x z → z ≠ y → A y z := by
    intro x
    obtain ⟨e, rfl⟩ := hv x0 x
    refine ⟨e y0, e.map_rel_iff.2 h0, fun z hz hne => ?_⟩
    obtain ⟨w, rfl⟩ := e.surjective z
    exact e.map_rel_iff.2 (h1 w (e.map_rel_iff.1 hz) fun h => hne (h ▸ rfl))
  choose f hf1 hf2 using hex
  have hfe : ∀ (e : A ≃r A) x, f (e x) = e (f x) := by
    intro e x
    by_contra hne
    have h2 : A (e x) (e (f x)) := e.map_rel_iff.2 (hf1 x)
    have h3 : A (f (e x)) (e (f x)) := hf2 _ _ h2 (Ne.symm hne)
    obtain ⟨w, hw⟩ := e.surjective (f (e x))
    rw [← hw] at h3 hne
    have h4 : A x w := e.map_rel_iff.1 (hw ▸ hf1 (e x))
    have h5 : A (f x) w := hf2 x w h4 fun h => hne (h ▸ rfl)
    exact hA _ _ h3 (e.map_rel_iff.2 h5)
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨e, he⟩ := hv (f x0) z
    exact ⟨e x0, by rw [hfe, he]⟩
  let σ : Equiv.Perm V := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩
  have hσ : ∀ x, σ x = f x := fun x => rfl
  have hstep : ∀ x z, A x z → z ≠ σ x → A (σ x) z := fun x z => hf2 x z
  have hcomm : ∀ (e : A ≃r A) (i : ℕ) x, (σ ^ i) (e x) = e ((σ ^ i) x) := by
    intro e i x
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hσ, hσ, hfe]
  let r : Setoid V := Equiv.Perm.SameCycle.setoid σ
  have hr_iff : ∀ x y, r x y ↔ ∃ i : ℕ, (σ ^ i) x = y := by
    intro x y
    constructor
    · exact fun h => h.exists_nat_pow_eq
    · rintro ⟨i, hi⟩
      exact ⟨i, by simpa using hi⟩
  have hr : Inv A r := by
    intro e x y
    rw [hr_iff, hr_iff]
    exact exists_congr fun i => by rw [hcomm, e.injective.eq_iff]
  have hcom : ∀ x x' z, r x x' → ¬ r x z → A x z → A x' z := by
    intro x x' z hxx hxz ha
    obtain ⟨i, rfl⟩ := (hr_iff _ _).1 hxx
    clear hxx
    induction i with
    | zero => simpa using ha
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hstep _ _ ih fun h => hxz ((hr_iff _ _).2 ⟨i + 1, by
        rw [pow_succ', Equiv.Perm.mul_apply, h]⟩)
  have hone : ∀ x y, r x y := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x, y, hxy⟩ := hcon
    set h := (cls r x).card with hh
    have hc : ∀ z, (cls r z).card = h := fun z => card_cls hv hr z x
    set L := bd A (cls r x) with hL
    have hbdL : ∀ z, bd A (cls r z) = L := by
      intro z
      obtain ⟨e, rfl⟩ := hv x z
      rw [cls_img hr, bd_img]
    have hdvd : h ∣ L := (incidence hv hr hc hbdL x).2
    have hsub : F A (cls r x) \ cls r x ⊆ out A x \ cls r x := by
      intro z hz
      obtain ⟨hz1, hz2⟩ := mem_sdiff.1 hz
      rcases mem_F.1 hz1 with hz1 | ⟨w, hw, hwz⟩
      · exact absurd hz1 hz2
      refine mem_sdiff.2 ⟨mem_out.2 (hcom w x z (r.symm' (mem_cls.1 hw)) (fun h => hz2 ?_) hwz),
        hz2⟩
      exact mem_cls.2 (r.trans' (mem_cls.1 hw) h)
    have hLd : L < d := by
      have h1 := card_le_card hsub
      have h2 : (out A x \ cls r x).card < (out A x).card := by
        refine card_lt_card ((ssubset_iff_of_subset sdiff_subset).2 ⟨f x, ?_, fun h => ?_⟩)
        · exact mem_out.2 (hf1 x)
        · exact (mem_sdiff.1 h).2 (mem_cls.2 ((hr_iff _ _).2 ⟨1, by simp [hσ]⟩))
      rw [hd] at h2
      exact lt_of_le_of_lt h1 h2
    have hL0 : 0 < L := by
      refine Nat.pos_of_ne_zero fun h0 => ?_
      have hE0 : F A (cls r x) \ cls r x = ∅ := card_eq_zero.1 h0
      have hcl : Closed A (cls r x) := by
        intro a haK c hac
        by_contra hcK
        have : c ∈ F A (cls r x) \ cls r x := mem_sdiff.2 ⟨mem_F.2 (.inr ⟨a, haK, hac⟩), hcK⟩
        simp [hE0] at this
      have hu := hs _ ⟨x, self_mem_cls r x⟩ hcl
      exact hxy (mem_cls.1 (hu ▸ mem_univ y))
    have hhL : h ≤ L := Nat.le_of_dvd hL0 hdvd
    have hadm : Adm A (cls r x) := by
      refine ⟨⟨x, self_mem_cls r x⟩, fun hu => ?_⟩
      have h1 := card_F (A := A) (cls r x)
      rw [hu, card_univ] at h1
      omega
    have := hm.1 _ hadm
    omega
  -- a single cycle
  set n := Fintype.card V with hnV
  have hn0 : NeZero n := ⟨by omega⟩
  have hcyc : σ.IsCycleOn (univ : Finset V) := by
    refine ⟨by simp [Set.bijOn_univ], fun a _ b _ => hone a b⟩
  have hinj : Function.Injective (fun j : ZMod n => (σ ^ j.val) x0) := by
    intro i j hij
    have := (hcyc.pow_apply_eq_pow_apply (mem_univ x0)).1 hij
    rw [card_univ, ← hnV] at this
    exact ZMod.val_injective n (Nat.ModEq.eq_of_lt_of_lt this (ZMod.val_lt i) (ZMod.val_lt j))
  have hbij : Function.Bijective (fun j : ZMod n => (σ ^ j.val) x0) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by rw [ZMod.card]⟩
  let φ : ZMod n ≃ V := Equiv.ofBijective _ hbij
  have hpow : ∀ (x : V) (a : ℕ), (σ ^ a) x = (σ ^ (a % n)) x := by
    intro x a
    have := (hcyc.pow_apply_eq_pow_apply (mem_univ x) (m := a) (n := a % n)).2
    rw [card_univ, ← hnV] at this
    exact this (Nat.mod_modEq a n).symm
  -- the predecessors of a vertex form an interval
  have hback : ∀ (x : V) (j i : ℕ), j < n → i < j → A x ((σ ^ j) x) →
      A ((σ ^ i) x) ((σ ^ j) x) := by
    intro x j i hj hij ha
    induction i with
    | zero => simpa using ha
    | succ i ih =>
      have h1 := ih (by omega)
      rw [pow_succ', Equiv.Perm.mul_apply]
      refine hstep _ _ h1 fun h => ?_
      rw [← Equiv.Perm.mul_apply, ← pow_succ'] at h
      have := (hcyc.pow_apply_eq_pow_apply (mem_univ x)).1 h
      rw [card_univ, ← hnV] at this
      have := Nat.ModEq.eq_of_lt_of_lt this hj (by omega)
      omega
  have hpred : ∀ z : V, ∀ m, 1 ≤ m → m ≤ d → A ((σ ^ (n - m)) z) z := by
    intro z
    let P := (range n).filter (fun m => 1 ≤ m ∧ A ((σ ^ (n - m)) z) z)
    have hcancel : ∀ a b, a + b = n → (σ ^ a) ((σ ^ b) z) = z := by
      intro a b h
      rw [← Equiv.Perm.mul_apply, ← pow_add, h, hpow z n, Nat.mod_self]
      rfl
    have hdown : ∀ m ∈ P, ∀ m', 1 ≤ m' → m' ≤ m → m' ∈ P := by
      intro m hm' m' h1 h2
      obtain ⟨hmn, hm1, ha⟩ := mem_filter.1 hm'
      rw [mem_range] at hmn
      have e1 : (σ ^ m) ((σ ^ (n - m)) z) = z := hcancel _ _ (by omega)
      have := hback ((σ ^ (n - m)) z) m (m - m') hmn (by omega) (by rwa [e1])
      rw [e1, ← Equiv.Perm.mul_apply, ← pow_add,
        show m - m' + (n - m) = n - m' by omega] at this
      exact mem_filter.2 ⟨mem_range.2 (by omega), h1, this⟩
    have hPc : P.card = d := by
      have hin : (out (flip A) z).card = d := (degree_eq hv z z).2.trans (hd z)
      rw [← hin]
      refine card_bij (fun m _ => (σ ^ (n - m)) z) (fun m hm' => ?_) (fun a ha b hb h => ?_)
        (fun w hw => ?_)
      · exact mem_out.2 (mem_filter.1 hm').2.2
      · obtain ⟨ha1, ha2, -⟩ := mem_filter.1 ha
        obtain ⟨hb1, hb2, -⟩ := mem_filter.1 hb
        rw [mem_range] at ha1 hb1
        have := (hcyc.pow_apply_eq_pow_apply (mem_univ z)).1 h
        rw [card_univ, ← hnV] at this
        have := Nat.ModEq.eq_of_lt_of_lt this (by omega) (by omega)
        omega
      · have hwz : A w z := (mem_out (A := flip A)).1 hw
        obtain ⟨m, hm'⟩ := (hr_iff _ _).1 (hone w z)
        rw [hpow] at hm'
        set j := m % n with hj
        have hjn : j < n := Nat.mod_lt _ (by omega)
        have hj0 : j ≠ 0 := by
          intro h
          rw [h] at hm'
          exact hA.irrefl z (by rwa [show w = z from hm'] at hwz)
        have e1 : (σ ^ (n - j)) z = w := by
          rw [← hm', ← Equiv.Perm.mul_apply, ← pow_add, show n - j + j = n by omega, hpow w n,
            Nat.mod_self]
          rfl
        exact ⟨j, mem_filter.2 ⟨mem_range.2 hjn, by omega, e1 ▸ hwz⟩, e1⟩
    intro m h1 h2
    refine (mem_filter.1 (?_ : m ∈ P)).2.2
    by_contra hm'
    have : P ⊆ Ico 1 m := by
      intro a ha
      have ha1 := (mem_filter.1 ha).2.1
      refine mem_Ico.2 ⟨ha1, ?_⟩
      by_contra h
      exact hm' (hdown a ha m h1 (by omega))
    have := card_le_card this
    rw [Nat.card_Ico, hPc] at this
    omega
  have hsucc : ∀ (x : V) (m : ℕ), 1 ≤ m → m ≤ d → A x ((σ ^ m) x) := by
    intro x m h1 h2
    have := hpred ((σ ^ m) x) m h1 h2
    rwa [← Equiv.Perm.mul_apply, ← pow_add, show n - m + m = n by omega, hpow x n,
      Nat.mod_self, pow_zero, Equiv.Perm.one_apply] at this
  have hchar : ∀ x y, A x y ↔ ∃ m, 1 ≤ m ∧ m ≤ d ∧ y = (σ ^ m) x := by
    intro x y
    have hsub : (Icc 1 d).image (fun m => (σ ^ m) x) = out A x := by
      refine eq_of_subset_of_card_le (fun z hz => ?_) ?_
      · obtain ⟨m, hm', rfl⟩ := mem_image.1 hz
        obtain ⟨h1, h2⟩ := mem_Icc.1 hm'
        exact mem_out.2 (hsucc x m h1 h2)
      · rw [card_image_of_injOn, Nat.card_Icc, hd]
        · omega
        intro a ha b hb h
        simp only [coe_Icc, Set.mem_Icc] at ha hb
        have := (hcyc.pow_apply_eq_pow_apply (mem_univ x)).1 h
        rw [card_univ, ← hnV] at this
        exact Nat.ModEq.eq_of_lt_of_lt this (by omega) (by omega)
    rw [← mem_out (A := A), ← hsub, mem_image]
    constructor
    · rintro ⟨m, hm', rfl⟩
      exact ⟨m, (mem_Icc.1 hm').1, (mem_Icc.1 hm').2, rfl⟩
    · rintro ⟨m, h1, h2, rfl⟩
      exact ⟨m, mem_Icc.2 ⟨h1, h2⟩, rfl⟩
  have hφ : ∀ j : ZMod n, φ j = (σ ^ j.val) x0 := fun j => rfl
  have hshift : ∀ (j : ZMod n) (m : ℕ), (σ ^ m) (φ j) = φ (j + m) := by
    intro j m
    rw [hφ, hφ, ← Equiv.Perm.mul_apply, ← pow_add, hpow]
    congr 3
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod, add_comm]
  refine ⟨n, (by assumption), hn, φ.symm, fun x y => ?_⟩
  obtain ⟨i, rfl⟩ := φ.surjective x
  obtain ⟨j, rfl⟩ := φ.surjective y
  rw [hchar, φ.symm_apply_apply, φ.symm_apply_apply]
  refine exists_congr fun m => and_congr_right' (and_congr_right' ?_)
  rw [hshift, φ.injective.eq_iff]

/-- Internal degree of a block is at least `d - κ`. -/
lemma block_degree {r : Setoid V} {d k : ℕ}
    (hd : ∀ x, (out A x).card = d) (hfr : ∀ x, Frag A k (cls r x)) (a : V) :
    d ≤ (out A a ∩ cls r a).card + k := by
  have h1 := card_sdiff_add_card_inter (out A a) (cls r a)
  rw [hd] at h1
  have h2 : (out A a \ cls r a).card ≤ k := by
    rw [← (hfr a).2]
    refine card_le_card fun z hz => ?_
    obtain ⟨hz1, hz2⟩ := mem_sdiff.1 hz
    exact mem_sdiff.2 ⟨mem_F.2 (.inr ⟨a, self_mem_cls r a, mem_out.1 hz1⟩), hz2⟩
  omega

omit [Fintype V] in
/-- All blocks of an invariant partition induce isomorphic digraphs. -/
lemma blocks_iso {r : Setoid V} (hv : IsVertexTransitive A) (hr : Inv A r) (a b : V) :
    Nonempty (sub A r a ≃r sub A r b) := by
  obtain ⟨e, rfl⟩ := hv a b
  exact ⟨⟨e.toEquiv.subtypeEquiv fun z => (hr e a z).symm, fun {_ _} => e.map_rel_iff⟩⟩

/-- `n = 2 * d + 1` forces a regular tournament. -/
lemma tournament_case (hA : IsOrientation A) (hv : IsVertexTransitive A) {d : ℕ}
    (hd : ∀ x, (out A x).card = d) (hn : Fintype.card V = 2 * d + 1) :
    IsRegularTournament A := by
  have hin : ∀ x, (out (flip A) x).card = d := fun x => (degree_eq hv x x).2.trans (hd x)
  have hnc : ∀ (B : V → V → Prop) x, {y | B x y}.ncard = (out B x).card := by
    intro B x
    rw [← Set.ncard_coe_finset]; congr 1; ext; simp
  refine ⟨hA, hv, fun x y hxy => ?_, d, fun x =>
    ⟨(hnc A x).trans (hd x), (hnc (flip A) x).trans (hin x)⟩⟩
  have hdis : Disjoint (out A x) (out (flip A) x) := disjoint_left.2 fun z h1 h2 =>
    hA _ _ (mem_out.1 h1) ((mem_out (A := flip A)).1 h2)
  have hx : x ∉ out A x ∪ out (flip A) x := by
    rw [mem_union, mem_out, mem_out, not_or]; exact ⟨hA.irrefl x, hA.irrefl x⟩
  have hu : insert x (out A x ∪ out (flip A) x) = univ := by
    refine eq_univ_of_card _ ?_
    rw [card_insert_of_notMem hx, card_union_of_disjoint hdis, hd, hin, hn]; omega
  have hy : y ∈ insert x (out A x ∪ out (flip A) x) := hu ▸ mem_univ y
  rw [mem_insert, mem_union, mem_out, mem_out] at hy
  rcases hy with rfl | h
  · exact absurd rfl hxy
  · exact h

/-- Non-vacuity of the hypotheses of `girth_equality`, including primality: the directed
five-cycle with `d = 1`, `g = 5`. -/
example : IsOrientation (cyclePower 5 1) ∧ IsVertexTransitive (cyclePower 5 1) ∧
    (∀ x, (out (cyclePower 5 1) x).card = 1) ∧
    (∀ m x, 0 < m → m < 5 → ¬ Walk (cyclePower 5 1) m x x) ∧
    Fintype.card (ZMod 5) = (5 - 1) * 1 + 1 ∧ IsPrime (cyclePower 5 1) := by
  have key : ∀ a b : ZMod 5, cyclePower 5 1 a b ↔ b = a + 1 := by
    intro a b
    constructor
    · rintro ⟨j, h1, h2, h3⟩
      rw [h3, show j = 1 by omega, Nat.cast_one]
    · exact fun h => ⟨1, le_rfl, le_rfl, by rw [h, Nat.cast_one]⟩
  have hit : IsIterated (cyclePower 5 1) :=
    .cycle 5 1 le_rfl (by omega) (Equiv.refl _) fun _ _ => Iff.rfl
  obtain ⟨h1, h2, -⟩ := secondSphere_eq_of_iterated hit
  refine ⟨h1, h2, fun x => ?_, fun m x hm hm5 h => ?_, by rw [ZMod.card], ?_⟩
  · have : out (cyclePower 5 1) x = {x + 1} := by ext y; simp [key]
    rw [this, card_singleton]
  · have w : ∀ m (y : ZMod 5), Walk (cyclePower 5 1) m x y → y = x + (m : ZMod 5) := by
      intro m
      induction m with
      | zero => intro y h; simpa [Walk] using h.symm
      | succ m ih =>
        intro y h
        obtain ⟨z, hz, hzy⟩ := h
        rw [(key _ _).1 hzy, ih z hz, Nat.cast_succ, add_assoc]
    have h0 : ((m : ℕ) : ZMod 5) = 0 := left_eq_add.1 (w m x h)
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd hm h0
    omega
  · intro α β Q H e _
    have h5 : Nat.card α * Nat.card β = 5 := by
      rw [← Nat.card_prod, ← Nat.card_congr e, Nat.card_zmod]
    have hp : Nat.Prime 5 := by norm_num
    rcases hp.eq_one_or_self_of_dvd _ ⟨_, h5.symm⟩ with h | h
    · exact .inl h
    · rw [h] at h5; right; omega

/-- The two spheres of the example, as sets (at the origin). -/
example : out (lexProd (cyclePower 5 1) (cyclePower 3 1)) (0, 0) =
      {(0, 1), (1, 0), (1, 1), (1, 2)} ∧
    secondSphere (lexProd (cyclePower 5 1) (cyclePower 3 1)) (0, 0) =
      {(0, 2), (2, 0), (2, 1), (2, 2)} := by
  have key : ∀ (n : ℕ) (a b : ZMod n), cyclePower n 1 a b ↔ b = a + 1 := by
    intro n a b
    constructor
    · rintro ⟨j, h1, h2, h3⟩
      rw [h3, show j = 1 by omega, Nat.cast_one]
    · exact fun h => ⟨1, le_rfl, le_rfl, by rw [h, Nat.cast_one]⟩
  have hL : ∀ a b : ZMod 5 × ZMod 3, lexProd (cyclePower 5 1) (cyclePower 3 1) a b ↔
      b.1 = a.1 + 1 ∨ (a.1 = b.1 ∧ b.2 = a.2 + 1) := by
    intro a b; simp only [lexProd, key]
  constructor
  · ext ⟨a, b⟩
    rw [mem_out, hL]
    revert a b
    decide
  · ext ⟨a, b⟩
    simp only [secondSphere, mem_filter, mem_univ, true_and, hL]
    revert a b
    decide

end


end TransitiveSpheres

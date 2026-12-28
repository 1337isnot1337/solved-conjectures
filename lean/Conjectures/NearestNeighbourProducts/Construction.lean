import Conjectures.NearestNeighbourProducts.Products
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Option
import Mathlib.Tactic.Ring

/-!
# The graph `G_L`

This file defines the graph `G_L` of Section 1 of the written proof and proves Lemma 2:

* `exists_walk_root`: every vertex has distance at most `2 L + 1` from the node of level `L`;
* `maxDegree_layeredGraph_le`: the maximum degree is at most five;
* `two_pow_le_treewidth`: the treewidth is at least `2 ^ L`.

`clustered_layeredGraph` is the property that the proof of Theorem 2 needs: after the deletion of
`a` vertices the other ones form at most `4 a + 1` classes of small diameter.
-/

namespace NearestNeighbourProducts

open SimpleGraph
open scoped Classical

/-- Names for the vertices of the graphs `G_L`. The grid points of `N_j` are numbered by pairs
`(a, b)` with `0 ≤ a, b < 2 ^ (L - j)`.

* `node j a b` is the node of level `j` at the point `(a, b)` of `N_j`.
* `corner j a b` is the corner of level `j + 1` at the point `(a, b)` of `N_j`.
* `midU a b` is the midpoint between the points `(a, b)` and `(a + 1, b)` of `N_0`.
* `midV a b` is the midpoint between the points `(a, b)` and `(a, b + 1)` of `N_0`. -/
inductive RawVertex
  | node (j a b : ℕ)
  | corner (j a b : ℕ)
  | midU (a b : ℕ)
  | midV (a b : ℕ)

open RawVertex

/-- The ranges of the indices for the graph `G_L`. -/
def Valid (L : ℕ) : RawVertex → Prop
  | node j a b => j ≤ L ∧ a < 2 ^ (L - j) ∧ b < 2 ^ (L - j)
  | corner j a b => j < L ∧ a < 2 ^ (L - j) ∧ b < 2 ^ (L - j)
  | midU a b => a + 1 < 2 ^ L ∧ b < 2 ^ L
  | midV a b => a < 2 ^ L ∧ b + 1 < 2 ^ L

/-- The vertices of `G_L`. -/
def Vertex (L : ℕ) : Type := {r : RawVertex // Valid L r}

/-- The edges of `G_L`, directed from a corner or a midpoint to a node. A corner is joined to the
node below it and to the node of the parent `(a / 2, b / 2)`; a midpoint is joined to the two nodes
between which it lies. -/
inductive Link : RawVertex → RawVertex → Prop
  | below (j a b : ℕ) : Link (corner j a b) (node j a b)
  | parent (j a b : ℕ) : Link (corner j a b) (node (j + 1) (a / 2) (b / 2))
  | midU₁ (a b : ℕ) : Link (midU a b) (node 0 a b)
  | midU₂ (a b : ℕ) : Link (midU a b) (node 0 (a + 1) b)
  | midV₁ (a b : ℕ) : Link (midV a b) (node 0 a b)
  | midV₂ (a b : ℕ) : Link (midV a b) (node 0 a (b + 1))

/-- The graph `G_L` of the written proof. -/
def layeredGraph (L : ℕ) : SimpleGraph (Vertex L) where
  Adj x y := Link x.1 y.1 ∨ Link y.1 x.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by
    have : ∀ r, ¬ Link r r := by rintro r ⟨⟩
    exact h.elim (this _) (this _)⟩

/-! ## The number of vertices -/

/-- The set of the vertices of `G_L`. -/
noncomputable def vertexFinset (L : ℕ) : Finset RawVertex :=
  ((Finset.range (L + 1)).biUnion fun j =>
    (Finset.range (2 ^ (L - j)) ×ˢ Finset.range (2 ^ (L - j))).image fun p => node j p.1 p.2) ∪
  ((Finset.range L).biUnion fun j =>
    (Finset.range (2 ^ (L - j)) ×ˢ Finset.range (2 ^ (L - j))).image fun p => corner j p.1 p.2) ∪
  ((Finset.range (2 ^ L) ×ˢ Finset.range (2 ^ L)).image fun p => midU p.1 p.2) ∪
  ((Finset.range (2 ^ L) ×ˢ Finset.range (2 ^ L)).image fun p => midV p.1 p.2)

lemma mem_vertexFinset {L : ℕ} {r : RawVertex} (h : Valid L r) : r ∈ vertexFinset L := by
  unfold vertexFinset
  rcases r with ⟨j, a, b⟩ | ⟨j, a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> simp only [Valid] at h <;>
    simp <;> omega

instance (L : ℕ) : Finite (Vertex L) :=
  Finite.of_injective (β := vertexFinset L) (fun x => ⟨x.1, mem_vertexFinset x.2⟩)
    fun _ _ h => Subtype.ext (congrArg (fun z => z.1) h)

lemma three_mul_sum_four_pow (n : ℕ) : 3 * ∑ i ∈ Finset.range n, 4 ^ i + 1 = 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

/-- The upper bound in Remark 1. -/
lemma card_vertex_lt (L : ℕ) : Nat.card (Vertex L) < 5 * 4 ^ L := by
  have h1 : Nat.card (Vertex L) ≤ (vertexFinset L).card := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective
      (fun x : Vertex L => (⟨x.1, mem_vertexFinset x.2⟩ : vertexFinset L))
      fun _ _ h => Subtype.ext (congrArg (fun z => z.1) h)
  have hsq : ∀ (n : ℕ) (f : ℕ × ℕ → RawVertex),
      ((Finset.range (2 ^ n) ×ˢ Finset.range (2 ^ n)).image f).card ≤ 4 ^ n := by
    intro n f
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_range, ← mul_pow]
    norm_num
  have hnode : ((Finset.range (L + 1)).biUnion fun j =>
      (Finset.range (2 ^ (L - j)) ×ˢ Finset.range (2 ^ (L - j))).image
        fun p => node j p.1 p.2).card ≤ ∑ i ∈ Finset.range (L + 1), 4 ^ i := by
    refine Finset.card_biUnion_le.trans ?_
    rw [← Finset.sum_range_reflect (fun i => 4 ^ i)]
    exact Finset.sum_le_sum fun j _ => by simpa using hsq (L - j) _
  have hcorner : ((Finset.range L).biUnion fun j =>
      (Finset.range (2 ^ (L - j)) ×ˢ Finset.range (2 ^ (L - j))).image
        fun p => corner j p.1 p.2).card ≤ ∑ i ∈ Finset.range (L + 1), 4 ^ i := by
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (Nat.le_succ L))).trans ?_
    rw [← Finset.sum_range_reflect (fun i => 4 ^ i)]
    exact Finset.sum_le_sum fun j _ => by simpa using hsq (L - j) _
  have hU := hsq L fun p => midU p.1 p.2
  have hV := hsq L fun p => midV p.1 p.2
  have h2 := three_mul_sum_four_pow (L + 1)
  rw [pow_succ] at h2
  have h3 : (vertexFinset L).card ≤ _ := (Finset.card_union_le _ _).trans (Nat.add_le_add_right
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
  omega

/-- The lower bound in Remark 1. -/
lemma four_pow_le_card_vertex (L : ℕ) : 4 ^ L ≤ Nat.card (Vertex L) := by
  let f : Fin (2 ^ L) × Fin (2 ^ L) → Vertex L := fun p =>
    ⟨node 0 p.1 p.2, Nat.zero_le _, by simp, by simp⟩
  have h := Nat.card_le_card_of_injective f fun p q h => by
    have h' := congrArg Subtype.val h
    simp only [f, node.injEq, true_and] at h'
    exact Prod.ext (Fin.ext h'.1) (Fin.ext h'.2)
  rwa [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin, ← mul_pow] at h

/-! ## The spanning tree -/

/-- The parent of a vertex in a breadth-first spanning tree of `G_L`. -/
def rawUp : RawVertex → RawVertex
  | node j a b => corner j a b
  | corner j a b => node (j + 1) (a / 2) (b / 2)
  | midU a b => node 0 a b
  | midV a b => node 0 a b

/-- The distance of a vertex from the root in the spanning tree. -/
def height (L : ℕ) : RawVertex → ℕ
  | node j _ _ => 2 * (L - j)
  | corner j _ _ => 2 * (L - j) - 1
  | midU _ _ => 2 * L + 1
  | midV _ _ => 2 * L + 1

lemma height_le (L : ℕ) (r : RawVertex) : height L r ≤ 2 * L + 1 := by
  cases r <;> simp only [height] <;> omega

/-- The node `o` of level `L`. -/
def root (L : ℕ) : Vertex L := ⟨node L 0 0, le_rfl, by simp, by simp⟩

lemma half_lt {a L j : ℕ} (hj : j < L) (ha : a < 2 ^ (L - j)) : a / 2 < 2 ^ (L - (j + 1)) := by
  have : L - j = L - (j + 1) + 1 := by omega
  rw [this, pow_succ] at ha
  omega

lemma up_spec {L : ℕ} (x : Vertex L) (hx : x ≠ root L) :
    ∃ h : Valid L (rawUp x.1), (layeredGraph L).Adj x ⟨rawUp x.1, h⟩ ∧
      height L (rawUp x.1) + 1 = height L x.1 := by
  obtain ⟨⟨j, a, b⟩ | ⟨j, a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩, h⟩ := x
  · obtain ⟨h1, h2, h3⟩ := h
    have hj : j < L := by
      refine lt_of_le_of_ne h1 fun e => hx ?_
      subst e
      rw [Nat.sub_self, pow_zero, Nat.lt_one_iff] at h2 h3
      subst h2 h3; rfl
    exact ⟨⟨hj, h2, h3⟩, Or.inr (.below _ _ _), by simp only [rawUp, height]; omega⟩
  · obtain ⟨h1, h2, h3⟩ := h
    exact ⟨⟨h1, half_lt h1 h2, half_lt h1 h3⟩, Or.inl (.parent _ _ _), by
      simp only [rawUp, height]; omega⟩
  · obtain ⟨h1, h2⟩ := h
    exact ⟨⟨Nat.zero_le _, by simp only [Nat.sub_zero]; omega, by simpa using h2⟩,
      Or.inl (.midU₁ _ _), by simp only [rawUp, height]; omega⟩
  · obtain ⟨h1, h2⟩ := h
    exact ⟨⟨Nat.zero_le _, by simpa using h1, by simp only [Nat.sub_zero]; omega⟩,
      Or.inl (.midV₁ _ _), by simp only [rawUp, height]; omega⟩

/-- Go up in the spanning tree from `x` until the root is reached or the next vertex is in `A`. -/
lemma exists_top {L : ℕ} (A : Finset (Vertex L)) : ∀ (n : ℕ) (x : Vertex L), height L x.1 = n →
    x ∉ A → ∃ y, (y ≠ root L → ∃ z ∈ A, z.1 = rawUp y.1) ∧
      AvoidWalk (layeredGraph L) A n x y := by
  intro n
  induction n with
  | zero =>
    intro x hn hx
    have : x = root L := by
      by_contra h
      obtain ⟨_, _, h⟩ := up_spec x h
      omega
    exact ⟨x, fun h => absurd this h, .nil, le_rfl, by simpa using hx⟩
  | succ n ih =>
    intro x hn hx
    by_cases hr : x = root L
    · exact ⟨x, fun h => absurd hr h, .nil, Nat.zero_le _, by simpa using hx⟩
    · obtain ⟨hv, hadj, hh⟩ := up_spec x hr
      by_cases hA : (⟨rawUp x.1, hv⟩ : Vertex L) ∈ A
      · exact ⟨x, fun _ => ⟨_, hA, rfl⟩, .nil, Nat.zero_le _, by simpa using hx⟩
      · obtain ⟨y, hy, hw⟩ := ih ⟨rawUp x.1, hv⟩ (by change height L (rawUp x.1) = n; omega) hA
        exact ⟨y, hy, hw.cons hadj hx⟩

/-- Lemma 2 (1): every vertex of `G_L` is joined to the node `o` of level `L` by a walk of length at
most `2 L + 1`. -/
theorem exists_walk_root {L : ℕ} (x : Vertex L) :
    ∃ p : (layeredGraph L).Walk x (root L), p.length ≤ 2 * L + 1 := by
  obtain ⟨y, hy, p, hp, -⟩ := exists_top ∅ _ x rfl (by simp)
  have : y = root L := by
    by_contra h
    obtain ⟨z, hz, -⟩ := hy h
    simp at hz
  subst this
  exact ⟨p, hp.trans (height_le _ _)⟩

/-- A number that distinguishes the children of a vertex in the spanning tree. -/
def childCode : RawVertex → ℕ
  | node _ _ _ => 0
  | corner _ a b => 2 * (a % 2) + b % 2
  | midU _ _ => 0
  | midV _ _ => 1

lemma childCode_lt (r : RawVertex) : childCode r < 4 := by
  cases r <;> simp only [childCode] <;> omega

lemma eq_of_childCode {r r' : RawVertex} (h : rawUp r = rawUp r')
    (h' : childCode r = childCode r') : r = r' := by
  cases r <;> cases r' <;> simp only [rawUp, childCode, node.injEq, corner.injEq,
    reduceCtorEq] at h h'
  all_goals first
    | (obtain ⟨rfl, rfl, rfl⟩ := h; rfl)
    | exact h.1.elim
    | omega
    | (obtain ⟨-, rfl, rfl⟩ := h; rfl)
    | (rw [corner.injEq]; omega)

/-- After the deletion of `a` vertices the other vertices of `G_L` form at most `4 a + 1` classes in
which any two vertices are joined by a walk of length at most `4 L + 2`. -/
lemma clustered_layeredGraph (L a : ℕ) :
    Clustered (layeredGraph L) a (4 * a + 1) (4 * L + 2) := by
  intro A hA
  have : Nonempty (Vertex L) := ⟨root L⟩
  choose! top htop hwalk using fun (x : Vertex L) (hx : x ∉ A) => exists_top A _ x rfl hx
  let F : Finset (Option (RawVertex × ℕ)) :=
    Finset.insertNone (A.image (fun z => z.1) ×ˢ Finset.range 4)
  have hF : F.card ≤ 4 * a + 1 := by
    simp only [F, Finset.card_insertNone, Finset.card_product, Finset.card_range]
    have := Finset.card_image_le (s := A) (f := fun z : Vertex L => z.1)
    omega
  let key : Vertex L → Option (RawVertex × ℕ) := fun y =>
    if y = root L then none else some (rawUp y.1, childCode y.1)
  have hkey : ∀ x, x ∉ A → key (top x) ∈ F := by
    intro x hx
    simp only [key]
    split_ifs with h
    · exact Finset.none_mem_insertNone
    · obtain ⟨z, hz, hz'⟩ := htop x hx h
      rw [Finset.some_mem_insertNone, Finset.mem_product]
      exact ⟨Finset.mem_image.2 ⟨z, hz, hz'⟩, Finset.mem_range.2 (childCode_lt _)⟩
  have hinj : Function.Injective key := by
    intro y y' h
    simp only [key] at h
    split_ifs at h with h1 h2 h2
    · exact h1.trans h2.symm
    · rw [Option.some.injEq, Prod.mk.injEq] at h
      exact Subtype.ext (eq_of_childCode h.1 h.2)
  let c : Vertex L → Fin (4 * a + 1) := fun x =>
    if h : x ∈ A then 0 else Fin.castLE hF (F.equivFin ⟨key (top x), hkey x h⟩)
  refine ⟨c, fun x y hx hy hxy => ?_⟩
  simp only [c, dite_eq_right hx, dite_eq_right hy] at hxy
  have h1 := congrArg Subtype.val (F.equivFin.injective (Fin.castLE_injective hF hxy))
  have h2 : top x = top y := hinj h1
  have h3 := hwalk x hx
  rw [h2] at h3
  refine (h3.trans (hwalk y hy).symm).mono ?_
  have := height_le L x.1
  have := height_le L y.1
  omega

/-! ## The maximum degree -/

/-- A list that contains all neighbours of a vertex. -/
noncomputable def neighbourList : RawVertex → Finset RawVertex
  | node 0 a b => {corner 0 a b, midU a b, midU (a - 1) b, midV a b, midV a (b - 1)}
  | node (j + 1) a b => {corner (j + 1) a b, corner j (2 * a) (2 * b), corner j (2 * a + 1) (2 * b),
      corner j (2 * a) (2 * b + 1), corner j (2 * a + 1) (2 * b + 1)}
  | corner j a b => {node j a b, node (j + 1) (a / 2) (b / 2)}
  | midU a b => {node 0 a b, node 0 (a + 1) b}
  | midV a b => {node 0 a b, node 0 a (b + 1)}

lemma card_neighbourList_le (r : RawVertex) : (neighbourList r).card ≤ 5 := by
  rcases r with ⟨_ | j, a, b⟩ | ⟨j, a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> simp only [neighbourList]
  · exact Finset.card_le_five
  · exact Finset.card_le_five
  all_goals exact Finset.card_le_two.trans (by omega)

lemma mem_neighbourList {r r' : RawVertex} (h : Link r r' ∨ Link r' r) : r' ∈ neighbourList r := by
  rcases h with h | h
  · cases h <;> simp [neighbourList]
  · cases h with
    | below j a b => cases j <;> simp [neighbourList]
    | parent j a b =>
      simp only [neighbourList, Finset.mem_insert, Finset.mem_singleton, corner.injEq, true_and]
      omega
    | _ => simp [neighbourList]

/-- Lemma 2 (2): the maximum degree of `G_L` is at most five. -/
theorem maxDegree_layeredGraph_le (L : ℕ) [Fintype (Vertex L)]
    [DecidableRel (layeredGraph L).Adj] : (layeredGraph L).maxDegree ≤ 5 := by
  refine maxDegree_le_of_forall_degree_le _ _ fun x => ?_
  rw [← card_neighborFinset_eq_degree]
  refine (Finset.card_le_card_of_injOn (fun y => y.1) (fun y hy => ?_)
    (Subtype.val_injective.injOn)).trans (card_neighbourList_le x.1)
  exact mem_neighbourList ((mem_neighborFinset _ _ _).1 hy)

/-! ## The treewidth -/

lemma Conn.symm {V : Type*} {G : SimpleGraph V} {K : Set V} {x y : V} (hx : x ∈ K)
    (h : Conn G K x y) : Conn G K y x := by
  induction h with
  | refl => exact .refl
  | @tail b c hb hbc ih =>
    have : b ∈ K := by
      cases hb with
      | refl => exact hx
      | tail _ h => exact h.2
    exact Relation.ReflTransGen.head ⟨hbc.1.symm, this⟩ ih

/-- The row `b` of the grid without its last node: the nodes `(a, b)` of level `0` and the midpoints
between `(a, b)` and `(a + 1, b)` for `a < n`. -/
def InRow (n b : ℕ) : RawVertex → Prop
  | node j a b' => j = 0 ∧ b' = b ∧ a < n
  | midU a b' => b' = b ∧ a < n
  | _ => False

/-- The column `a` of the grid without its last node. -/
def InCol (n a : ℕ) : RawVertex → Prop
  | node j a' b => j = 0 ∧ a' = a ∧ b < n
  | midV a' b => a' = a ∧ b < n
  | _ => False

section Bramble

variable {L n : ℕ}

/-- The node `(a, b)` of level `0`. -/
def gridNode (hn : 2 ^ L = n + 1) (a b : ℕ) (ha : a ≤ n) (hb : b ≤ n) : Vertex L :=
  ⟨node 0 a b, Nat.zero_le _, by rw [Nat.sub_zero]; omega, by rw [Nat.sub_zero]; omega⟩

lemma conn_row (hn : 2 ^ L = n + 1) {b : ℕ} (hb : b ≤ n) {K : Set (Vertex L)}
    (hK : ∀ x : Vertex L, InRow n b x.1 → x ∈ K) {a : ℕ} (ha : a < n) :
    Conn (layeredGraph L) K (gridNode hn 0 b (Nat.zero_le _) hb) (gridNode hn a b ha.le hb) := by
  induction a with
  | zero => exact .refl
  | succ a ih =>
    have hv : Valid L (midU a b) := ⟨by omega, by omega⟩
    refine ((ih (by omega)).tail (c := ⟨midU a b, hv⟩) ⟨Or.inr (.midU₁ _ _), ?_⟩).tail
      ⟨Or.inl (.midU₂ _ _), ?_⟩
    · exact hK _ ⟨rfl, by omega⟩
    · exact hK _ ⟨rfl, rfl, ha⟩

lemma conn_col (hn : 2 ^ L = n + 1) {a : ℕ} (ha : a ≤ n) {K : Set (Vertex L)}
    (hK : ∀ x : Vertex L, InCol n a x.1 → x ∈ K) {b : ℕ} (hb : b < n) :
    Conn (layeredGraph L) K (gridNode hn a 0 ha (Nat.zero_le _)) (gridNode hn a b ha hb.le) := by
  induction b with
  | zero => exact .refl
  | succ b ih =>
    have hv : Valid L (midV a b) := ⟨by omega, by omega⟩
    refine ((ih (by omega)).tail (c := ⟨midV a b, hv⟩) ⟨Or.inr (.midV₁ _ _), ?_⟩).tail
      ⟨Or.inl (.midV₂ _ _), ?_⟩
    · exact hK _ ⟨rfl, by omega⟩
    · exact hK _ ⟨rfl, rfl, hb⟩

/-- All vertices of a row can be reached from its first node. -/
lemma conn_row_all (hn : 2 ^ L = n + 1) {b : ℕ} (hb : b ≤ n) {K : Set (Vertex L)}
    (hK : ∀ x : Vertex L, InRow n b x.1 → x ∈ K) (x : Vertex L) (hx : InRow n b x.1) :
    Conn (layeredGraph L) K (gridNode hn 0 b (Nat.zero_le _) hb) x := by
  have hx' := hK x hx
  obtain ⟨⟨j, a, b'⟩ | ⟨j, a, b'⟩ | ⟨a, b'⟩ | ⟨a, b'⟩, hv⟩ := x
  · obtain ⟨rfl, rfl, ha⟩ := hx
    exact conn_row hn hb hK ha
  · exact hx.elim
  · obtain ⟨rfl, ha⟩ := hx
    exact (conn_row hn hb hK ha).tail ⟨Or.inr (.midU₁ _ _), hx'⟩
  · exact hx.elim

lemma conn_col_all (hn : 2 ^ L = n + 1) {a : ℕ} (ha : a ≤ n) {K : Set (Vertex L)}
    (hK : ∀ x : Vertex L, InCol n a x.1 → x ∈ K) (x : Vertex L) (hx : InCol n a x.1) :
    Conn (layeredGraph L) K (gridNode hn a 0 ha (Nat.zero_le _)) x := by
  have hx' := hK x hx
  obtain ⟨⟨j, a', b⟩ | ⟨j, a', b⟩ | ⟨a', b⟩ | ⟨a', b⟩, hv⟩ := x
  · obtain ⟨rfl, rfl, hb⟩ := hx
    exact conn_col hn ha hK hb
  · exact hx.elim
  · exact hx.elim
  · obtain ⟨rfl, hb⟩ := hx
    exact (conn_col hn ha hK hb).tail ⟨Or.inr (.midV₁ _ _), hx'⟩

/-- The sets of the bramble: the last row, the last column without its last node, and the crosses
of the other rows and columns. -/
def bramble (L n : ℕ) : Option (Option (Fin n × Fin n)) → Set (Vertex L)
  | none => {x | InRow n n x.1 ∨ x.1 = node 0 n n}
  | some none => {x | InCol n n x.1}
  | some (some p) => {x | InRow n p.2 x.1 ∨ InCol n p.1 x.1}

lemma bramble_connected (hn : 2 ^ L = n + 1) (h0 : 0 < n) (κ : Option (Option (Fin n × Fin n))) :
    ∃ u ∈ bramble L n κ, ∀ x ∈ bramble L n κ, Conn (layeredGraph L) (bramble L n κ) u x := by
  rcases κ with _ | _ | ⟨a, b⟩
  · have hK : ∀ x : Vertex L, InRow n n x.1 → x ∈ bramble L n none := fun x hx => Or.inl hx
    refine ⟨gridNode hn 0 n (Nat.zero_le _) le_rfl, Or.inl ⟨rfl, rfl, h0⟩, ?_⟩
    rintro x (hx | hx)
    · exact conn_row_all hn le_rfl hK x hx
    · have hv : Valid L (midU (n - 1) n) := ⟨by omega, by omega⟩
      have h1 : InRow n n (midU (n - 1) n) := ⟨rfl, by omega⟩
      refine (conn_row_all hn le_rfl hK ⟨_, hv⟩ h1).tail ⟨Or.inl ?_, Or.inr hx⟩
      rw [hx]
      have := Link.midU₂ (n - 1) n
      rwa [Nat.sub_add_cancel h0] at this
  · have hK : ∀ x : Vertex L, InCol n n x.1 → x ∈ bramble L n (some none) := fun x hx => hx
    exact ⟨gridNode hn n 0 le_rfl (Nat.zero_le _), ⟨rfl, rfl, h0⟩, conn_col_all hn le_rfl hK⟩
  · have hK : ∀ x : Vertex L, InRow n b x.1 → x ∈ bramble L n (some (some (a, b))) :=
      fun x hx => Or.inl hx
    have hK' : ∀ x : Vertex L, InCol n a x.1 → x ∈ bramble L n (some (some (a, b))) :=
      fun x hx => Or.inr hx
    have h1 := conn_row hn b.2.le hK a.2
    have h2 := conn_col hn a.2.le hK' b.2
    refine ⟨gridNode hn 0 b (Nat.zero_le _) b.2.le, Or.inl ⟨rfl, rfl, h0⟩, ?_⟩
    rintro x (hx | hx)
    · exact conn_row_all hn b.2.le hK x hx
    · exact (h1.trans (h2.symm (hK' (gridNode hn a 0 a.2.le (Nat.zero_le _)) ⟨rfl, rfl, h0⟩))).trans
        (conn_col_all hn a.2.le hK' x hx)

lemma bramble_touch (hn : 2 ^ L = n + 1) (h0 : 0 < n) (κ κ' : Option (Option (Fin n × Fin n))) :
    ∃ x ∈ bramble L n κ, ∃ y ∈ bramble L n κ', x = y ∨ (layeredGraph L).Adj x y := by
  have hself : ∀ κ, ∃ x ∈ bramble L n κ, ∃ y ∈ bramble L n κ,
      x = y ∨ (layeredGraph L).Adj x y := by
    intro κ
    obtain ⟨u, hu, -⟩ := bramble_connected hn h0 κ
    exact ⟨u, hu, u, hu, Or.inl rfl⟩
  have hswap : ∀ {κ κ'}, (∃ x ∈ bramble L n κ, ∃ y ∈ bramble L n κ',
      x = y ∨ (layeredGraph L).Adj x y) → ∃ x ∈ bramble L n κ', ∃ y ∈ bramble L n κ,
      x = y ∨ (layeredGraph L).Adj x y := by
    rintro κ κ' ⟨x, hx, y, hy, h⟩
    exact ⟨y, hy, x, hx, h.imp Eq.symm fun h => h.symm⟩
  have hup : ∀ a, (ha : a ≤ n) → ∃ hv : Valid L (midV a (n - 1)), InCol n a (midV a (n - 1)) ∧
      (layeredGraph L).Adj ⟨_, hv⟩ (gridNode hn a n ha le_rfl) := by
    intro a ha
    refine ⟨⟨by omega, by omega⟩, ⟨rfl, by omega⟩, Or.inl ?_⟩
    have := Link.midV₂ a (n - 1)
    rwa [Nat.sub_add_cancel h0] at this
  have h1 : ∃ x ∈ bramble L n none, ∃ y ∈ bramble L n (some none),
      x = y ∨ (layeredGraph L).Adj x y := by
    obtain ⟨hv, h1, h2⟩ := hup n le_rfl
    exact ⟨_, Or.inr rfl, ⟨_, hv⟩, h1, Or.inr h2.symm⟩
  have h2 : ∀ p, ∃ x ∈ bramble L n none, ∃ y ∈ bramble L n (some (some p)),
      x = y ∨ (layeredGraph L).Adj x y := by
    intro p
    obtain ⟨hv, h1, h2⟩ := hup p.1 p.1.2.le
    exact ⟨gridNode hn p.1 n p.1.2.le le_rfl, Or.inl ⟨rfl, rfl, p.1.2⟩, ⟨_, hv⟩, Or.inr h1,
      Or.inr h2.symm⟩
  have h3 : ∀ p, ∃ x ∈ bramble L n (some none), ∃ y ∈ bramble L n (some (some p)),
      x = y ∨ (layeredGraph L).Adj x y := by
    intro p
    have hp := p.2.2
    refine ⟨gridNode hn n p.2 le_rfl p.2.2.le, ⟨rfl, rfl, p.2.2⟩,
      ⟨midU (n - 1) p.2, by omega, by omega⟩, Or.inl ⟨rfl, by omega⟩, Or.inr (Or.inr ?_)⟩
    have := Link.midU₂ (n - 1) p.2
    rwa [Nat.sub_add_cancel h0] at this
  rcases κ with _ | _ | p <;> rcases κ' with _ | _ | p'
  · exact hself _
  · exact h1
  · exact h2 _
  · exact hswap h1
  · exact hself _
  · exact h3 _
  · exact hswap (h2 _)
  · exact hswap (h3 _)
  · exact ⟨gridNode hn p.1 p'.2 p.1.2.le p'.2.2.le, Or.inr ⟨rfl, rfl, p'.2.2⟩,
      gridNode hn p.1 p'.2 p.1.2.le p'.2.2.le,
      Or.inl ⟨rfl, rfl, p.1.2⟩, Or.inl rfl⟩

/-- The number of the row of a vertex; the last column without its last node gets a new number. -/
def rowIndex (n : ℕ) : RawVertex → ℕ
  | node _ a b => if a = n ∧ b < n then n + 1 else b
  | midU _ b => b
  | _ => n + 1

/-- The number of the column of a vertex; the last row gets a new number. -/
def colIndex (n : ℕ) : RawVertex → ℕ
  | node _ a b => if b = n then n + 1 else a
  | midV a _ => a
  | _ => n + 1

lemma rowIndex_of_inRow {b : ℕ} {r : RawVertex} (h : InRow n b r) : rowIndex n r = b := by
  cases r <;> simp only [InRow] at h <;> simp only [rowIndex]
  · rw [ite_eq_right (by omega)]; exact h.2.1
  · exact h.1

lemma colIndex_of_inCol {a : ℕ} {r : RawVertex} (h : InCol n a r) : colIndex n r = a := by
  cases r <;> simp only [InCol] at h <;> simp only [colIndex]
  · rw [ite_eq_right (by omega)]; exact h.2.1
  · exact h.1

lemma rowIndex_of_inCol {r : RawVertex} (h : InCol n n r) : rowIndex n r = n + 1 := by
  cases r <;> simp only [InCol] at h <;> simp only [rowIndex]
  rw [ite_eq_left (by omega)]

lemma colIndex_of_inRow {r : RawVertex} (h : InRow n n r) : colIndex n r = n + 1 := by
  cases r <;> simp only [InRow] at h <;> simp only [colIndex]
  rw [ite_eq_left (by omega)]

/-- A set that meets all sets of the bramble has at least `n + 2` elements. -/
lemma le_card_of_meets (B : Finset (Vertex L)) (hB : ∀ κ, ∃ x ∈ bramble L n κ, x ∈ B) :
    n + 2 ≤ B.card := by
  have key : ∀ g : RawVertex → ℕ, (∀ i < n + 2, ∃ x ∈ B, g x.1 = i) → n + 2 ≤ B.card := by
    intro g hg
    have : Finset.range (n + 2) ⊆ B.image fun x => g x.1 := by
      intro i hi
      obtain ⟨x, hx, h⟩ := hg i (Finset.mem_range.1 hi)
      exact Finset.mem_image.2 ⟨x, hx, h⟩
    simpa using (Finset.card_le_card this).trans Finset.card_image_le
  obtain ⟨t, ht, htB⟩ := hB none
  obtain ⟨r, hr, hrB⟩ := hB (some none)
  by_cases h : ∀ b < n, ∃ x ∈ B, InRow n b x.1
  · refine key (rowIndex n) fun i hi => ?_
    rcases (show i < n ∨ i = n ∨ i = n + 1 by omega) with hi | rfl | rfl
    · obtain ⟨x, hx, h⟩ := h i hi
      exact ⟨x, hx, rowIndex_of_inRow h⟩
    · refine ⟨t, htB, ?_⟩
      rcases ht with h | h
      · exact rowIndex_of_inRow h
      · rw [h]; simp [rowIndex]
    · exact ⟨r, hrB, rowIndex_of_inCol hr⟩
  · push Not at h
    obtain ⟨b, hb, h⟩ := h
    refine key (colIndex n) fun i hi => ?_
    rcases (show i < n ∨ i = n ∨ i = n + 1 by omega) with hi | rfl | rfl
    · obtain ⟨x, hx | hx, hxB⟩ := hB (some (some (⟨i, hi⟩, ⟨b, hb⟩)))
      · exact absurd hx (h x hxB)
      · exact ⟨x, hxB, colIndex_of_inCol hx⟩
    · exact ⟨r, hrB, colIndex_of_inCol hr⟩
    · refine ⟨t, htB, ?_⟩
      rcases ht with h | h
      · exact colIndex_of_inRow h
      · rw [h]; simp [colIndex]

end Bramble

/-- Every tree-decomposition of `G_L` has a bag with at least `2 ^ L + 1` vertices. The tree may be
infinite. -/
theorem exists_large_bag {L : ℕ} (hL : 1 ≤ L) {ι : Type*}
    (D : TreeDecomposition (layeredGraph L) ι) : ∃ i, 2 ^ L + 1 ≤ (D.bag i).card := by
  have h2 : 2 ^ 1 ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ L = n + 1 := ⟨2 ^ L - 1, by omega⟩
  have h0 : 0 < n := by omega
  obtain ⟨i, hi⟩ := D.exists_bag_touching (bramble L n) (bramble_connected hn h0)
    (bramble_touch hn h0)
  exact ⟨i, by rw [hn]; exact le_card_of_meets _ hi⟩

/-- Lemma 2 (3): the treewidth of `G_L` is at least `2 ^ L`. -/
theorem two_pow_le_treewidth {L : ℕ} (hL : 1 ≤ L) : 2 ^ L ≤ treewidth (layeredGraph L) := by
  obtain ⟨ι, _, D, hD⟩ := treewidth_le_iff.1 (le_refl (treewidth (layeredGraph L)))
  obtain ⟨i, hi⟩ := exists_large_bag hL D
  have := hD i
  omega

end NearestNeighbourProducts

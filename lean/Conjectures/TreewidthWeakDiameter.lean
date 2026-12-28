import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Basic.ENNReal.Real
import Mathlib.Data.Fintype.Lattice
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Two-colorings of graphs of bounded treewidth with quadratic weak diameter

This file formalizes `results/treewidth-weak-diameter/PROOF.md`. For `k ≥ 1`:

* `two_coloring_of_treewidth_le` (Theorem 1): every finite graph of treewidth at most `k` has a
  2-coloring in which any two vertices joined by a walk of one color are at distance at most
  `4 k ^ 2 + 3 k - 2` in the whole graph.
* `two_coloring_of_dominated` (Theorem 2): for finite graphs with a `k`-dominated tree-decomposition
  the same holds with `8 k ^ 2 + k - 1`.
* `weighted_two_coloring` (Theorem 3): in a finite graph of treewidth at most `k` whose edges have
  positive lengths there is, for every `r > 0`, a 2-coloring such that sequences of vertices of one
  color with steps of length at most `r` have ends at distance at most `(14 k ^ 2 + 13 k) r`.
* `two_coloring_of_treeDecomposition` (Remark 2): Theorem 1 for graphs that may be infinite.
* `lower_bound` (Remark 1): on the triangulated `k × k` grid, which has treewidth at most `k`, every
  2-coloring has a path of one color whose ends are at distance at least `k - 1`.

The proof follows the written one with four differences.

* The rooted forest is given by its ancestor order, and consequence (A) of (D1) is part of the
  definition `Rooted`.
* The integer labels of Theorems 1 and 2 and the real labels of Theorem 3 are treated together, over
  an ordered ring. The parameters are the cap `c` for a new label, the largest gap `g` and the
  modulus `m`. They are `1, 2, 2` for Theorems 1 and 2, and `3, 7, 4` for Theorem 3.
* Distances are cut off at a number above the claimed bound, so that they are finite.
* Theorem 3 is proved without subdividing edges. Its proof only uses edges between vertices at
  distance at most `r`, and this is enough for the estimates.
-/

namespace TreewidthWeakDiameter

open SimpleGraph Relation
open scoped Classical

/-! ## Rooted structures -/

/-- A rooted structure for `G` (Section 1 of the written proof). The forest is given by its ancestor
order: `u ≤ v` means that `u` is an ancestor of `v` or equal to `v`. The set `bag v` is
`B(v) = S(v) ∪ {v}`, so that `S(v)` is `(bag v).erase v`. The field `convex` is consequence (A) of
(D1), and `adj` is (D2). -/
structure Rooted {V : Type*} [PartialOrder V] (G : SimpleGraph V) (bag : V → Finset V) : Prop where
  self_mem : ∀ v, v ∈ bag v
  le_of_mem : ∀ {u v}, u ∈ bag v → u ≤ v
  chain : ∀ {a b c : V}, a ≤ c → b ≤ c → a ≤ b ∨ b ≤ a
  convex : ∀ {u v w}, u ∈ bag w → u ≤ v → v ≤ w → u ∈ bag v
  adj : ∀ {u v}, G.Adj u v → u ∈ bag v ∨ v ∈ bag u

/-! ## Closing gaps -/

section Gaps

variable {A : Type*} [CommRing A] [LinearOrder A] [IsStrictOrderedRing A]

/-- The properties of the map `φ` on a finite set `X` of labels: a difference is kept, or it
shrinks to a value that is still at least `c`; consecutive values differ by at most `g` afterwards;
residues modulo `m` are kept. -/
structure Compress (c g m : A) (X : Finset A) (φ : A → A) : Prop where
  lt : ∀ a ∈ X, ∀ b ∈ X, a < b → φ b - φ a = b - a ∨ (c ≤ φ b - φ a ∧ φ b - φ a ≤ b - a)
  gap : ∀ a ∈ X, (∃ b ∈ X, a < b) → ∃ b ∈ X, a < b ∧ φ b ≤ φ a + g
  mod : ∀ a ∈ X, ∃ n : ℤ, φ a = a + n * m

/-- If every single gap can be closed, then all gaps of a finite set can be closed. -/
lemma exists_compress {c g m : A} (hc : 0 < c)
    (h : ∀ x : A, 0 < x → ∃ y, (y = x ∨ (c ≤ y ∧ y ≤ x)) ∧ y ≤ g ∧ ∃ n : ℤ, y = x + n * m)
    (X : Finset A) : ∃ φ, Compress c g m X φ := by
  induction X using Finset.induction_on_max with
  | empty => exact ⟨id, by simp, by simp, by simp⟩
  | insert b X hb ih =>
    obtain ⟨φ, hφ⟩ := ih
    rcases X.eq_empty_or_nonempty with rfl | hX
    · refine ⟨id, ?_, ?_, ?_⟩
      · intro x _ y _ _; exact Or.inl rfl
      · intro x hx ⟨y, hy, hxy⟩
        simp only [insert_empty_eq, Finset.mem_singleton] at hx hy
        subst hx hy; exact absurd hxy (lt_irrefl _)
      · intro x _; exact ⟨0, by simp⟩
    · set p := X.max' hX with hp
      have hpX : p ∈ X := X.max'_mem hX
      obtain ⟨y, hy, hyg, n, hn⟩ := h (b - p) (sub_pos.2 (hb p hpX))
      have hbX : b ∉ X := fun hbX => lt_irrefl _ (hb b hbX)
      have e1 : ∀ x ∈ X, Function.update φ b (φ p + y) x = φ x := fun x hx =>
        Function.update_of_ne (fun h => hbX (by rwa [← h])) _ _
      have e2 : Function.update φ b (φ p + y) b = φ p + y := Function.update_self ..
      refine ⟨Function.update φ b (φ p + y), ?_, ?_, ?_⟩
      · intro x hx z hz hxz
        rcases Finset.mem_insert.1 hz with rfl | hz'
        · have hx' : x ∈ X := (Finset.mem_insert.1 hx).resolve_left hxz.ne
          rw [e1 x hx', e2]
          rcases (X.le_max' x hx').eq_or_lt with h' | h'
          · rw [← hp] at h'
            subst h'
            rw [add_sub_cancel_left]; exact hy
          · rw [← hp] at h'
            have hbp := hb p hpX
            rcases hφ.lt x hx' p hpX h' with h1 | ⟨h1, h2⟩ <;> rcases hy with h3 | ⟨h3, h4⟩
            · left; linear_combination h1 + h3
            all_goals right; constructor <;> linarith
        · have hx' : x ∈ X := by
            rcases Finset.mem_insert.1 hx with rfl | hx'
            · exact absurd (hb z hz') hxz.not_gt
            · exact hx'
          rw [e1 x hx', e1 z hz']; exact hφ.lt x hx' z hz' hxz
      · intro x hx ⟨z, hz, hxz⟩
        have hx' : x ∈ X := by
          rcases Finset.mem_insert.1 hx with rfl | hx'
          · rcases Finset.mem_insert.1 hz with rfl | hz'
            · exact absurd hxz (lt_irrefl _)
            · exact absurd (hb z hz') hxz.not_gt
          · exact hx'
        rw [e1 x hx']
        by_cases hq : ∃ z ∈ X, x < z
        · obtain ⟨w, hw, h1, h2⟩ := hφ.gap x hx' hq
          exact ⟨w, Finset.mem_insert_of_mem hw, h1, by rw [e1 w hw]; exact h2⟩
        · have : x = p := le_antisymm (X.le_max' x hx') (not_lt.1 fun h => hq ⟨p, hpX, h⟩)
          subst this
          exact ⟨b, Finset.mem_insert_self _ _, hb _ hx', by rw [e2]; linarith⟩
      · intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx'
        · obtain ⟨n', hn'⟩ := hφ.mod p hpX
          exact ⟨n + n', by rw [e2, hn, hn']; push_cast; ring⟩
        · rw [e1 x hx']; exact hφ.mod x hx'

/-- The relation between the difference `x` of two labels and the difference `y` after gaps have
been closed. -/
def Shrinks (c x y : A) : Prop := y = x ∨ (c ≤ y ∧ y ≤ x) ∨ (x ≤ y ∧ y ≤ -c)

lemma Shrinks.trans {c x y z : A} (hc : 0 < c) (h : Shrinks c x y) (h' : Shrinks c y z) :
    Shrinks c x z := by
  rcases h with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h'
  all_goals rcases h' with rfl | ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · exact Or.inr (Or.inl ⟨h3, h4.trans h2⟩)
  · linarith
  · exact Or.inr (Or.inr ⟨h1, h2⟩)
  · linarith
  · exact Or.inr (Or.inr ⟨h1.trans h3, h4⟩)

/-- Statement (3) of the written proof: small differences are not changed. -/
lemma Shrinks.eq_iff {c x y s : A} (h : Shrinks c x y) (h1 : s < c) (h2 : -c < s) :
    x = s ↔ y = s := by
  rcases h with rfl | ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rfl
  all_goals constructor <;> intro h5 <;> subst h5 <;> linarith

lemma Compress.shrinks {c g m : A} {X : Finset A} {φ : A → A} (h : Compress c g m X φ) {a b : A}
    (ha : a ∈ X) (hb : b ∈ X) : Shrinks c (a - b) (φ a - φ b) := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · rcases h.lt a ha b hb hab with h1 | ⟨h1, h2⟩
    · left; linear_combination -h1
    · right; right; constructor <;> linarith
  · left; simp
  · rcases h.lt b hb a ha hab with h1 | h1
    · left; exact h1
    · right; left; exact h1

/-- If `S` splits into at most `n` classes on each of which `f` varies by at most `e`, and every
value of `f` that is not the largest is followed by one at most `g` larger, then the values of `f`
span at most `n * e + (n - 1) * g`. -/
lemma span_le {V ι : Type*} {e g : A} (he : 0 ≤ e) (hg : 0 ≤ g) (f : V → A) (cls : V → ι) (n : ℕ)
    (S : Finset V) (hcls : (S.image cls).card ≤ n)
    (hf : ∀ x ∈ S, ∀ y ∈ S, cls x = cls y → f x - f y ≤ e)
    (hgap : ∀ x ∈ S, (∃ y ∈ S, f x < f y) → ∃ y ∈ S, f x < f y ∧ f y ≤ f x + g)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) : f x - f y + g ≤ n * (e + g) := by
  induction n generalizing S x y with
  | zero =>
    have := Finset.card_eq_zero.1 (Nat.le_zero.1 hcls)
    rw [Finset.image_eq_empty] at this
    subst this; simp at hx
  | succ n ih =>
    have hn : (0 : A) ≤ n * (e + g) := mul_nonneg (Nat.cast_nonneg _) (add_nonneg he hg)
    push_cast
    obtain ⟨a, ha, hmin⟩ := S.exists_min_image f ⟨x, hx⟩
    have hay := hmin y hy
    by_cases hxa : f x ≤ f a + e
    · linarith
    · -- the largest value that is at most `f a + e`
      obtain ⟨a', ha', hmax⟩ := (S.filter fun z => f z ≤ f a + e).exists_max_image f
        ⟨a, by simp [ha, he]⟩
      rw [Finset.mem_filter] at ha'
      obtain ⟨b, hb, h1, h2⟩ := hgap a' ha'.1 ⟨x, hx, by linarith⟩
      have hb' : f a + e < f b := by
        by_contra hcon
        exact absurd (hmax b (Finset.mem_filter.2 ⟨hb, not_lt.1 hcon⟩)) (not_le.2 h1)
      have key := ih (S.filter fun z => f a + e < f z) ?_ ?_ ?_
        (Finset.mem_filter.2 ⟨hx, not_le.1 hxa⟩) (Finset.mem_filter.2 ⟨hb, hb'⟩)
      · linarith
      · have hss : (S.filter fun z => f a + e < f z).image cls ⊆ (S.image cls).erase (cls a) := by
          intro i hi
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hi
          rw [Finset.mem_filter] at hz
          refine Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_image_of_mem _ hz.1⟩
          linarith [hf z hz.1 a ha h]
        have := Finset.card_le_card hss
        rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem _ ha)] at this
        omega
      · intro z hz w hw
        exact hf z (Finset.mem_filter.1 hz).1 w (Finset.mem_filter.1 hw).1
      · intro z hz ⟨w, hw, hzw⟩
        rw [Finset.mem_filter] at hz hw
        obtain ⟨u, hu, h3, h4⟩ := hgap z hz.1 ⟨w, hw.1, hzw⟩
        exact ⟨u, Finset.mem_filter.2 ⟨hu, hz.2.trans h3⟩, h3, h4⟩

end Gaps

/-! ## Labels -/

section Labels

variable {A : Type*} [CommRing A] [LinearOrder A] [IsStrictOrderedRing A]
variable {V : Type*} [PartialOrder V]

/-- The rule for the labels `f` on `bag v`, given the labels `prev p` on `bag p` for the vertices
`p` above `v`. Nothing is required if `S(v)` is empty. Otherwise `p` is the parent of `v`, the old
labels are those at `p` with gaps closed, and the label of `v` is the smaller one of `M_v + c` and
the minimum of `f u + d u v`. -/
structure Next (d : V → V → A) (c g m : A) (bag : V → Finset V) (v : V) (prev : V → V → A)
    (f : V → A) : Prop where
  step : ((bag v).erase v).Nonempty → ∃ p < v, (∀ q < v, q ≤ p) ∧
    ∃ φ, Compress c g m (((bag v).erase v).image (prev p)) φ ∧
      ∀ u ∈ (bag v).erase v, f u = φ (prev p u)
  le_dist : ∀ u ∈ (bag v).erase v, f v ≤ f u + d u v
  le_cap : ((bag v).erase v).Nonempty → ∃ u ∈ (bag v).erase v, f v ≤ f u + c
  cases : ((bag v).erase v).Nonempty →
    (∃ u ∈ (bag v).erase v, f v = f u + d u v) ∨ ∀ u ∈ (bag v).erase v, f u + c ≤ f v

/-- A family of labels `ℓ v` on `bag v` that follows the rule at every vertex. -/
def Labels (d : V → V → A) (c g m : A) (bag : V → Finset V) (ℓ : V → V → A) : Prop :=
  ∀ v, Next d c g m bag v ℓ (ℓ v)

variable {G : SimpleGraph V} {bag : V → Finset V} {d : V → V → A} {c g m : A} {ℓ : V → V → A}

lemma exists_parent [Finite V] (hR : Rooted G bag) {u v : V} (h : u < v) :
    ∃ p < v, ∀ q < v, q ≤ p := by
  obtain ⟨p, hp⟩ := (Set.toFinite {q | q < v}).exists_maximal ⟨u, h⟩
  refine ⟨p, hp.1, fun q hq => ?_⟩
  rcases hR.chain hq.le (show p < v from hp.1).le with h1 | h1
  · exact h1
  · exact hp.2 hq h1

lemma lt_of_mem_erase (hR : Rooted G bag) {u v : V} (h : u ∈ (bag v).erase v) : u < v :=
  (hR.le_of_mem (Finset.mem_of_mem_erase h)).lt_of_ne (Finset.ne_of_mem_erase h)

lemma exists_next [Finite V] (hR : Rooted G bag) (hc : 0 < c)
    (h : ∀ x : A, 0 < x → ∃ y, (y = x ∨ (c ≤ y ∧ y ≤ x)) ∧ y ≤ g ∧ ∃ n : ℤ, y = x + n * m)
    (v : V) (prev : V → V → A) : ∃ f, Next d c g m bag v prev f := by
  by_cases hS : ((bag v).erase v).Nonempty
  · obtain ⟨u, hu⟩ := hS
    obtain ⟨p, hpv, hp⟩ := exists_parent hR (lt_of_mem_erase hR hu)
    obtain ⟨φ, hφ⟩ := exists_compress hc h (((bag v).erase v).image (prev p))
    obtain ⟨a, ha, hmax⟩ := ((bag v).erase v).exists_max_image (fun u => φ (prev p u)) ⟨u, hu⟩
    obtain ⟨b, hb, hmin⟩ :=
      ((bag v).erase v).exists_min_image (fun u => φ (prev p u) + d u v) ⟨u, hu⟩
    have e : ∀ z x, z ∈ (bag v).erase v →
        Function.update (fun u => φ (prev p u)) v x z = φ (prev p z) := fun z x hz =>
      Function.update_of_ne (Finset.ne_of_mem_erase hz) _ _
    refine ⟨Function.update (fun u => φ (prev p u)) v
      (min (φ (prev p a) + c) (φ (prev p b) + d b v)),
      ⟨fun _ => ⟨p, hpv, hp, φ, hφ, ?_⟩, ?_, ?_, ?_⟩⟩
    · intro z hz; exact e z _ hz
    · intro z hz
      rw [e z _ hz, Function.update_self]
      exact (min_le_right _ _).trans (hmin z hz)
    · intro _
      exact ⟨a, ha, by rw [e a _ ha, Function.update_self]; exact min_le_left _ _⟩
    · intro _
      rcases le_total (φ (prev p a) + c) (φ (prev p b) + d b v) with h1 | h1
      · right
        intro z hz
        rw [e z _ hz, Function.update_self, min_eq_left h1]
        linarith [hmax z hz]
      · left
        exact ⟨b, hb, by rw [e b _ hb, Function.update_self, min_eq_right h1]⟩
  · exact ⟨0, fun h => absurd h hS, fun u hu => absurd ⟨u, hu⟩ hS, fun h => absurd h hS,
      fun h => absurd h hS⟩

/-- Labels exist. -/
lemma exists_labels [Finite V] (hR : Rooted G bag) (hc : 0 < c)
    (h : ∀ x : A, 0 < x → ∃ y, (y = x ∨ (c ≤ y ∧ y ≤ x)) ∧ y ≤ g ∧ ∃ n : ℤ, y = x + n * m) :
    ∃ ℓ, Labels d c g m bag ℓ := by
  choose f hf using exists_next (d := d) hR hc h
  let ℓ : V → V → A := (wellFounded_lt (α := V)).fix
    fun v ih => f v fun p => if hp : p < v then ih p hp else 0
  have hℓ : ∀ v, ℓ v = f v fun p => if p < v then ℓ p else 0 := by
    intro v
    change (wellFounded_lt (α := V)).fix _ v = _
    rw [WellFounded.fix_eq]
    simp only [dite_eq_ite]
    rfl
  refine ⟨ℓ, fun v => ?_⟩
  have := hf v fun p => if p < v then ℓ p else 0
  rw [← hℓ v] at this
  refine ⟨fun hS => ?_, this.le_dist, this.le_cap, this.cases⟩
  obtain ⟨p, hp, h1, h2⟩ := this.step hS
  exact ⟨p, hp, h1, by simpa only [ite_eq_left hp] using h2⟩

/-- Closing gaps keeps the order and the small differences, along any descending path. -/
lemma Labels.shrinks [Finite V] (hR : Rooted G bag) (hc : 0 < c) (hℓ : Labels d c g m bag ℓ)
    {w w' u u' : V} (hw : w ≤ w') (hu : u ∈ bag w) (hu' : u' ∈ bag w) (h1 : u ∈ bag w')
    (h1' : u' ∈ bag w') : Shrinks c (ℓ w u - ℓ w u') (ℓ w' u - ℓ w' u') := by
  induction w' using (wellFounded_lt (α := V)).induction with
  | _ w' ih =>
  rcases hw.eq_or_lt with rfl | hlt
  · exact Or.inl rfl
  · have hS : ∀ z, z ∈ bag w → z ∈ bag w' → z ∈ (bag w').erase w' := fun z hz hz' =>
      Finset.mem_erase.2 ⟨((hR.le_of_mem hz).trans_lt hlt).ne, hz'⟩
    obtain ⟨p, hp, hpar, φ, hφ, hval⟩ := (hℓ w').step ⟨u, hS u hu h1⟩
    have hwp := hpar w hlt
    have hmem : ∀ z, z ∈ bag w → z ∈ bag w' → z ∈ bag p := fun z hz hz' =>
      hR.convex hz' ((hR.le_of_mem hz).trans hwp) hp.le
    refine (ih p hp hwp (hmem u hu h1) (hmem u' hu' h1')).trans hc ?_
    rw [hval u (hS u hu h1), hval u' (hS u' hu' h1')]
    exact hφ.shrinks (Finset.mem_image_of_mem _ (hS u hu h1))
      (Finset.mem_image_of_mem _ (hS u' hu' h1'))

omit [IsStrictOrderedRing A] in
/-- The residue of the label of `u` modulo `m` does not change. -/
lemma Labels.mod [Finite V] (hR : Rooted G bag) (hℓ : Labels d c g m bag ℓ) {u w : V}
    (hu : u ∈ bag w) : ∃ n : ℤ, ℓ w u = ℓ u u + n * m := by
  induction w using (wellFounded_lt (α := V)).induction with
  | _ w ih =>
  rcases (hR.le_of_mem hu).eq_or_lt with rfl | hlt
  · exact ⟨0, by simp⟩
  · have hS : u ∈ (bag w).erase w := Finset.mem_erase.2 ⟨hlt.ne, hu⟩
    obtain ⟨p, hp, hpar, φ, hφ, hval⟩ := (hℓ w).step ⟨u, hS⟩
    obtain ⟨n, hn⟩ := ih p hp (hR.convex hu (hpar u hlt) hp.le)
    obtain ⟨n', hn'⟩ := hφ.mod _ (Finset.mem_image_of_mem _ hS)
    exact ⟨n + n', by rw [hval u hS, hn', hn]; push_cast; ring⟩

/-- Lemma 2(a): labels in a bag differ by at most the distance. -/
lemma Labels.le_dist [Finite V] (hR : Rooted G bag) (hc : 0 < c) (hℓ : Labels d c g m bag ℓ)
    (d0 : ∀ x, d x x = 0) (ds : ∀ x y, d x y = d y x) (dt : ∀ x y z, d x z ≤ d x y + d y z)
    (v : V) : ∀ u ∈ bag v, ∀ u' ∈ bag v, ℓ v u - ℓ v u' ≤ d u u' := by
  have dn : ∀ x y, 0 ≤ d x y := fun x y => by
    have := dt x y x; rw [d0, ds y x] at this; linarith
  induction v using (wellFounded_lt (α := V)).induction with
  | _ v ih =>
  have old : ∀ u ∈ (bag v).erase v, ∀ u' ∈ (bag v).erase v, ℓ v u - ℓ v u' ≤ d u u' := by
    intro u hu u' hu'
    obtain ⟨p, hp, hpar, φ, hφ, hval⟩ := (hℓ v).step ⟨u, hu⟩
    have hmem : ∀ z ∈ (bag v).erase v, z ∈ bag p := fun z hz =>
      hR.convex (Finset.mem_of_mem_erase hz) (hpar z (lt_of_mem_erase hR hz)) hp.le
    have h1 := ih p hp u (hmem u hu) u' (hmem u' hu')
    have h2 := hφ.shrinks (Finset.mem_image_of_mem (ℓ p) hu) (Finset.mem_image_of_mem (ℓ p) hu')
    rw [hval u hu, hval u' hu']
    rcases h2 with h2 | ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith [dn u u']
  intro u hu u' hu'
  by_cases h1 : u = v <;> by_cases h2 : u' = v
  · subst h1; subst h2; simp [d0]
  · subst h1
    have := (hℓ u).le_dist u' (Finset.mem_erase.2 ⟨h2, hu'⟩)
    rw [ds]; linarith
  · subst h2
    have hS : u ∈ (bag u').erase u' := Finset.mem_erase.2 ⟨h1, hu⟩
    rcases (hℓ u').cases ⟨u, hS⟩ with ⟨z, hz, h3⟩ | h3
    · linarith [old u hS z hz, dt u u' z, ds z u']
    · linarith [h3 u hS, dn u u']
  · exact old u (Finset.mem_erase.2 ⟨h1, hu⟩) u' (Finset.mem_erase.2 ⟨h2, hu'⟩)

end Labels

/-! ## Connected sets -/

section Conn

variable {V : Type*}

/-- `x` and `y` are joined by a path of `G` inside `K` (or equal). -/
def Conn (G : SimpleGraph V) (K : Set V) : V → V → Prop :=
  ReflTransGen fun x y => G.Adj x y ∧ x ∈ K ∧ y ∈ K

variable {G : SimpleGraph V} {K : Set V}

lemma Conn.symm {x y : V} (h : Conn G K x y) : Conn G K y x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ReflTransGen.head ⟨h.1.symm, h.2.2, h.2.1⟩ ih

lemma Conn.trans {x y z : V} (h : Conn G K x y) (h' : Conn G K y z) : Conn G K x z :=
  ReflTransGen.trans h h'

lemma Conn.mono {K' : Set V} (hK : K ⊆ K') {x y : V} (h : Conn G K x y) : Conn G K' x y := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ReflTransGen.tail ih ⟨h.1, hK h.2.1, hK h.2.2⟩

lemma Conn.mem {x y : V} (h : Conn G K x y) (hx : x ∈ K) : y ∈ K := by
  cases h with
  | refl => exact hx
  | tail _ h => exact h.2.2

/-- A component is connected within itself. -/
lemma Conn.self {x y : V} (h : Conn G K x y) : Conn G {z | Conn G K x z} x y := by
  induction h with
  | refl => exact .refl
  | tail h h' ih => exact ih.tail ⟨h'.1, h, ReflTransGen.tail h h'⟩

/-- The first step out of `P` on the way from a vertex in `P` to one outside. -/
lemma Conn.exit {P : Set V} {a b : V} (h : Conn G K a b) (ha : a ∈ P) (hb : b ∉ P) :
    ∃ z q, Conn G (K ∩ P) a z ∧ z ∈ P ∧ q ∉ P ∧ G.Adj z q ∧ z ∈ K ∧ q ∈ K := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact absurd ha hb
  | @head a e h h' ih =>
    by_cases he : e ∈ P
    · obtain ⟨z, q, h1, h2⟩ := ih he
      exact ⟨z, q, ReflTransGen.head ⟨h.1, ⟨h.2.1, ha⟩, ⟨h.2.2, he⟩⟩ h1, h2⟩
    · exact ⟨a, e, .refl, ha, he, h⟩

/-- Consequence (B): a connected set has a top. -/
lemma exists_top [PartialOrder V] [Finite V] {bag : V → Finset V} (hR : Rooted G bag)
    (hne : K.Nonempty) (hK : ∀ x ∈ K, ∀ y ∈ K, Conn G K x y) : ∃ t ∈ K, ∀ x ∈ K, t ≤ x := by
  obtain ⟨t, ht⟩ := K.toFinite.exists_minimal hne
  refine ⟨t, ht.1, fun x hx => ?_⟩
  have := hK t ht.1 x hx
  clear hx
  induction this with
  | refl => exact le_rfl
  | @tail y z _ h ih =>
    rcases hR.adj h.1 with h1 | h1
    · exact ih.trans (hR.le_of_mem h1)
    · rcases hR.chain ih (hR.le_of_mem h1) with h2 | h2
      · exact h2
      · exact ht.2 h.2.2 h2

end Conn

/-! ## Monochromatic pieces -/

section Pieces

variable {A : Type*} [CommRing A] [LinearOrder A] [IsStrictOrderedRing A]
variable {V : Type*} [PartialOrder V] [Finite V]
variable {G : SimpleGraph V} {bag : V → Finset V} {d : V → V → A} {c g m : A} {ℓ : V → V → A}
variable {F : Set V} {lam : V → A} {lo : A}

/-- The step of Lemmas 3 and 3′ for a vertex `u` of `F`. If a vertex `p` of `F` above `u` has a
neighbour in the component of `u` in the part of `F` below `u`, then `ℓ u - lam` has the same value
at `p` and at `u`. -/
lemma agree_of_adj (hR : Rooted G bag) (hc : 0 < c) (hℓ : Labels d c g m bag ℓ)
    (hlam : ∀ x ∈ F, lo ≤ lam x ∧ lam x < lo + c)
    (hbase : ∀ p ∈ F, ∀ u ∈ F, G.Adj p u → p ∈ bag u → ℓ u p - ℓ u u = lam p - lam u)
    (u : V) (hu : u ∈ F) : ∀ p ∈ F, p < u → ∀ y, y ∈ F → u ≤ y → Conn G (F ∩ Set.Ici u) y u →
      G.Adj p y → p ∈ bag u ∧ ℓ u p - ℓ u u = lam p - lam u := by
  induction u using (wellFounded_gt (α := V)).induction with
  | _ u ih =>
  intro p hp hpu y hy huy hconn hadj
  have hmem : ∀ p y, p < u → u ≤ y → G.Adj p y → p ∈ bag y := fun p y hpu huy hadj =>
    (hR.adj hadj).resolve_right fun h => absurd (hR.le_of_mem h) (hpu.trans_le huy).not_ge
  have hpy := hmem p y hpu huy hadj
  have hpB := hR.convex hpy hpu.le huy
  refine ⟨hpB, ?_⟩
  rcases huy.eq_or_lt with rfl | huy'
  · exact hbase p hp u hu hadj hpB
  obtain ⟨z, q, h1, hz, hq, hzq, hzF, hqF⟩ := hconn.exit (P := Set.Ioi u) huy' (lt_irrefl u)
  have hqu : q = u := by
    rcases (show u ≤ q from hqF.2).eq_or_lt with h | h
    · exact h.symm
    · exact absurd h hq
  subst hqu
  -- the component of `y` strictly below `u`
  set K : Set V := {x | Conn G (F ∩ Set.Ioi q) y x}
  have hK1 : K ⊆ F ∩ Set.Ioi q := fun x hx => Conn.mem hx ⟨hy, huy'⟩
  have hKy : ∀ x ∈ K, Conn G K y x := fun x hx => Conn.self hx
  have hKsub : F ∩ Set.Ici q ∩ Set.Ioi q ⊆ F ∩ Set.Ioi q := fun x hx => ⟨hx.1.1, hx.2⟩
  have hzK : z ∈ K := h1.mono hKsub
  obtain ⟨u', hu', htop⟩ := exists_top hR (K := K) ⟨y, .refl⟩
    fun x hx x' hx' => (hKy x hx).symm.trans (hKy x' hx')
  have hsub : K ⊆ F ∩ Set.Ici u' := fun x hx => ⟨(hK1 hx).1, htop x hx⟩
  have hconn' : ∀ x ∈ K, Conn G (F ∩ Set.Ici u') x u' := fun x hx =>
    ((hKy x hx).symm.trans (hKy u' hu')).mono hsub
  have hlt : q < u' := (hK1 hu').2
  obtain ⟨m1, e1⟩ := ih u' hlt (hK1 hu').1 p hp (hpu.trans hlt) y hy (htop y .refl)
    (hconn' y .refl) hadj
  obtain ⟨m2, e2⟩ := ih u' hlt (hK1 hu').1 q hu hlt z hzF.1 (htop z hzK) (hconn' z hzK) hzq.symm
  have hs := hℓ.shrinks hR hc hlt.le hpB (hR.self_mem q) m1 m2
  have := hlam p hp
  have := hlam q hu
  exact (hs.eq_iff (s := lam p - lam q) (by linarith) (by linarith)).2
    (by linear_combination e1 - e2)

/-- Statement (2): `F` meets `S(w)` for every `w` strictly below the top of `F` and above a vertex
of `F`. If `w` is itself in `F`, then some vertex of `F` in `S(w)` agrees with `w`. -/
lemma exists_mem_erase (hR : Rooted G bag) (hc : 0 < c) (hℓ : Labels d c g m bag ℓ)
    (hF : ∀ x ∈ F, ∀ y ∈ F, Conn G F x y)
    (hlam : ∀ x ∈ F, lo ≤ lam x ∧ lam x < lo + c)
    (hbase : ∀ p ∈ F, ∀ u ∈ F, G.Adj p u → p ∈ bag u → ℓ u p - ℓ u u = lam p - lam u)
    {t w f : V} (ht : t ∈ F) (hf : f ∈ F) (htw : t < w) (hwf : w ≤ f) :
    ∃ q ∈ F, q ∈ (bag w).erase w ∧ (f = w → ℓ w q - ℓ w w = lam q - lam w) := by
  obtain ⟨z, q, h1, hz, hq, hzq, hzF, hqF⟩ :=
    (hF f hf t ht).exit (P := Set.Ici w) hwf (not_le_of_gt htw)
  have hqz : q ∈ bag z := (hR.adj hzq).resolve_left fun h =>
    hq ((show w ≤ z from hz).trans (hR.le_of_mem h))
  have hqw : q < w := by
    rcases hR.chain (hR.le_of_mem hqz) hz with h | h
    · exact h.lt_of_ne fun h' => hq (h' ▸ le_rfl)
    · exact absurd h hq
  refine ⟨q, hqF, Finset.mem_erase.2 ⟨hqw.ne, hR.convex hqz hqw.le hz⟩, ?_⟩
  rintro rfl
  exact (agree_of_adj hR hc hℓ hlam hbase f hf q hqF hqw z hzF hz h1.symm hzq.symm).2

/-- Lemmas 3 and 3′: `ℓ w - lam` is constant on `F ∩ bag w`. -/
lemma label_sub_const (hR : Rooted G bag) (hc : 0 < c) (hℓ : Labels d c g m bag ℓ)
    (hF : ∀ x ∈ F, ∀ y ∈ F, Conn G F x y)
    (hlam : ∀ x ∈ F, lo ≤ lam x ∧ lam x < lo + c)
    (hbase : ∀ p ∈ F, ∀ u ∈ F, G.Adj p u → p ∈ bag u → ℓ u p - ℓ u u = lam p - lam u)
    {t : V} (ht : t ∈ F) (htop : ∀ x ∈ F, t ≤ x) (w : V) (htw : t ≤ w) :
    ∀ p ∈ F, p ∈ bag w → ∀ q ∈ F, q ∈ bag w → ℓ w p - ℓ w q = lam p - lam q := by
  induction w using (wellFounded_lt (α := V)).induction with
  | _ w ih =>
  rcases htw.eq_or_lt with rfl | hlt
  · intro p hp hpt q hq hqt
    rw [le_antisymm (hR.le_of_mem hpt) (htop p hp), le_antisymm (hR.le_of_mem hqt) (htop q hq)]
    simp
  · have old : ∀ p ∈ F, p ∈ (bag w).erase w → ∀ q ∈ F, q ∈ (bag w).erase w →
        ℓ w p - ℓ w q = lam p - lam q := by
      intro p hp hpw q hq hqw
      obtain ⟨r, hr, hpar, -⟩ := (hℓ w).step ⟨p, hpw⟩
      have hm : ∀ z ∈ (bag w).erase w, z ∈ bag r := fun z hz =>
        hR.convex (Finset.mem_of_mem_erase hz) (hpar z (lt_of_mem_erase hR hz)) hr.le
      have h1 := ih r hr (hpar t hlt) p hp (hm p hpw) q hq (hm q hqw)
      have hs := hℓ.shrinks hR hc hr.le (hm p hpw) (hm q hqw) (Finset.mem_of_mem_erase hpw)
        (Finset.mem_of_mem_erase hqw)
      have := hlam p hp
      have := hlam q hq
      exact (hs.eq_iff (by linarith) (by linarith)).1 h1
    have new : w ∈ F → ∀ q ∈ F, q ∈ (bag w).erase w → ℓ w q - ℓ w w = lam q - lam w := by
      intro hw q hq hqw
      obtain ⟨q', hq', hq'w, h⟩ := exists_mem_erase hR hc hℓ hF hlam hbase ht hw hlt le_rfl
      linear_combination old q hq hqw q' hq' hq'w + h rfl
    intro p hp hpw q hq hqw
    by_cases h1 : p = w <;> by_cases h2 : q = w
    · subst h1; subst h2; simp
    · subst h1
      linear_combination -(new hp q hq (Finset.mem_erase.2 ⟨h2, hqw⟩))
    · subst h2
      exact new hq p hp (Finset.mem_erase.2 ⟨h1, hpw⟩)
    · exact old p hp (Finset.mem_erase.2 ⟨h1, hpw⟩) q hq (Finset.mem_erase.2 ⟨h2, hqw⟩)

/-- Lemmas 4 and 4′. Here `ℓ w g' - lam g' + lo + c` is the number `U_w` of the written proof. -/
lemma exists_near_top (hR : Rooted G bag) (hc : 0 < c) (hℓ : Labels d c g m bag ℓ)
    (d0 : ∀ x, d x x = 0) (ds : ∀ x y, d x y = d y x) (dt : ∀ x y z, d x z ≤ d x y + d y z)
    (hF : ∀ x ∈ F, ∀ y ∈ F, Conn G F x y)
    (hlam : ∀ x ∈ F, lo ≤ lam x ∧ lam x < lo + c)
    (hbase : ∀ p ∈ F, ∀ u ∈ F, G.Adj p u → p ∈ bag u → ℓ u p - ℓ u u = lam p - lam u)
    {t f : V} (ht : t ∈ F) (htop : ∀ x ∈ F, t ≤ x) (hf : f ∈ F) {R : A}
    (hRt : ∀ b ∈ bag t, ℓ t t - lam t + lo + c - ℓ t b ≤ R) (w : V) (htw : t ≤ w) (hwf : w ≤ f) :
    ∀ g' ∈ F, g' ∈ bag w → ∀ y ∈ bag w, ℓ w y < ℓ w g' - lam g' + lo + c →
      ∃ b ∈ bag t, d b y ≤ R - (ℓ w g' - lam g' + lo + c - ℓ w y) := by
  have hconst := label_sub_const hR hc hℓ hF hlam hbase ht htop
  induction w using (wellFounded_lt (α := V)).induction with
  | _ w ih =>
  rcases htw.eq_or_lt with rfl | hlt
  · intro g' hg' hg't y hy _
    refine ⟨y, hy, ?_⟩
    rw [d0]
    linarith [hRt y hy, hconst t le_rfl g' hg' hg't t ht (hR.self_mem t)]
  · obtain ⟨g₀, hg₀, hg₀w, -⟩ := exists_mem_erase hR hc hℓ hF hlam hbase ht hf hlt hwf
    have hg₀b := Finset.mem_of_mem_erase hg₀w
    -- it is enough to argue with one vertex of `F` in `S(w)`
    suffices H : ∀ y ∈ bag w, ℓ w y < ℓ w g₀ - lam g₀ + lo + c →
        ∃ b ∈ bag t, d b y ≤ R - (ℓ w g₀ - lam g₀ + lo + c - ℓ w y) by
      intro g' hg' hg'w y hy hlt'
      have e := hconst w htw g' hg' hg'w g₀ hg₀ hg₀b
      obtain ⟨b, hb, h⟩ := H y hy (by linarith)
      exact ⟨b, hb, by linarith⟩
    have old : ∀ y ∈ (bag w).erase w, ℓ w y < ℓ w g₀ - lam g₀ + lo + c →
        ∃ b ∈ bag t, d b y ≤ R - (ℓ w g₀ - lam g₀ + lo + c - ℓ w y) := by
      intro y hy hylt
      obtain ⟨r, hr, hpar, -⟩ := (hℓ w).step ⟨y, hy⟩
      have hm : ∀ z ∈ (bag w).erase w, z ∈ bag r := fun z hz =>
        hR.convex (Finset.mem_of_mem_erase hz) (hpar z (lt_of_mem_erase hR hz)) hr.le
      have hle : ℓ r y - ℓ r g₀ ≤ ℓ w y - ℓ w g₀ := by
        have := hlam g₀ hg₀
        rcases hℓ.shrinks hR hc hr.le (hm y hy) (hm g₀ hg₀w) (Finset.mem_of_mem_erase hy) hg₀b with
          h | ⟨h, _⟩ | ⟨h, _⟩
        · exact h.ge
        · linarith
        · exact h
      obtain ⟨b, hb, h⟩ := ih r hr (hpar t hlt) (hr.le.trans hwf) g₀ hg₀ (hm g₀ hg₀w) y (hm y hy)
        (by linarith)
      exact ⟨b, hb, by linarith⟩
    intro y hy hylt
    by_cases hyw : y = w
    · subst hyw
      rcases (hℓ y).cases ⟨g₀, hg₀w⟩ with ⟨u, hu, h⟩ | h
      · by_cases hu' : ℓ y u < ℓ y g₀ - lam g₀ + lo + c
        · obtain ⟨b, hb, h'⟩ := old u hu hu'
          exact ⟨b, hb, by linarith [dt b u y]⟩
        · linarith [d0 u, dt u y u, ds y u]
      · linarith [h g₀ hg₀w, hlam g₀ hg₀]
    · exact old y (Finset.mem_erase.2 ⟨hyw, hy⟩) hylt

/-- Every vertex of `F` is close to the bag at the top `t` of `F`. The number `s` bounds the span of
the labels `ℓ t` on `S(t)`. -/
lemma exists_near (hR : Rooted G bag) (hc : 0 < c) (hℓ : Labels d c g m bag ℓ)
    (d0 : ∀ x, d x x = 0) (ds : ∀ x y, d x y = d y x) (dt : ∀ x y z, d x z ≤ d x y + d y z)
    (hF : ∀ x ∈ F, ∀ y ∈ F, Conn G F x y)
    (hlam : ∀ x ∈ F, lo ≤ lam x ∧ lam x < lo + c)
    (hbase : ∀ p ∈ F, ∀ u ∈ F, G.Adj p u → p ∈ bag u → ℓ u p - ℓ u u = lam p - lam u)
    {t : V} (ht : t ∈ F) (htop : ∀ x ∈ F, t ≤ x) {s : A} (hs : 0 ≤ s)
    (hspan : ∀ u ∈ (bag t).erase t, ∀ b ∈ (bag t).erase t, ℓ t u - ℓ t b ≤ s) {f : V}
    (hf : f ∈ F) : ∃ b ∈ bag t, d b f ≤ s + 2 * c - (lo + c - lam f) := by
  have hlt := hlam t ht
  have hRt : ∀ b ∈ bag t, ℓ t t - lam t + lo + c - ℓ t b ≤ s + 2 * c := by
    intro b hb
    by_cases hbt : b = t
    · subst hbt; linarith
    · have hb' : b ∈ (bag t).erase t := Finset.mem_erase.2 ⟨hbt, hb⟩
      obtain ⟨u, hu, h⟩ := (hℓ t).le_cap ⟨b, hb'⟩
      linarith [hspan u hu b hb']
  obtain ⟨b, hb, h⟩ := exists_near_top hR hc hℓ d0 ds dt hF hlam hbase ht htop hf hRt f
    (htop f hf) le_rfl f hf (hR.self_mem f) f (hR.self_mem f) (by linarith [hlam f hf])
  exact ⟨b, hb, by linarith⟩

omit [Finite V] in
/-- After gaps have been closed, the values of `ℓ t` on `S(t)` have no gap larger than `g`. -/
lemma Labels.gap (hc : 0 < c) (hℓ : Labels d c g m bag ℓ) (t : V) : ∀ x ∈ (bag t).erase t,
    (∃ y ∈ (bag t).erase t, ℓ t x < ℓ t y) →
      ∃ y ∈ (bag t).erase t, ℓ t x < ℓ t y ∧ ℓ t y ≤ ℓ t x + g := by
  intro x hx ⟨y, hy, hxy⟩
  obtain ⟨p, -, -, φ, hφ, hval⟩ := (hℓ t).step ⟨x, hx⟩
  have hmem : ∀ z ∈ (bag t).erase t, ℓ p z ∈ ((bag t).erase t).image (ℓ p) := fun z hz =>
    Finset.mem_image_of_mem _ hz
  have hlt : ∀ z ∈ (bag t).erase t, ∀ w ∈ (bag t).erase t, ℓ p z < ℓ p w → ℓ t z < ℓ t w := by
    intro z hz w hw h
    rw [hval z hz, hval w hw]
    rcases hφ.lt _ (hmem z hz) _ (hmem w hw) h with h | ⟨h, _⟩ <;> linarith
  have hxy' : ℓ p x < ℓ p y := by
    rcases lt_trichotomy (ℓ p x) (ℓ p y) with h | h | h
    · exact h
    · rw [hval x hx, hval y hy, h] at hxy; exact absurd hxy (lt_irrefl _)
    · exact absurd (hlt y hy x hx h) hxy.not_gt
  obtain ⟨b, hb, h1, h2⟩ := hφ.gap _ (hmem x hx) ⟨_, hmem y hy, hxy'⟩
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hb
  exact ⟨z, hz, hlt x hx z hz h1, by rw [hval x hx, hval z hz]; exact h2⟩

omit [PartialOrder V] [Finite V] in
/-- Lemma 5: a connected set within distance `a` of `n` vertices has diameter at most
`2 * a + (n - 1) * (2 * a + e)`, where `e` bounds the length of a step. -/
lemma diam_le (d0 : ∀ x, d x x = 0) (ds : ∀ x y, d x y = d y x)
    (dt : ∀ x y z, d x z ≤ d x y + d y z) {a e : A} (he0 : 0 ≤ e)
    (hF : ∀ x ∈ F, ∀ y ∈ F, Conn G F x y)
    (he : ∀ x y, G.Adj x y → d x y ≤ e) (D : Finset V) {n : ℕ} (hD : D.card ≤ n)
    (hnear : ∀ f ∈ F, ∃ b ∈ D, d b f ≤ a) {x y : V} (hx : x ∈ F) (hy : y ∈ F) :
    d x y ≤ 2 * a + (n - 1) * (2 * a + e) := by
  have dn : ∀ x y, 0 ≤ d x y := fun x y => by
    have := dt x y x; rw [d0, ds y x] at this; linarith
  let H : SimpleGraph D := SimpleGraph.fromRel fun u v => d u.1 v.1 ≤ 2 * a + e
  choose! b hbD hb using hnear
  have hreach : ∀ z (hz : z ∈ F), H.Reachable ⟨b x, hbD x hx⟩ ⟨b z, hbD z hz⟩ := by
    intro z hz
    have hc := hF x hx z hz
    induction hc with
    | refl => exact Reachable.refl _
    | @tail u v _ h ih =>
      refine (ih h.2.1).trans ?_
      by_cases hne : (⟨b u, hbD u h.2.1⟩ : D) = ⟨b v, hbD v h.2.2⟩
      · rw [hne]
      · refine Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, Or.inl ?_⟩)
        have h1 := hb u h.2.1
        have h2 := hb v h.2.2
        have := dt (b u) u (b v)
        have := dt u v (b v)
        have := he u v h.1
        rw [ds] at h2
        change d (b u) (b v) ≤ _
        linarith
  have hlen : ∀ (u v : D) (p : H.Walk u v), d u.1 v.1 ≤ p.length * (2 * a + e) := by
    intro u v p
    induction p with
    | nil => simp [d0]
    | @cons u v w h p ih =>
      have h1 : d u.1 v.1 ≤ 2 * a + e := by
        rcases ((SimpleGraph.fromRel_adj _ _ _).1 h).2 with h | h
        · exact h
        · rw [ds]; exact h
      rw [Walk.length_cons]; push_cast
      linarith [dt u.1 v.1 w.1]
  obtain ⟨p, hp⟩ := (hreach y hy).exists_isPath
  have h1 := hlen _ _ p
  have h2 : p.length + 1 ≤ n := by
    have := hp.length_lt
    rw [Fintype.card_coe] at this
    omega
  have h3 : (p.length : A) ≤ n - 1 := by
    have : ((p.length + 1 : ℕ) : A) ≤ n := Nat.cast_le.2 h2
    push_cast at this; linarith
  have hx' := hb x hx
  have hy' := hb y hy
  have h5 : (p.length : A) * (2 * a + e) ≤ (n - 1) * (2 * a + e) :=
    mul_le_mul_of_nonneg_right h3 (by linarith [dn (b x) x])
  rw [ds] at hx'
  have := dt x (b x) y
  have := dt (b x) (b y) y
  linarith

end Pieces

/-! ## Tree-decompositions -/

universe u v

/-- A tree-decomposition of a graph `G` with node set `ι`: a tree with a finite set of vertices, the
bag, at each node, such that the nodes whose bags contain a given vertex induce a nonempty connected
subgraph of the tree, and both ends of every edge lie in a common bag. -/
structure TreeDecomposition {V : Type u} (G : SimpleGraph V) (ι : Type v) where
  /-- The tree. -/
  tree : SimpleGraph ι
  isTree : tree.IsTree
  /-- The bag at a node. -/
  bag : ι → Finset V
  connected : ∀ v, (tree.induce {i | v ∈ bag i}).Connected
  edge : ∀ u v, G.Adj u v → ∃ i, u ∈ bag i ∧ v ∈ bag i

/-- `G` has a tree-decomposition with a finite tree and at most `k + 1` vertices in every bag. -/
def HasWidthAtMost {V : Type u} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (D : TreeDecomposition G ι), ∀ i, (D.bag i).card ≤ k + 1

/-- The treewidth of a finite graph: the least `k` such that `G` has a tree-decomposition with at
most `k + 1` vertices in every bag. -/
noncomputable def treewidth {V : Type u} (G : SimpleGraph V) : ℕ := sInf {k | HasWidthAtMost G k}

lemma HasWidthAtMost.mono {V : Type u} {G : SimpleGraph V} {k l : ℕ} (h : HasWidthAtMost G k)
    (hkl : k ≤ l) : HasWidthAtMost G l := by
  obtain ⟨ι, hι, D, hD⟩ := h
  exact ⟨ι, hι, D, fun i => (hD i).trans (by omega)⟩

/-- For finite graphs the minimum in the definition of the treewidth is attained. -/
lemma treewidth_le_iff {V : Type u} [Finite V] {G : SimpleGraph V} {k : ℕ} :
    treewidth G ≤ k ↔ HasWidthAtMost G k := by
  have := Fintype.ofFinite V
  have hne : {k | HasWidthAtMost G k}.Nonempty := by
    refine ⟨Fintype.card V, Unit, inferInstance, ⟨⊥, IsTree.of_subsingleton, fun _ => Finset.univ,
      fun v => ?_, fun u v _ => ⟨(), Finset.mem_univ _, Finset.mem_univ _⟩⟩, fun _ => ?_⟩
    · have : Nonempty {i : Unit | v ∈ (Finset.univ : Finset V)} := ⟨⟨(), Finset.mem_univ v⟩⟩
      exact (IsTree.of_subsingleton).connected
    · rw [Finset.card_univ]; exact Nat.le_succ _
  exact ⟨fun h => (Nat.sInf_mem hne : HasWidthAtMost G (treewidth G)).mono h,
    fun h => Nat.sInf_le h⟩

section Tree

variable {ι : Type*} {T : SimpleGraph ι}

/-- `a` lies on the path from the root `r` to `b`. -/
def Above (T : SimpleGraph ι) (r a b : ι) : Prop := T.dist r a + T.dist a b = T.dist r b

lemma dist_add_of_mem {a b x : ι} {p : T.Walk a b} (hp : p.length = T.dist a b)
    (hx : x ∈ p.support) : T.dist a x + T.dist x b = T.dist a b := by
  obtain ⟨q, s, rfl⟩ := Walk.mem_support_iff_exists_append.1 hx
  rw [Walk.length_append] at hp
  have h1 := dist_le q
  have h2 := dist_le s
  have h3 := (Walk.reachable q).dist_triangle_left (w := b)
  omega

lemma length_eq_dist (hT : T.IsTree) {a b : ι} {p : T.Walk a b} (hp : p.IsPath) :
    p.length = T.dist a b := by
  obtain ⟨q, hq, hq'⟩ := hT.connected.exists_path_of_dist a b
  have := (hT.isAcyclic.subsingleton_path a b).elim ⟨p, hp⟩ ⟨q, hq⟩
  rw [← hq', show p = q from congrArg Subtype.val this]

lemma mem_of_dist_add (hT : T.IsTree) {a b x : ι} {p : T.Walk a b} (hp : p.IsPath)
    (hx : T.dist a x + T.dist x b = T.dist a b) : x ∈ p.support := by
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist a x
  obtain ⟨s, hs⟩ := hT.connected.exists_walk_length_eq_dist x b
  have hqs : (q.append s).IsPath := Walk.isPath_of_length_eq_dist _ (by
    rw [Walk.length_append]; omega)
  have := (hT.isAcyclic.subsingleton_path a b).elim ⟨p, hp⟩ ⟨_, hqs⟩
  rw [show p = q.append s from congrArg Subtype.val this, Walk.mem_support_append_iff]
  exact Or.inl q.end_mem_support

lemma above_antisymm (hT : T.IsTree) {r a b : ι} (h : Above T r a b) (h' : Above T r b a) :
    a = b := by
  unfold Above at h h'
  exact (hT.connected.dist_eq_zero_iff).1 (by omega)

lemma above_trans (hT : T.IsTree) {r a b c : ι} (h : Above T r a b) (h' : Above T r b c) :
    Above T r a c := by
  unfold Above at *
  have h1 := hT.connected.dist_triangle (u := a) (v := b) (w := c)
  have h2 := hT.connected.dist_triangle (u := r) (v := a) (w := c)
  omega

lemma above_chain (hT : T.IsTree) {r a b c : ι} (h : Above T r a c) (h' : Above T r b c) :
    Above T r a b ∨ Above T r b a := by
  obtain ⟨p, hp, hp'⟩ := hT.connected.exists_path_of_dist r c
  have ha := mem_of_dist_add hT hp h
  have hb := mem_of_dist_add hT hp h'
  obtain ⟨q, s, rfl⟩ := Walk.mem_support_iff_exists_append.1 ha
  rcases (Walk.mem_support_append_iff _ _).1 hb with hb | hb
  · exact Or.inr (dist_add_of_mem (length_eq_dist hT hp.of_append_left) hb)
  · have := dist_add_of_mem (length_eq_dist hT hp.of_append_right) hb
    unfold Above at *
    left; omega

/-- A connected set `C` of nodes contains the path between any two of its nodes. -/
lemma mem_of_between (hT : T.IsTree) {C : Set ι} (hC : (T.induce C).Connected) {a b x : ι}
    (ha : a ∈ C) (hb : b ∈ C) (hx : T.dist a x + T.dist x b = T.dist a b) : x ∈ C := by
  obtain ⟨p, hp⟩ := (hC.preconnected ⟨a, ha⟩ ⟨b, hb⟩).exists_isPath
  have := mem_of_dist_add hT
    (Walk.IsPath.map (f := (Embedding.induce C).toHom) Subtype.val_injective hp) hx
  rw [Walk.support_map, List.mem_map] at this
  obtain ⟨y, _, rfl⟩ := this
  exact y.2

/-- A nonempty connected set of nodes has a highest node. -/
lemma exists_highest (hT : T.IsTree) (r : ι) {C : Set ι} (hC : (T.induce C).Connected) :
    ∃ t ∈ C, ∀ x ∈ C, Above T r t x := by
  obtain ⟨⟨a, ha⟩⟩ := hC.nonempty
  obtain ⟨t, ht, hmin⟩ : ∃ t ∈ C, ∀ x ∈ C, T.dist r t ≤ T.dist r x := by
    have hne : (T.dist r '' C).Nonempty := ⟨_, a, ha, rfl⟩
    obtain ⟨t, ht, h⟩ := Nat.sInf_mem hne
    exact ⟨t, ht, fun x hx => h ▸ Nat.sInf_le ⟨x, hx, rfl⟩⟩
  refine ⟨t, ht, fun x hx => ?_⟩
  obtain ⟨p, hp, hp'⟩ := hT.connected.exists_path_of_dist r t
  obtain ⟨q, hq, hq'⟩ := hT.connected.exists_path_of_dist t x
  have hpath : (p.append q).IsPath := by
    rw [Walk.isPath_append]
    refine ⟨hp, hq.tail, fun y hy hy' => ?_⟩
    have h1 := dist_add_of_mem hp' hy
    have hyC := mem_of_between hT hC ht hx (dist_add_of_mem hq' (List.mem_of_mem_tail hy'))
    have h2 := hmin y hyC
    have h3 : y = t := (hT.connected.dist_eq_zero_iff).1 (by omega)
    subst h3
    have := hq.support_nodup
    rw [← Walk.cons_tail_support] at this
    exact (List.nodup_cons.1 this).1 hy'
  have := length_eq_dist hT hpath
  rw [Walk.length_append] at this
  unfold Above; omega

end Tree

/-- Lemma 1, for the subgraph of `G` that is induced on a finite set of vertices: there is a rooted
structure in which every set `B(v)` is contained in a bag. -/
lemma exists_rooted {V : Type*} {G : SimpleGraph V} {ι : Type*} (D : TreeDecomposition G ι)
    {W : Type*} [Finite W] (j : W ↪ V) :
    ∃ (_ : PartialOrder W) (bag : W → Finset W), Rooted (G.comap j) bag ∧
      ∀ v, ∃ i, ∀ u ∈ bag v, j u ∈ D.bag i := by
  have := Fintype.ofFinite W
  have hT := D.isTree
  obtain ⟨r⟩ := hT.connected.nonempty
  choose t ht htop using fun v => exists_highest hT r (D.connected v)
  obtain ⟨n, ⟨idx⟩⟩ := Finite.exists_equiv_fin W
  let le : W → W → Prop := fun u v => (Above D.tree r (t (j u)) (t (j v)) ∧ t (j u) ≠ t (j v)) ∨
    (t (j u) = t (j v) ∧ idx u ≤ idx v)
  have habove : ∀ u v, le u v → Above D.tree r (t (j u)) (t (j v)) := by
    rintro u v (h | h)
    · exact h.1
    · rw [h.1]; simp [Above]
  let P : PartialOrder W :=
    { le := le
      le_refl := fun u => Or.inr ⟨rfl, le_rfl⟩
      le_trans := by
        intro u v w h h'
        by_cases h1 : t (j u) = t (j w)
        · refine Or.inr ⟨h1, ?_⟩
          have h2 : t (j u) = t (j v) := above_antisymm hT (habove _ _ h) (h1 ▸ habove _ _ h')
          have h3 := h.resolve_left fun h => h.2 h2
          have h4 := h'.resolve_left fun h => h.2 (h2 ▸ h1)
          exact h3.2.trans h4.2
        · exact Or.inl ⟨above_trans hT (habove _ _ h) (habove _ _ h'), h1⟩
      le_antisymm := by
        intro u v h h'
        have h2 : t (j u) = t (j v) := above_antisymm hT (habove _ _ h) (habove _ _ h')
        have h3 := h.resolve_left fun h => h.2 h2
        have h4 := h'.resolve_left fun h => h.2 h2.symm
        exact idx.injective (le_antisymm h3.2 h4.2) }
  have hdef : ∀ {u v : W}, u ≤ v ↔ le u v := Iff.rfl
  have hcomp : ∀ u v : W, Above D.tree r (t (j u)) (t (j v)) → u ≤ v ∨ v ≤ u := by
    intro u v h
    by_cases h1 : t (j u) = t (j v)
    · rcases le_total (idx u) (idx v) with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
    · exact Or.inl (Or.inl ⟨h, h1⟩)
  refine ⟨P, fun v => Finset.univ.filter fun u => j u ∈ D.bag (t (j v)) ∧ u ≤ v,
    ⟨?_, ?_, ?_, ?_, ?_⟩, fun v => ⟨t (j v), fun u hu => (Finset.mem_filter.1 hu).2.1⟩⟩
  · intro v; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ht (j v), le_rfl⟩
  · intro u v h; exact (Finset.mem_filter.1 h).2.2
  · intro a b c h h'
    rcases above_chain hT (habove _ _ h) (habove _ _ h') with h1 | h1
    · exact hcomp a b h1
    · exact (hcomp b a h1).symm
  · intro u v w h h1 h2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, h1⟩
    refine mem_of_between hT (D.connected (j u)) (ht (j u)) (Finset.mem_filter.1 h).2.1 ?_
    have h3 := habove _ _ h1
    have h4 := habove _ _ h2
    have h5 := habove _ _ (h1.trans h2)
    unfold Above at *
    omega
  · intro u v h
    obtain ⟨i, hu, hv⟩ := D.edge _ _ h
    have key : ∀ a b : W, j a ∈ D.bag i → j b ∈ D.bag i → a ≤ b → j a ∈ D.bag (t (j b)) := by
      intro a b ha hb hab
      refine mem_of_between hT (D.connected (j a)) (ht (j a)) ha ?_
      have h3 := habove _ _ hab
      have h4 := htop _ _ hb
      have h5 := htop _ _ ha
      unfold Above at *
      omega
    have : u ≤ v ∨ v ≤ u := by
      rcases above_chain hT (htop _ _ hu) (htop _ _ hv) with h1 | h1
      · exact hcomp u v h1
      · exact (hcomp v u h1).symm
    rcases this with h1 | h1
    · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, key u v hu hv h1, h1⟩)
    · exact Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ _, key v u hv hu h1, h1⟩)

/-! ## Theorems 1 and 2 -/

section Unweighted

variable {W : Type*} [PartialOrder W] [Finite W] {H : SimpleGraph W} {bag : W → Finset W}

lemma conn_of_walk {V : Type*} {G : SimpleGraph V} {K : Set V} {a b : V} (p : G.Walk a b)
    (hp : ∀ x ∈ p.support, x ∈ K) : ∀ x ∈ p.support, Conn G K a x := by
  induction p with
  | nil => intro x hx; rw [Walk.support_nil, List.mem_singleton] at hx; subst hx; exact .refl
  | @cons a c b h p ih =>
    intro x hx
    rw [Walk.support_cons] at hx hp
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .refl
    · exact ReflTransGen.head ⟨h, hp _ List.mem_cons_self,
        hp _ (List.mem_cons_of_mem _ p.start_mem_support)⟩
        (ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)) x hx)

/-- The coloring of Section 2 by the parity of integer labels. Suppose that every `S(t)` splits into
at most `k` classes in which distances are at most `e`. Then every connected set of one color has a
vertex `t` such that the whole set is within distance `k * (e + 2) - 1` of `bag t`. -/
lemma exists_parity_coloring (hR : Rooted H bag) (d : W → W → ℤ) (d0 : ∀ x, d x x = 0)
    (ds : ∀ x y, d x y = d y x) (dt : ∀ x y z, d x z ≤ d x y + d y z)
    (d1 : ∀ x y, H.Adj x y → d x y ≤ 1) {k : ℕ} (hk : 1 ≤ k) {e : ℤ} (he : 0 ≤ e) {κ : Type*}
    (cls : W → W → κ) (hcard : ∀ t, (((bag t).erase t).image (cls t)).card ≤ k)
    (hcls : ∀ t, ∀ x ∈ (bag t).erase t, ∀ y ∈ (bag t).erase t, cls t x = cls t y → d x y ≤ e) :
    ∃ c : W → Bool, ∀ F : Set W, F.Nonempty → (∀ x ∈ F, ∀ y ∈ F, Conn H F x y) →
      (∀ x ∈ F, ∀ y ∈ F, c x = c y) → ∃ t ∈ F, ∀ f ∈ F, ∃ b ∈ bag t, d b f ≤ k * (e + 2) - 1 := by
  obtain ⟨ℓ, hℓ⟩ := exists_labels (A := ℤ) (d := d) (c := 1) (g := 2) (m := 2) hR one_pos (by
    intro x hx
    rcases Int.even_or_odd' x with ⟨n, rfl | rfl⟩
    · exact ⟨2, Or.inr ⟨by omega, by omega⟩, le_rfl, 1 - n, by push_cast; ring⟩
    · exact ⟨1, Or.inr ⟨le_rfl, by omega⟩, by omega, -n, by push_cast; ring⟩)
  refine ⟨fun v => decide (ℓ v v % 2 = 0), fun F hne hF hmono => ?_⟩
  obtain ⟨t, ht, htop⟩ := exists_top hR hne hF
  refine ⟨t, ht, fun f hf => ?_⟩
  -- Lemma 2(c): adjacent vertices of the same color have the same label
  have hbase : ∀ p ∈ F, ∀ u ∈ F, H.Adj p u → p ∈ bag u → ℓ u p - ℓ u u = (0 : ℤ) - 0 := by
    intro p hp u hu hadj hpu
    have h1 := hℓ.le_dist hR one_pos d0 ds dt u p hpu u (hR.self_mem u)
    have h2 := hℓ.le_dist hR one_pos d0 ds dt u u (hR.self_mem u) p hpu
    have h3 := d1 p u hadj
    rw [ds] at h2
    obtain ⟨n, hn⟩ := hℓ.mod hR hpu
    have h4 := hmono p hp u hu
    simp only [decide_eq_decide] at h4
    push_cast at hn
    omega
  have hs : (0 : ℤ) ≤ k * (e + 2) - 2 := by
    have : (1 : ℤ) ≤ k := by exact_mod_cast hk
    nlinarith
  obtain ⟨b, hb, h⟩ := exists_near (lam := fun _ => (0 : ℤ)) (lo := 0) hR one_pos hℓ d0 ds dt hF
    (fun _ _ => ⟨le_rfl, by norm_num⟩) hbase ht htop hs (fun u hu b hb => by
      have := span_le he (by norm_num : (0 : ℤ) ≤ 2) (ℓ t) (cls t) k _ (hcard t)
        (fun x hx y hy h => (hℓ.le_dist hR one_pos d0 ds dt t x (Finset.mem_of_mem_erase hx) y
          (Finset.mem_of_mem_erase hy)).trans (hcls t x hx y hy h))
        (hℓ.gap one_pos t) hu hb
      linarith) hf
  exact ⟨b, hb, by linarith⟩

end Unweighted

/-- The distance in `G`, cut off at `N` so that it is an integer. -/
noncomputable def cutDist {V : Type*} (G : SimpleGraph V) (N : ℕ) (u v : V) : ℤ :=
  ((min (G.edist u v) N).toNat : ℤ)

section CutDist

variable {V : Type*} (G : SimpleGraph V) (N : ℕ)

lemma min_edist_ne_top (u v : V) : min (G.edist u v) (N : ℕ∞) ≠ ⊤ :=
  ((min_le_right _ _).trans_lt (ENat.natCast_lt_top N)).ne

lemma cutDist_self (u : V) : cutDist G N u u = 0 := by simp [cutDist]

lemma cutDist_comm (u v : V) : cutDist G N u v = cutDist G N v u := by
  simp only [cutDist, edist_comm]

lemma cutDist_triangle (u v w : V) : cutDist G N u w ≤ cutDist G N u v + cutDist G N v w := by
  unfold cutDist
  have h1 := ENat.natCast_toNat (min_edist_ne_top G N u w)
  have h2 := ENat.natCast_toNat (min_edist_ne_top G N u v)
  have h3 := ENat.natCast_toNat (min_edist_ne_top G N v w)
  have h : min (G.edist u w) (N : ℕ∞) ≤ min (G.edist u v) N + min (G.edist v w) N := by
    rcases min_choice (G.edist u v) (N : ℕ∞) with h4 | h4 <;> rw [h4]
    · rcases min_choice (G.edist v w) (N : ℕ∞) with h5 | h5 <;> rw [h5]
      · exact (min_le_left _ _).trans G.edist_triangle
      · exact (min_le_right _ _).trans le_add_self
    · exact (min_le_right _ _).trans le_self_add
  rw [← h1, ← h2, ← h3] at h
  exact_mod_cast h

lemma cutDist_le_of_edist_le {u v : V} {n : ℕ} (h : G.edist u v ≤ n) : cutDist G N u v ≤ n := by
  unfold cutDist
  have h1 := ENat.natCast_toNat (min_edist_ne_top G N u v)
  have h2 := (min_le_left _ (N : ℕ∞)).trans h
  rw [← h1] at h2
  exact_mod_cast h2

lemma edist_le_of_cutDist_le {u v : V} {n : ℕ} (hn : n < N) (h : cutDist G N u v ≤ n) :
    G.edist u v ≤ n := by
  unfold cutDist at h
  have h1 := ENat.natCast_toNat (min_edist_ne_top G N u v)
  have h2 : min (G.edist u v) (N : ℕ∞) ≤ n := by rw [← h1]; exact_mod_cast h
  rcases min_le_iff.1 h2 with h3 | h3
  · exact h3
  · exact absurd (by exact_mod_cast h3) hn.not_ge

lemma cutDist_adj {u v : V} (h : G.Adj u v) : cutDist G N u v ≤ 1 := by
  exact_mod_cast cutDist_le_of_edist_le G N (n := 1)
    (by rw [Nat.cast_one, edist_eq_one_iff_adj.2 h])

end CutDist

/-- Theorem 1 on a finite set of vertices of a graph `G` that may be infinite, with the distance
taken in all of `G`. -/
lemma two_coloring_finite {V : Type*} {G : SimpleGraph V} {ι : Type*} (D : TreeDecomposition G ι)
    {k : ℕ} (hk : 1 ≤ k) (hD : ∀ i, (D.bag i).card ≤ k + 1) {W : Type*} [Finite W] (j : W ↪ V) :
    ∃ c : W → Bool, ∀ u v (p : (G.comap j).Walk u v), (∀ x ∈ p.support, c x = c u) →
      G.edist (j u) (j v) ≤ ((4 * k ^ 2 + 3 * k - 2 : ℕ) : ℕ∞) := by
  obtain ⟨P, bag, hR, hbag⟩ := exists_rooted D j
  have hcard : ∀ v, (bag v).card ≤ k + 1 := by
    intro v
    obtain ⟨i, hi⟩ := hbag v
    refine le_trans ?_ (hD i)
    rw [← Finset.card_map j]
    refine Finset.card_le_card fun x hx => ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hx
    exact hi u hu
  set N := 4 * k ^ 2 + 3 * k - 2 with hN
  let d : W → W → ℤ := fun u v => cutDist G (N + 1) (j u) (j v)
  have d0 : ∀ x, d x x = 0 := fun x => cutDist_self _ _ _
  have ds : ∀ x y, d x y = d y x := fun x y => cutDist_comm _ _ _ _
  have dt : ∀ x y z, d x z ≤ d x y + d y z := fun x y z => cutDist_triangle _ _ _ _ _
  have d1 : ∀ x y, (G.comap j).Adj x y → d x y ≤ 1 := fun x y h => cutDist_adj _ _ h
  obtain ⟨c, hc⟩ := exists_parity_coloring hR d d0 ds dt d1 hk le_rfl (fun _ x => x)
    (fun t => by
      have := hcard t
      rw [Finset.image_id', Finset.card_erase_of_mem (hR.self_mem t)]; omega)
    (fun t x _ y _ h => by rw [show x = y from h, d0])
  refine ⟨c, fun u v p hp => ?_⟩
  have hF : ∀ x ∈ {x | x ∈ p.support}, ∀ y ∈ {x | x ∈ p.support},
      Conn (G.comap j) {x | x ∈ p.support} x y := fun x hx y hy =>
    (conn_of_walk p (fun _ h => h) x hx).symm.trans (conn_of_walk p (fun _ h => h) y hy)
  obtain ⟨t, -, ht⟩ := hc {x | x ∈ p.support} ⟨u, p.start_mem_support⟩ hF
    (fun x hx y hy => (hp x hx).trans (hp y hy).symm)
  have := diam_le d0 ds dt zero_le_one hF d1 (bag t) (hcard t) ht p.start_mem_support
    p.end_mem_support
  refine edist_le_of_cutDist_le G (N + 1) (Nat.lt_succ_self N) (this.trans (le_of_eq ?_))
  have h2 : 2 ≤ 4 * k ^ 2 + 3 * k := by nlinarith
  rw [hN]
  push_cast [Nat.cast_sub h2]
  ring

/-- **Theorem 1.** Let `k ≥ 1`. Every finite graph `G` of treewidth at most `k` has a 2-coloring in
which any two vertices that are joined by a walk with all vertices of one color are at distance at
most `4 k ^ 2 + 3 k - 2` in `G`. -/
theorem two_coloring_of_treewidth_le {V : Type u} [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hk : 1 ≤ k) (hG : treewidth G ≤ k) :
    ∃ c : V → Bool, ∀ u v (p : G.Walk u v), (∀ x ∈ p.support, c x = c u) →
      G.edist u v ≤ ((4 * k ^ 2 + 3 * k - 2 : ℕ) : ℕ∞) := by
  obtain ⟨ι, -, D, hD⟩ := treewidth_le_iff.1 hG
  exact two_coloring_finite D hk hD (Function.Embedding.refl V)

/-- Remark 2: Theorem 1 for graphs that may be infinite, with a tree-decomposition of width at most
`k` whose tree may be infinite. -/
theorem two_coloring_of_treeDecomposition {V : Type*} {G : SimpleGraph V} {ι : Type*}
    (D : TreeDecomposition G ι) {k : ℕ} (hk : 1 ≤ k) (hD : ∀ i, (D.bag i).card ≤ k + 1) :
    ∃ c : V → Bool, ∀ u v (p : G.Walk u v), (∀ x ∈ p.support, c x = c u) →
      G.edist u v ≤ ((4 * k ^ 2 + 3 * k - 2 : ℕ) : ℕ∞) := by
  choose c hc using fun s : Finset V =>
    two_coloring_finite D hk hD (Function.Embedding.subtype (· ∈ s))
  let U : Ultrafilter (Finset V) := Ultrafilter.of Filter.atTop
  have hU : ∀ s : Finset V, ∀ᶠ t in (U : Filter (Finset V)), s ≤ t := fun s =>
    (Ultrafilter.of_le Filter.atTop) (Filter.eventually_ge_atTop s)
  let col : Finset V → V → Bool := fun s v => if h : v ∈ s then c s ⟨v, h⟩ else false
  refine ⟨fun v => decide (∀ᶠ s in (U : Filter (Finset V)), col s v = true), fun u v p hp => ?_⟩
  have key : ∀ x, ∀ᶠ s in (U : Filter (Finset V)),
      col s x = decide (∀ᶠ s in (U : Filter (Finset V)), col s x = true) := by
    intro x
    by_cases h : ∀ᶠ s in (U : Filter (Finset V)), col s x = true
    · filter_upwards [h] with s hs
      rw [hs, decide_eq_true h]
    · filter_upwards [Ultrafilter.eventually_not.2 h] with s hs
      rw [decide_eq_false h]; simpa using hs
  have hall : ∀ᶠ s in (U : Filter (Finset V)), ∀ x ∈ p.support.toFinset,
      col s x = decide (∀ᶠ s in (U : Filter (Finset V)), col s x = true) :=
    (Filter.eventually_all_finset _).2 fun x _ => key x
  obtain ⟨s, hs, hsub⟩ := (hall.and (hU p.support.toFinset)).exists
  have hmem : ∀ x ∈ p.support, x ∈ s := fun x hx => hsub (List.mem_toFinset.2 hx)
  have hcol : ∀ x (hx : x ∈ p.support),
      c s ⟨x, hmem x hx⟩ = c s ⟨u, hmem u p.start_mem_support⟩ := by
    intro x hx
    have h1 := hs x (List.mem_toFinset.2 hx)
    have h2 := hs u (List.mem_toFinset.2 p.start_mem_support)
    have h3 := (h1.trans (hp x hx)).trans h2.symm
    simpa [col, hmem x hx, hmem u p.start_mem_support] using h3
  let q := p.induce {x | x ∈ s} hmem
  refine hc s ⟨u, _⟩ ⟨v, _⟩ q fun x hx => ?_
  rw [show q.support = _ from Walk.support_induce p hmem] at hx
  exact hcol x.1 ((List.mem_attachWith _ _).1 hx)

/-- A tree-decomposition is `k`-dominated if every bag has a set of at most `k` vertices that
dominates the subgraph induced by the bag. -/
def Dominated {V : Type*} {G : SimpleGraph V} {ι : Type*} (D : TreeDecomposition G ι) (k : ℕ) :
    Prop :=
  ∀ i, ∃ X ⊆ D.bag i, X.card ≤ k ∧ ∀ y ∈ D.bag i, y ∈ X ∨ ∃ x ∈ X, G.Adj x y

/-- **Theorem 2.** Let `k ≥ 1`. Every finite graph with a `k`-dominated tree-decomposition has a
2-coloring in which any two vertices that are joined by a walk with all vertices of one color are at
distance at most `8 k ^ 2 + k - 1` in `G`. -/
theorem two_coloring_of_dominated {V : Type*} [Finite V] {G : SimpleGraph V} {ι : Type*}
    (D : TreeDecomposition G ι) {k : ℕ} (hk : 1 ≤ k) (hD : Dominated D k) :
    ∃ c : V → Bool, ∀ u v (p : G.Walk u v), (∀ x ∈ p.support, c x = c u) →
      G.edist u v ≤ ((8 * k ^ 2 + k - 1 : ℕ) : ℕ∞) := by
  obtain ⟨P, bag, hR, hbag⟩ := exists_rooted D (Function.Embedding.refl V)
  change Rooted G bag at hR
  set N := 8 * k ^ 2 + k - 1 with hN
  let d : V → V → ℤ := cutDist G (N + 1)
  have d0 : ∀ x, d x x = 0 := cutDist_self _ _
  have ds : ∀ x y, d x y = d y x := cutDist_comm _ _
  have dt : ∀ x y z, d x z ≤ d x y + d y z := cutDist_triangle _ _
  have d1 : ∀ x y, G.Adj x y → d x y ≤ 1 := fun x y h => cutDist_adj _ _ h
  have hX : ∀ t, ∃ X : Finset V, X.card ≤ k ∧ ∀ y ∈ bag t, ∃ x ∈ X, d x y ≤ 1 := by
    intro t
    obtain ⟨i, hi⟩ := hbag t
    obtain ⟨X, -, hX, h⟩ := hD i
    refine ⟨X, hX, fun y hy => ?_⟩
    rcases h y (hi y hy) with h | ⟨x, hx, h⟩
    · exact ⟨y, h, by rw [d0]; exact zero_le_one⟩
    · exact ⟨x, hx, d1 x y h⟩
  choose X hXc hX using hX
  choose! cls hclsX hcls using hX
  obtain ⟨c, hc⟩ := exists_parity_coloring hR d d0 ds dt d1 hk (e := 2) (by norm_num) cls
    (fun t => (Finset.card_le_card fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      exact hclsX t y (Finset.mem_of_mem_erase hy)).trans (hXc t))
    (fun t x hx y hy h => by
      have h1 := hcls t x (Finset.mem_of_mem_erase hx)
      have h2 := hcls t y (Finset.mem_of_mem_erase hy)
      rw [← h] at h2
      rw [ds] at h1
      linarith [dt x (cls t x) y])
  refine ⟨c, fun u v p hp => ?_⟩
  have hF : ∀ x ∈ {x | x ∈ p.support}, ∀ y ∈ {x | x ∈ p.support},
      Conn G {x | x ∈ p.support} x y := fun x hx y hy =>
    (conn_of_walk p (fun _ h => h) x hx).symm.trans (conn_of_walk p (fun _ h => h) y hy)
  obtain ⟨t, -, ht⟩ := hc {x | x ∈ p.support} ⟨u, p.start_mem_support⟩ hF
    (fun x hx y hy => (hp x hx).trans (hp y hy).symm)
  have := diam_le d0 ds dt zero_le_one hF d1 (X t) (hXc t) (a := 4 * k) (fun f hf => by
    obtain ⟨b, hb, h⟩ := ht f hf
    exact ⟨cls t b, hclsX t b hb, by linarith [dt (cls t b) b f, hcls t b hb]⟩)
    p.start_mem_support p.end_mem_support
  refine edist_le_of_cutDist_le G (N + 1) (Nat.lt_succ_self N) (this.trans (le_of_eq ?_))
  have h2 : 1 ≤ 8 * k ^ 2 + k := by nlinarith
  rw [hN]
  push_cast [Nat.cast_sub h2]
  ring

/-! ## Theorem 3 -/

section Real

variable {W : Type*} [PartialOrder W] [Finite W] {G : SimpleGraph W} {bag : W → Finset W}

/-- The coloring of Section 4 at scale 1. The labels are real numbers, `ρ v` is the label of `v` at
`v`, and `v` is black if `ρ v` is in `[0, 2)` modulo 4. The graph `H` consists of edges of `G` whose
ends are at distance at most 1. Let `F` be a set that is connected in `H`, and suppose that the
residue of each vertex of `F` is within `1 / 2` of the residue of some vertex of a fixed color. Then
`F` has a vertex `t` such that `F` is within distance `7 k - 1` of `bag t`. -/
lemma exists_mod_four_coloring (hR : Rooted G bag) (d : W → W → ℝ) (d0 : ∀ x, d x x = 0)
    (ds : ∀ x y, d x y = d y x) (dt : ∀ x y z, d x z ≤ d x y + d y z) {k : ℕ} (hk : 1 ≤ k)
    (hcard : ∀ t, (bag t).card ≤ k + 1) :
    ∃ (c : W → Bool) (ρ : W → ℝ),
      (∀ u v, G.Adj u v → ∃ n : ℤ, |ρ u - ρ v - 4 * n| ≤ d u v) ∧
      ∀ H : SimpleGraph W, (∀ u v, H.Adj u v → G.Adj u v ∧ d u v ≤ 1) →
        ∀ F : Set W, F.Nonempty → (∀ x ∈ F, ∀ y ∈ F, Conn H F x y) →
        ∀ b : Bool, (∀ y ∈ F, ∃ x, c x = b ∧ ∃ n : ℤ, |ρ y - ρ x - 4 * n| ≤ 1 / 2) →
          ∃ t ∈ F, ∀ f ∈ F, ∃ b ∈ bag t, d b f ≤ 7 * k - 1 := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  obtain ⟨ℓ, hℓ⟩ := exists_labels (A := ℝ) (d := d) (c := 3) (g := 7) (m := 4) hR h3 (by
    intro x hx
    by_cases h7 : x < 7
    · exact ⟨x, Or.inl rfl, h7.le, 0, by simp⟩
    · have h1 := Int.floor_le ((x - 3) / 4)
      have h2 := Int.lt_floor_add_one ((x - 3) / 4)
      refine ⟨x - 4 * ⌊(x - 3) / 4⌋, Or.inr ⟨by linarith, ?_⟩, by linarith, -⌊(x - 3) / 4⌋, by
        push_cast; ring⟩
      have h4 : (0 : ℤ) ≤ ⌊(x - 3) / 4⌋ := Int.floor_nonneg.2 (by linarith)
      have h5 : (0 : ℝ) ≤ ⌊(x - 3) / 4⌋ := by exact_mod_cast h4
      linarith)
  refine ⟨fun v => decide (∃ n : ℤ, 4 * (n : ℝ) ≤ ℓ v v ∧ ℓ v v < 4 * n + 2),
    fun v => ℓ v v, ?_, ?_⟩
  · -- the residues of adjacent vertices
    have key : ∀ u v, u ∈ bag v → ∃ n : ℤ, |ℓ u u - ℓ v v - 4 * n| ≤ d u v := by
      intro u v h
      obtain ⟨n, hn⟩ := hℓ.mod hR h
      have h1 := hℓ.le_dist hR h3 d0 ds dt v u h v (hR.self_mem v)
      have h2 := hℓ.le_dist hR h3 d0 ds dt v v (hR.self_mem v) u h
      rw [ds] at h2
      refine ⟨-n, abs_le.2 ⟨?_, ?_⟩⟩ <;> push_cast <;> linarith
    intro u v h
    rcases hR.adj h with h | h
    · exact key u v h
    · obtain ⟨n, hn⟩ := key v u h
      refine ⟨-n, ?_⟩
      rw [ds, ← abs_neg]
      convert hn using 2
      push_cast; ring
  · intro H hH F hne hF b hb
    have hRH : Rooted H bag := ⟨hR.self_mem, hR.le_of_mem, hR.chain, hR.convex,
      fun h => hR.adj (hH _ _ h).1⟩
    -- the real number `λ(y)`, congruent to the residue of `y` modulo 4
    obtain ⟨lo, hlo⟩ : ∃ lo : ℝ, ∀ y ∈ F, ∃ l : ℝ, (lo ≤ l ∧ l < lo + 3) ∧
        ∃ n : ℤ, l = ℓ y y + 4 * n := by
      cases b
      · refine ⟨3 / 2, fun y hy => ?_⟩
        obtain ⟨x, hx, n, hn⟩ := hb y hy
        rw [decide_eq_false_iff_not] at hx
        have h1 := Int.floor_le (ℓ x x / 4)
        have h2 := Int.lt_floor_add_one (ℓ x x / 4)
        have h4 : 4 * (⌊ℓ x x / 4⌋ : ℝ) + 2 ≤ ℓ x x := by
          by_contra hcon
          exact hx ⟨⌊ℓ x x / 4⌋, by linarith, not_le.1 hcon⟩
        rw [abs_le] at hn
        exact ⟨ℓ y y + 4 * ((-n - ⌊ℓ x x / 4⌋ : ℤ) : ℝ), by push_cast; constructor <;> linarith,
          _, rfl⟩
      · refine ⟨-(1 / 2), fun y hy => ?_⟩
        obtain ⟨x, hx, n, hn⟩ := hb y hy
        rw [decide_eq_true_eq] at hx
        obtain ⟨m, h1, h2⟩ := hx
        rw [abs_le] at hn
        exact ⟨ℓ y y + 4 * ((-n - m : ℤ) : ℝ), by push_cast; constructor <;> linarith, _, rfl⟩
    choose! lam hlam hmod using hlo
    obtain ⟨t, ht, htop⟩ := exists_top hRH hne hF
    refine ⟨t, ht, fun f hf => ?_⟩
    have hbase : ∀ p ∈ F, ∀ u ∈ F, H.Adj p u → p ∈ bag u → ℓ u p - ℓ u u = lam p - lam u := by
      intro p hp u hu hadj hpu
      have h1 := hℓ.le_dist hR h3 d0 ds dt u p hpu u (hR.self_mem u)
      have h2 := hℓ.le_dist hR h3 d0 ds dt u u (hR.self_mem u) p hpu
      have h4 := (hH _ _ hadj).2
      rw [ds] at h2
      obtain ⟨n, hn⟩ := hℓ.mod hR hpu
      obtain ⟨n₁, hn₁⟩ := hmod p hp
      obtain ⟨n₂, hn₂⟩ := hmod u hu
      obtain ⟨h5, h6⟩ := hlam p hp
      obtain ⟨h7, h8⟩ := hlam u hu
      have hz : ((n - n₁ + n₂ : ℤ) : ℝ) * 4 = (ℓ u p - ℓ u u) - (lam p - lam u) := by
        rw [hn, hn₁, hn₂]; push_cast; ring
      have h9 : ((n - n₁ + n₂ : ℤ) : ℝ) < 1 := by linarith
      have h10 : (-1 : ℝ) < ((n - n₁ + n₂ : ℤ) : ℝ) := by linarith
      have h11 : n - n₁ + n₂ < 1 := by exact_mod_cast h9
      have h12 : -1 < n - n₁ + n₂ := by exact_mod_cast h10
      rw [show n - n₁ + n₂ = 0 by omega] at hz
      push_cast at hz
      linarith
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    obtain ⟨b', hb', h⟩ := exists_near hRH h3 hℓ d0 ds dt hF hlam hbase ht htop
      (s := 7 * (k - 1)) (by linarith) (fun u hu b hb => by
        have := span_le le_rfl (by norm_num : (0 : ℝ) ≤ 7) (ℓ t) (fun x => x) k ((bag t).erase t)
          (by
            have := hcard t
            rw [Finset.image_id', Finset.card_erase_of_mem (hR.self_mem t)]; omega)
          (fun x _ y _ h => by rw [show x = y from h, sub_self]) (hℓ.gap h3 t) hu hb
        linarith) hf
    exact ⟨b', hb', by linarith [hlam f hf]⟩

end Real

section Weighted

variable {V : Type*} {G : SimpleGraph V}

/-- The length of a walk in a graph whose edges have lengths `len`. -/
def walkLength (len : Sym2 V → ℝ) {u v : V} (p : G.Walk u v) : ℝ := (p.edges.map len).sum

/-- The distance in a graph `G` whose edges have lengths `len`: the infimum of the lengths of the
walks from `u` to `v`. It is `∞` if there is no such walk. -/
noncomputable def weightedDist (G : SimpleGraph V) (len : Sym2 V → ℝ) (u v : V) : ENNReal :=
  ⨅ p : G.Walk u v, ENNReal.ofReal (walkLength len p)

variable {len : Sym2 V → ℝ}

lemma walkLength_nonneg (hlen : ∀ e ∈ G.edgeSet, 0 < len e) {u v : V} (p : G.Walk u v) :
    0 ≤ walkLength len p := by
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  exact (hlen e (p.edges_subset_edgeSet he)).le

lemma walkLength_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    walkLength len (p.append q) = walkLength len p + walkLength len q := by
  simp [walkLength, Walk.edges_append]

lemma walkLength_reverse {u v : V} (p : G.Walk u v) :
    walkLength len p.reverse = walkLength len p := by
  simp [walkLength, Walk.edges_reverse]

lemma weightedDist_le {u v : V} (p : G.Walk u v) :
    weightedDist G len u v ≤ ENNReal.ofReal (walkLength len p) := iInf_le _ p

lemma weightedDist_self (u : V) : weightedDist G len u u = 0 := by
  have := weightedDist_le (len := len) (Walk.nil : G.Walk u u)
  simpa [walkLength] using this

lemma weightedDist_comm (u v : V) : weightedDist G len u v = weightedDist G len v u := by
  have key : ∀ u v : V, weightedDist G len u v ≤ weightedDist G len v u := fun u v =>
    le_iInf fun p => (weightedDist_le p.reverse).trans (by rw [walkLength_reverse])
  exact le_antisymm (key u v) (key v u)

lemma weightedDist_triangle (hlen : ∀ e ∈ G.edgeSet, 0 < len e) (u v w : V) :
    weightedDist G len u w ≤ weightedDist G len u v + weightedDist G len v w := by
  conv_rhs => rw [weightedDist, ENNReal.iInf_add]
  refine le_iInf fun p => ?_
  rw [weightedDist, weightedDist, ENNReal.add_iInf]
  refine le_iInf fun q => (weightedDist_le (p.append q)).trans ?_
  rw [walkLength_append, ENNReal.ofReal_add (walkLength_nonneg hlen p) (walkLength_nonneg hlen q)]

/-- In a finite graph every walk can be shortened to a path. -/
lemma exists_path_walkLength_le (hlen : ∀ e ∈ G.edgeSet, 0 < len e) {u v : V} (p : G.Walk u v) :
    ∃ q : G.Path u v, walkLength len q.1 ≤ walkLength len p := by
  induction p with
  | nil => exact ⟨⟨_, Walk.IsPath.nil⟩, le_rfl⟩
  | @cons a b c h p ih =>
    obtain ⟨⟨q, hq⟩, hqp⟩ := ih
    have hcons : ∀ q : G.Walk b c,
        walkLength len (Walk.cons h q) = len s(a, b) + walkLength len q :=
      fun q => by simp [walkLength]
    have hpos := hlen s(a, b) h
    rw [hcons]
    by_cases ha : a ∈ q.support
    · obtain ⟨q₁, q₂, rfl⟩ := Walk.mem_support_iff_exists_append.1 ha
      refine ⟨⟨q₂, hq.of_append_right⟩, ?_⟩
      change walkLength len (q₁.append q₂) ≤ _ at hqp
      rw [walkLength_append] at hqp
      change walkLength len q₂ ≤ _
      linarith [walkLength_nonneg hlen q₁]
    · refine ⟨⟨Walk.cons h q, hq.cons ha⟩, ?_⟩
      change walkLength len (Walk.cons h q) ≤ _
      rw [hcons]
      exact add_le_add_right hqp _

/-- In a finite graph the weighted distance is attained. -/
lemma exists_walk_of_weightedDist_le [Finite V] (hlen : ∀ e ∈ G.edgeSet, 0 < len e) {u v : V}
    {r : ℝ} (hr : 0 ≤ r) (h : weightedDist G len u v ≤ ENNReal.ofReal r) :
    ∃ p : G.Walk u v, walkLength len p ≤ r := by
  have := Fintype.ofFinite V
  by_cases hne : Nonempty (G.Walk u v)
  · obtain ⟨p⟩ := hne
    have : Nonempty (G.Path u v) := ⟨(exists_path_walkLength_le hlen p).choose⟩
    obtain ⟨q, hq⟩ := Finite.exists_min fun q : G.Path u v => walkLength len q.1
    refine ⟨q.1, (ENNReal.ofReal_le_ofReal_iff hr).1 (le_trans ?_ h)⟩
    refine le_iInf fun p => ENNReal.ofReal_le_ofReal ?_
    obtain ⟨q', hq'⟩ := exists_path_walkLength_le hlen p
    exact (hq q').trans hq'
  · rw [not_nonempty_iff] at hne
    rw [weightedDist, iInf_of_empty, top_le_iff] at h
    exact absurd h ENNReal.ofReal_ne_top

/-- The residues along a walk change by at most its length. -/
lemma residue_walk {ρ : V → ℝ} {d : V → V → ℝ} {r : ℝ}
    (hρ : ∀ u v, G.Adj u v → ∃ n : ℤ, |ρ u - ρ v - 4 * n| ≤ d u v)
    (hd : ∀ u v, G.Adj u v → d u v ≤ len s(u, v) / r) {u v : V} (p : G.Walk u v) :
    ∃ n : ℤ, |ρ u - ρ v - 4 * n| ≤ walkLength len p / r := by
  induction p with
  | nil => exact ⟨0, by simp [walkLength]⟩
  | @cons a b c h p ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm⟩ := hρ a b h
    refine ⟨n + m, ?_⟩
    have h1 : walkLength len (Walk.cons h p) = len s(a, b) + walkLength len p := by
      simp [walkLength]
    rw [h1, add_div]
    calc |ρ a - ρ c - 4 * ((n + m : ℤ) : ℝ)|
        = |(ρ a - ρ b - 4 * m) + (ρ b - ρ c - 4 * n)| := by push_cast; ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hm.trans (hd a b h)) hn)

/-- **Theorem 3.** Let `k ≥ 1`, let `G` be a finite graph of treewidth at most `k` whose edges have
positive lengths, and let `r > 0`. There is a 2-coloring of the vertices with the following
property. If `x 0, …, x m` have the same color and consecutive ones are at distance at most `r`,
then `x 0` and `x m` are at distance at most `(14 k ^ 2 + 13 k) r`. -/
theorem weighted_two_coloring {V : Type u} [Finite V] (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k)
    (hG : treewidth G ≤ k) (len : Sym2 V → ℝ) (hlen : ∀ e ∈ G.edgeSet, 0 < len e) {r : ℝ}
    (hr : 0 < r) :
    ∃ c : V → Bool, ∀ (m : ℕ) (x : ℕ → V), (∀ i ≤ m, c (x i) = c (x 0)) →
      (∀ i < m, weightedDist G len (x i) (x (i + 1)) ≤ ENNReal.ofReal r) →
      weightedDist G len (x 0) (x m) ≤ ENNReal.ofReal ((14 * k ^ 2 + 13 * k) * r) := by
  obtain ⟨ι, -, D, hD⟩ := treewidth_le_iff.1 hG
  obtain ⟨P, bag, hR, hbag⟩ := exists_rooted D (Function.Embedding.refl V)
  change Rooted G bag at hR
  have hcard : ∀ v, (bag v).card ≤ k + 1 := fun v => by
    obtain ⟨i, hi⟩ := hbag v
    exact (Finset.card_le_card hi).trans (hD i)
  set B : ℝ := 14 * k ^ 2 + 13 * k with hB
  have hB0 : 0 ≤ B := by positivity
  -- the distance in units of `r`, cut off so that it is finite
  set M : ENNReal := ENNReal.ofReal ((B + 1) * r) with hM
  have hMtop : ∀ u v, min (weightedDist G len u v) M ≠ ⊤ := fun u v =>
    ((min_le_right _ _).trans_lt ENNReal.ofReal_lt_top).ne
  let d : V → V → ℝ := fun u v => (min (weightedDist G len u v) M).toReal / r
  have d0 : ∀ x, d x x = 0 := fun x => by simp [d, weightedDist_self]
  have ds : ∀ x y, d x y = d y x := fun x y => by simp only [d, weightedDist_comm]
  have dt : ∀ x y z, d x z ≤ d x y + d y z := by
    intro x y z
    change _ / r ≤ _ / r + _ / r
    rw [← add_div, ← ENNReal.toReal_add (hMtop x y) (hMtop y z)]
    refine div_le_div_of_nonneg_right (ENNReal.toReal_mono (ENNReal.add_ne_top.2
      ⟨hMtop x y, hMtop y z⟩) ?_) hr.le
    rcases min_choice (weightedDist G len x y) M with h4 | h4 <;> rw [h4]
    · rcases min_choice (weightedDist G len y z) M with h5 | h5 <;> rw [h5]
      · exact (min_le_left _ _).trans (weightedDist_triangle hlen x y z)
      · exact (min_le_right _ _).trans le_add_self
    · exact (min_le_right _ _).trans le_self_add
  have dle : ∀ u v, G.Adj u v → d u v ≤ len s(u, v) / r := by
    intro u v h
    refine div_le_div_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal (hlen _ h).le ?_) hr.le
    refine (min_le_left _ _).trans ((weightedDist_le (Walk.cons h Walk.nil)).trans (le_of_eq ?_))
    simp [walkLength]
  obtain ⟨c, ρ, hρ, hc⟩ := exists_mod_four_coloring hR d d0 ds dt hk hcard
  refine ⟨c, fun m x hcol hstep => ?_⟩
  -- the edges whose ends are at distance at most `r`
  let H : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ d u v ≤ 1
      symm := ⟨fun u v h => ⟨h.1.symm, by rw [ds]; exact h.2⟩⟩
      loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }
  -- the vertices on short walks between consecutive members of the sequence
  let F : Set V := {y | y = x 0 ∨
    ∃ i < m, ∃ p : G.Walk (x i) (x (i + 1)), walkLength len p ≤ r ∧ y ∈ p.support}
  have h0 : x 0 ∈ F := Or.inl rfl
  have hwalk : ∀ i < m, ∀ p : G.Walk (x i) (x (i + 1)), walkLength len p ≤ r →
      ∀ y ∈ p.support, Conn H F (x i) y := by
    intro i hi p hp y hy
    have hE : ∀ e ∈ p.edges, e ∈ H.edgeSet := by
      intro e he
      have h1 : len e ≤ walkLength len p := List.single_le_sum (fun z hz => by
        obtain ⟨e', he', rfl⟩ := List.mem_map.1 hz
        exact (hlen e' (p.edges_subset_edgeSet he')).le) _ (List.mem_map_of_mem he)
      have h2 := p.edges_subset_edgeSet he
      induction e with
      | _ u v =>
        exact ⟨h2, (dle u v h2).trans ((div_le_one hr).2 (h1.trans hp))⟩
    refine conn_of_walk (p.transfer H hE) (fun z hz => ?_) y (by rwa [Walk.support_transfer])
    rw [Walk.support_transfer] at hz
    exact Or.inr ⟨i, hi, p, hp, hz⟩
  have hx : ∀ i ≤ m, Conn H F (x 0) (x i) := by
    intro i
    induction i with
    | zero => exact fun _ => .refl
    | succ i ih =>
      intro hi
      obtain ⟨p, hp⟩ := exists_walk_of_weightedDist_le hlen hr.le (hstep i hi)
      exact (ih (by omega)).trans (hwalk i hi p hp _ p.end_mem_support)
  have hF0 : ∀ y ∈ F, Conn H F (x 0) y := by
    rintro y (rfl | ⟨i, hi, p, hp, hy⟩)
    · exact .refl
    · exact (hx i hi.le).trans (hwalk i hi p hp y hy)
  have hF : ∀ y ∈ F, ∀ z ∈ F, Conn H F y z := fun y hy z hz => (hF0 y hy).symm.trans (hF0 z hz)
  have hnear : ∀ y ∈ F, ∃ z, c z = c (x 0) ∧ ∃ n : ℤ, |ρ y - ρ z - 4 * n| ≤ 1 / 2 := by
    rintro y (rfl | ⟨i, hi, p, hp, hy⟩)
    · exact ⟨x 0, rfl, 0, by simp⟩
    · obtain ⟨p₁, p₂, rfl⟩ := Walk.mem_support_iff_exists_append.1 hy
      rw [walkLength_append] at hp
      by_cases h : walkLength len p₁ ≤ r / 2
      · obtain ⟨n, hn⟩ := residue_walk hρ dle p₁.reverse
        rw [walkLength_reverse] at hn
        exact ⟨x i, hcol i hi.le, n, hn.trans ((div_le_iff₀ hr).2 (by linarith))⟩
      · obtain ⟨n, hn⟩ := residue_walk hρ dle p₂
        exact ⟨x (i + 1), hcol _ hi, n, hn.trans ((div_le_iff₀ hr).2 (by linarith))⟩
  obtain ⟨t, -, ht⟩ := hc H (fun _ _ h => h) F ⟨_, h0⟩ hF (c (x 0)) hnear
  have h1 := diam_le (G := H) d0 ds dt zero_le_one hF (fun _ _ h => h.2) (bag t) (hcard t) ht h0
    ((hx m le_rfl).mem h0)
  have h2 : d (x 0) (x m) ≤ B := h1.trans (by push_cast; rw [hB]; linarith)
  have h3 : min (weightedDist G len (x 0) (x m)) M ≤ ENNReal.ofReal (B * r) :=
    (ENNReal.le_ofReal_iff_toReal_le (hMtop _ _) (by positivity)).2 ((div_le_iff₀ hr).1 h2)
  rcases min_le_iff.1 h3 with h4 | h4
  · exact h4
  · rw [hM, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
    linarith

end Weighted

/-! ## The lower bound of Remark 1 -/

section Hex

/-- The winding argument for the Hex theorem. Labels in `{0, 1, 2, 3}` on the square
`{0, …, n} × {0, …, n}`, with diagonals from `(i + 1, j)` to `(i, j + 1)`, cannot avoid opposite
labels on all edges and at the same time avoid `2`, `0`, `3`, `1` on the left, right, bottom and top
side. -/
lemma hex_labels (n : ℕ) (L : ℕ → ℕ → ℤ) (hL : ∀ i j, 0 ≤ L i j ∧ L i j ≤ 3)
    (h1 : ∀ i j, i < n → j ≤ n → L (i + 1) j - L i j ≠ 2 ∧ L (i + 1) j - L i j ≠ -2)
    (h2 : ∀ i j, i ≤ n → j < n → L i (j + 1) - L i j ≠ 2 ∧ L i (j + 1) - L i j ≠ -2)
    (h3 : ∀ i j, i < n → j < n → L i (j + 1) - L (i + 1) j ≠ 2 ∧ L i (j + 1) - L (i + 1) j ≠ -2)
    (left : ∀ j ≤ n, L 0 j ≠ 2) (right : ∀ j ≤ n, L n j ≠ 0) (bottom : ∀ i ≤ n, L i 0 ≠ 3)
    (top : ∀ i ≤ n, L i n ≠ 1) : False := by
  -- the step between the labels of the ends of an edge
  have hδ : ∀ a b : ℤ, ∃ δ : ℤ, (0 ≤ a ∧ a ≤ 3) → (0 ≤ b ∧ b ≤ 3) → b - a ≠ 2 → b - a ≠ -2 →
      (-1 ≤ δ ∧ δ ≤ 1) ∧ ∃ q : ℤ, b - a = δ + 4 * q := by
    intro a b
    by_cases h : 0 ≤ a ∧ a ≤ 3 ∧ 0 ≤ b ∧ b ≤ 3 ∧ b - a ≠ 2 ∧ b - a ≠ -2
    · by_cases h' : b - a = 3
      · exact ⟨-1, fun _ _ _ _ => ⟨by omega, 1, by omega⟩⟩
      · by_cases h'' : b - a = -3
        · exact ⟨1, fun _ _ _ _ => ⟨by omega, -1, by omega⟩⟩
        · exact ⟨b - a, fun _ _ _ _ => ⟨by omega, 0, by omega⟩⟩
    · exact ⟨0, fun h1 h2 h3 h4 => absurd ⟨h1.1, h1.2, h2.1, h2.2, h3, h4⟩ h⟩
  choose δ hδ using hδ
  -- lift the labels to integers
  let R : ℕ → ℤ := fun i => Nat.rec (L 0 0) (fun i r => r + δ (L i 0) (L (i + 1) 0)) i
  let h : ℕ → ℕ → ℤ := fun i j => Nat.rec (R i) (fun j r => r + δ (L i j) (L i (j + 1))) j
  have hv : ∀ i j, h i (j + 1) = h i j + δ (L i j) (L i (j + 1)) := fun _ _ => rfl
  have hR : ∀ i, h (i + 1) 0 = h i 0 + δ (L i 0) (L (i + 1) 0) := fun _ => rfl
  have h00 : h 0 0 = L 0 0 := rfl
  have δv := fun i j (hi : i ≤ n) (hj : j < n) =>
    hδ (L i j) (L i (j + 1)) (hL _ _) (hL _ _) (h2 i j hi hj).1 (h2 i j hi hj).2
  have δh := fun i j (hi : i < n) (hj : j ≤ n) =>
    hδ (L i j) (L (i + 1) j) (hL _ _) (hL _ _) (h1 i j hi hj).1 (h1 i j hi hj).2
  have δd := fun i j (hi : i < n) (hj : j < n) =>
    hδ (L (i + 1) j) (L i (j + 1)) (hL _ _) (hL _ _) (h3 i j hi hj).1 (h3 i j hi hj).2
  clear_value h
  have hh : ∀ i j, i < n → j ≤ n → h (i + 1) j = h i j + δ (L i j) (L (i + 1) j) := by
    intro i j hi hj
    induction j with
    | zero => exact hR i
    | succ j ih =>
      have e := ih (by omega)
      have e1 := hv i j
      have e2 := hv (i + 1) j
      obtain ⟨b1, q1, f1⟩ := δv i j hi.le hj
      obtain ⟨b2, q2, f2⟩ := δv (i + 1) j hi hj
      obtain ⟨b3, q3, f3⟩ := δh i j hi (by omega)
      obtain ⟨b4, q4, f4⟩ := δh i (j + 1) hi hj
      obtain ⟨b5, q5, f5⟩ := δd i j hi hj
      omega
  have h4 : ∀ i j, i ≤ n → j ≤ n → ∃ q : ℤ, h i j = L i j + 4 * q := by
    intro i j hi hj
    induction j with
    | zero =>
      induction i with
      | zero => exact ⟨0, by omega⟩
      | succ i ih =>
        obtain ⟨q, hq⟩ := ih (by omega)
        obtain ⟨b, q', hq'⟩ := δh i 0 hi (by omega)
        exact ⟨q - q', by rw [hR]; omega⟩
    | succ j ih =>
      obtain ⟨q, hq⟩ := ih (by omega)
      obtain ⟨b, q', hq'⟩ := δv i j hi hj
      exact ⟨q - q', by rw [hv]; omega⟩
  have hb : ∀ i ≤ n, 0 ≤ h i 0 ∧ h i 0 ≤ 2 := by
    intro i hi
    induction i with
    | zero => have := hL 0 0; have := bottom 0 hi; omega
    | succ i ih =>
      have := ih (by omega)
      have := hR i
      have := bottom (i + 1) hi
      have := hL (i + 1) 0
      obtain ⟨q, hq⟩ := h4 (i + 1) 0 hi (by omega)
      obtain ⟨b, -⟩ := δh i 0 hi (by omega)
      omega
  have hr : ∀ j ≤ n, 1 ≤ h n j ∧ h n j ≤ 3 := by
    intro j hj
    induction j with
    | zero =>
      have := hb n le_rfl
      have := right 0 hj
      have := hL n 0
      obtain ⟨q, hq⟩ := h4 n 0 le_rfl hj
      omega
    | succ j ih =>
      have := ih (by omega)
      have := hv n j
      have := right (j + 1) hj
      have := hL n (j + 1)
      obtain ⟨q, hq⟩ := h4 n (j + 1) le_rfl hj
      obtain ⟨b, -⟩ := δv n j le_rfl hj
      omega
  have ht : ∀ i ≤ n, 2 ≤ h (n - i) n ∧ h (n - i) n ≤ 4 := by
    intro i hi
    induction i with
    | zero =>
      have := hr n le_rfl
      have := top n le_rfl
      have := hL n n
      obtain ⟨q, hq⟩ := h4 n n le_rfl le_rfl
      rw [Nat.sub_zero]; omega
    | succ i ih =>
      have h5 := ih (by omega)
      rw [show n - i = n - (i + 1) + 1 by omega] at h5
      have := hh (n - (i + 1)) n (by omega) le_rfl
      have := top (n - (i + 1)) (by omega)
      have := hL (n - (i + 1)) n
      obtain ⟨q, hq⟩ := h4 (n - (i + 1)) n (by omega) le_rfl
      obtain ⟨b, -⟩ := δh (n - (i + 1)) n (by omega) le_rfl
      omega
  have hl : ∀ j ≤ n, -1 ≤ h 0 j ∧ h 0 j ≤ 1 := by
    intro j hj
    induction j with
    | zero =>
      have := hL 0 0; have := bottom 0 hj; have := left 0 hj; omega
    | succ j ih =>
      have := ih (by omega)
      have := hv 0 j
      have := left (j + 1) hj
      have := hL 0 (j + 1)
      obtain ⟨q, hq⟩ := h4 0 (j + 1) (by omega) hj
      obtain ⟨b, -⟩ := δv 0 j (by omega) hj
      omega
  have h5 := ht n le_rfl
  have h6 := hl n le_rfl
  rw [Nat.sub_self] at h5
  have := top 0 (by omega)
  have := left n le_rfl
  have := hL 0 n
  obtain ⟨q, hq⟩ := h4 0 n (by omega) le_rfl
  omega

/-- A step to the right, up, or along a diagonal. -/
def Step {m : ℕ} (p q : Fin m × Fin m) : Prop :=
  (q.1.val = p.1.val + 1 ∧ q.2.val = p.2.val) ∨ (q.1.val = p.1.val ∧ q.2.val = p.2.val + 1) ∨
    (q.1.val = p.1.val + 1 ∧ p.2.val = q.2.val + 1)

/-- The `m × m` grid with one diagonal in each square, all in the same direction. -/
def triGrid (m : ℕ) : SimpleGraph (Fin m × Fin m) where
  Adj p q := Step p q ∨ Step q p
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun p h => by unfold Step at h; omega⟩

/-- The triangulated `m × m` grid has treewidth at most `m`. -/
lemma treewidth_triGrid_le {m : ℕ} (hm : 1 ≤ m) : treewidth (triGrid m) ≤ m := by
  rw [treewidth_le_iff]
  have hN : 0 < m * m := Nat.mul_pos hm hm
  let idx : Fin m × Fin m → ℕ := fun p => p.1.val * m + p.2.val
  have hidx : ∀ p, idx p < m * m := fun p => by
    have h1 : (p.1.val + 1) * m ≤ m * m := Nat.mul_le_mul_right _ p.1.2
    have h2 := p.2.2
    rw [Nat.succ_mul] at h1
    change p.1.val * m + p.2.val < _
    omega
  have hinj : Function.Injective idx := by
    intro p q h
    change p.1.val * m + p.2.val = q.1.val * m + q.2.val at h
    have h1 : p.1.val = q.1.val := by
      have := congrArg (· / m) h
      simpa [Nat.mul_add_div hm, mul_comm _ m, Nat.div_eq_of_lt p.2.2, Nat.div_eq_of_lt q.2.2]
        using this
    rw [h1] at h
    exact Prod.ext (Fin.ext h1) (Fin.ext (by omega))
  have hstep : ∀ p q, Step p q → idx p ≤ idx q ∧ idx q ≤ idx p + m := by
    intro p q h
    change p.1.val * m + p.2.val ≤ q.1.val * m + q.2.val ∧
      q.1.val * m + q.2.val ≤ p.1.val * m + p.2.val + m
    have h1 := p.2.2
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h, h', Nat.succ_mul]; omega
    · rw [h, h']; omega
    · rw [h, Nat.succ_mul]; omega
  refine ⟨Fin (m * m), inferInstance, ⟨pathGraph (m * m), isTree_pathGraph.2 hN.ne',
    fun t => Finset.univ.filter fun p => t.val ≤ idx p ∧ idx p ≤ t.val + m, fun p => ?_, ?_⟩, ?_⟩
  · have hp : (⟨idx p, hidx p⟩ : Fin (m * m)) ∈
        {t : Fin (m * m) | p ∈ Finset.univ.filter fun p => t.val ≤ idx p ∧ idx p ≤ t.val + m} := by
      simp
    have key : ∀ (n : ℕ) (t : {t : Fin (m * m) |
        p ∈ Finset.univ.filter fun p => t.val ≤ idx p ∧ idx p ≤ t.val + m}),
        idx p = t.1.val + n → ((pathGraph (m * m)).induce _).Reachable t ⟨_, hp⟩ := by
      intro n
      induction n with
      | zero =>
        intro t ht
        rw [show t = ⟨_, hp⟩ from Subtype.ext (Fin.ext ht.symm)]
      | succ n ih =>
        intro t ht
        have h1 := (Finset.mem_filter.1 t.2).2
        have h2 := hidx p
        let s : Fin (m * m) := ⟨t.1.val + 1, by omega⟩
        have hs : s ∈ {t : Fin (m * m) |
            p ∈ Finset.univ.filter fun p => t.val ≤ idx p ∧ idx p ≤ t.val + m} :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, by
            change t.1.val + 1 ≤ _ ∧ _ ≤ t.1.val + 1 + m; omega⟩
        refine Reachable.trans (Adj.reachable ?_) (ih ⟨s, hs⟩ (by
          change _ = t.1.val + 1 + n; omega))
        exact pathGraph_adj.2 (Or.inl rfl)
    have : Nonempty {t : Fin (m * m) |
        p ∈ Finset.univ.filter fun p => t.val ≤ idx p ∧ idx p ≤ t.val + m} := ⟨⟨_, hp⟩⟩
    have h : ∀ t : {t : Fin (m * m) |
        p ∈ Finset.univ.filter fun p => t.val ≤ idx p ∧ idx p ≤ t.val + m},
        ((pathGraph (m * m)).induce _).Reachable t ⟨_, hp⟩ := fun t => by
      have := (Finset.mem_filter.1 t.2).2
      exact key (idx p - t.1.val) t (by omega)
    exact ⟨fun a b => (h a).trans (h b).symm⟩
  · intro p q h
    rcases h with h | h
    · have := hstep p q h
      exact ⟨⟨idx p, hidx p⟩, by simp, by simp [this]⟩
    · have := hstep q p h
      exact ⟨⟨idx q, hidx q⟩, by simp [this], by simp⟩
  · intro t
    change (Finset.univ.filter fun p => t.val ≤ idx p ∧ idx p ≤ t.val + m).card ≤ m + 1
    rw [← Finset.card_image_of_injective _ hinj]
    refine (Finset.card_le_card (t := Finset.Icc t.val (t.val + m)) fun i hi => ?_).trans
      (by rw [Nat.card_Icc]; omega)
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hi
    exact Finset.mem_Icc.2 (Finset.mem_filter.1 hp).2

lemma exists_walk_of_conn {V : Type*} {G : SimpleGraph V} {K : Set V} {a b : V}
    (h : Conn G K a b) (ha : a ∈ K) : ∃ p : G.Walk a b, ∀ x ∈ p.support, x ∈ K := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨Walk.nil, by simpa using ha⟩
  | head h _ ih =>
    obtain ⟨p, hp⟩ := ih h.2.2
    refine ⟨Walk.cons h.1 p, fun x hx => ?_⟩
    rw [Walk.support_cons] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ha
    · exact hp x hx

/-- The Hex theorem for the triangulated grid: in every 2-coloring there is a path of color `true`
from the left to the right side or a path of color `false` from the bottom to the top side. -/
lemma hex {n : ℕ} (c : Fin (n + 1) × Fin (n + 1) → Bool) :
    (∃ a b, a.1.val = 0 ∧ b.1.val = n ∧ c a = true ∧ Conn (triGrid (n + 1)) {x | c x = true} a b) ∨
    ∃ a b, a.2.val = 0 ∧ b.2.val = n ∧ c a = false ∧
      Conn (triGrid (n + 1)) {x | c x = false} a b := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hlr, hbt⟩ := hcon
  let P : Fin (n + 1) × Fin (n + 1) → Prop := fun x =>
    ∃ a, a.1.val = 0 ∧ c a = true ∧ Conn (triGrid (n + 1)) {x | c x = true} a x
  let Q : Fin (n + 1) × Fin (n + 1) → Prop := fun x =>
    ∃ a, a.2.val = 0 ∧ c a = false ∧ Conn (triGrid (n + 1)) {x | c x = false} a x
  have hP : ∀ x y, (triGrid (n + 1)).Adj x y → c x = true → c y = true → P x → P y := by
    rintro x y h hx hy ⟨a, h1, h2, h3⟩
    exact ⟨a, h1, h2, h3.tail ⟨h, hx, hy⟩⟩
  have hQ : ∀ x y, (triGrid (n + 1)).Adj x y → c x = false → c y = false → Q x → Q y := by
    rintro x y h hx hy ⟨a, h1, h2, h3⟩
    exact ⟨a, h1, h2, h3.tail ⟨h, hx, hy⟩⟩
  let lab : Fin (n + 1) × Fin (n + 1) → ℤ := fun x =>
    if c x = true then (if P x then 0 else 2) else (if Q x then 1 else 3)
  have hval : ∀ x, (c x = true ∧ P x ∧ lab x = 0) ∨ (c x = true ∧ ¬P x ∧ lab x = 2) ∨
      (c x = false ∧ Q x ∧ lab x = 1) ∨ (c x = false ∧ ¬Q x ∧ lab x = 3) := by
    intro x
    by_cases h1 : c x = true
    · by_cases h2 : P x
      · exact Or.inl ⟨h1, h2, by simp only [lab, h1, h2, ite_true]⟩
      · exact Or.inr (Or.inl ⟨h1, h2, by simp only [lab, h1, h2, ite_true, ite_false]⟩)
    · rw [Bool.not_eq_true] at h1
      by_cases h2 : Q x
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, by simp [lab, h1, h2]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, by simp [lab, h1, h2]⟩))
  clear_value lab
  have hlab : ∀ x, 0 ≤ lab x ∧ lab x ≤ 3 := by
    intro x
    rcases hval x with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
  have hadj : ∀ x y, (triGrid (n + 1)).Adj x y → lab y - lab x ≠ 2 ∧ lab y - lab x ≠ -2 := by
    intro x y h
    rcases hval x with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
      rcases hval y with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
    case inl.inr.inl => exact absurd (hP x y h a1 b1 a2) b2
    case inr.inl.inl => exact absurd (hP y x h.symm b1 a1 b2) a2
    case inr.inr.inl.inr.inr.inr => exact absurd (hQ x y h a1 b1 a2) b2
    case inr.inr.inr.inr.inr.inl => exact absurd (hQ y x h.symm b1 a1 b2) a2
    all_goals omega
  let L : ℕ → ℕ → ℤ := fun i j =>
    if h : i < n + 1 ∧ j < n + 1 then lab (⟨i, h.1⟩, ⟨j, h.2⟩) else 0
  have hLe : ∀ i j (hi : i < n + 1) (hj : j < n + 1), L i j = lab (⟨i, hi⟩, ⟨j, hj⟩) :=
    fun i j hi hj => dite_eq_left ⟨hi, hj⟩
  refine hex_labels n L ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j
    by_cases h : i < n + 1 ∧ j < n + 1
    · rw [hLe i j h.1 h.2]; exact hlab _
    · simp only [L, dite_eq_right h]; norm_num
  · intro i j hi hj
    rw [hLe i j (by omega) (by omega), hLe (i + 1) j (by omega) (by omega)]
    exact hadj _ _ (Or.inl (Or.inl ⟨rfl, rfl⟩))
  · intro i j hi hj
    rw [hLe i j (by omega) (by omega), hLe i (j + 1) (by omega) (by omega)]
    exact hadj _ _ (Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · intro i j hi hj
    rw [hLe i (j + 1) (by omega) (by omega), hLe (i + 1) j (by omega) (by omega)]
    exact hadj _ _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  · intro j hj h
    rw [hLe 0 j (by omega) (by omega)] at h
    rcases hval (⟨0, by omega⟩, ⟨j, by omega⟩) with
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> try omega
    exact h2 ⟨_, rfl, h1, .refl⟩
  · intro j hj h
    rw [hLe n j (by omega) (by omega)] at h
    rcases hval (⟨n, by omega⟩, ⟨j, by omega⟩) with
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> try omega
    obtain ⟨a, h4, h5, h6⟩ := h2
    exact hlr ⟨a, _, h4, rfl, h5, h6⟩
  · intro i hi h
    rw [hLe i 0 (by omega) (by omega)] at h
    rcases hval (⟨i, by omega⟩, ⟨0, by omega⟩) with
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> try omega
    exact h2 ⟨_, rfl, h1, .refl⟩
  · intro i hi h
    rw [hLe i n (by omega) (by omega)] at h
    rcases hval (⟨i, by omega⟩, ⟨n, by omega⟩) with
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> try omega
    obtain ⟨a, h4, h5, h6⟩ := h2
    exact hbt ⟨a, _, h4, rfl, h5, h6⟩

/-- **Remark 1**, with `k - 1` in place of `k - 2`. For every `k ≥ 1` the triangulated `k × k` grid
has treewidth at most `k`, and each of its 2-colorings has a path of one color whose ends are at
distance at least `k - 1` in the grid. So the bound in Theorem 1 cannot be smaller than `k - 1`. -/
theorem lower_bound {k : ℕ} (hk : 1 ≤ k) :
    treewidth (triGrid k) ≤ k ∧ ∀ c : Fin k × Fin k → Bool,
      ∃ (u v : Fin k × Fin k) (p : (triGrid k).Walk u v),
        p.IsPath ∧ (∀ x ∈ p.support, c x = c u) ∧ ((k - 1 : ℕ) : ℕ∞) ≤ (triGrid k).edist u v := by
  refine ⟨treewidth_triGrid_le hk, fun c => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hlen : ∀ (u v : Fin (n + 1) × Fin (n + 1)) (p : (triGrid (n + 1)).Walk u v),
      v.1.val ≤ u.1.val + p.length ∧ v.2.val ≤ u.2.val + p.length := by
    intro u v p
    induction p with
    | nil => simp
    | cons h p ih =>
      rw [Walk.length_cons]
      rcases h with h | h <;> unfold Step at h <;> omega
  have main : ∀ (b : Bool) (u v : Fin (n + 1) × Fin (n + 1)), c u = b →
      Conn (triGrid (n + 1)) {x | c x = b} u v →
      (∀ p : (triGrid (n + 1)).Walk u v, n ≤ p.length) →
      ∃ (u v : Fin (n + 1) × Fin (n + 1)) (p : (triGrid (n + 1)).Walk u v),
        p.IsPath ∧ (∀ x ∈ p.support, c x = c u) ∧
          ((n + 1 - 1 : ℕ) : ℕ∞) ≤ (triGrid (n + 1)).edist u v := by
    intro b u v hu h hn
    obtain ⟨p, hp⟩ := exists_walk_of_conn h hu
    refine ⟨u, v, p.bypass, p.bypass_isPath, fun x hx =>
      (hp x (p.support_bypass_subset_support hx)).trans hu.symm, ?_⟩
    rw [edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨q, rfl⟩
    exact Nat.cast_le.2 (by simpa using hn q)
  rcases hex c with ⟨a, b, ha, hb, hc, h⟩ | ⟨a, b, ha, hb, hc, h⟩
  · exact main true a b hc h fun p => by have := (hlen a b p).1; omega
  · exact main false a b hc h fun p => by have := (hlen a b p).2; omega

end Hex

section Consequences

/-- The least number that works in Theorem 1 for all finite graphs (with vertices in `Type`) of
treewidth at most `k`. It is the function `f` of the source question. -/
noncomputable def optimalBound (k : ℕ) : ℕ :=
  sInf {b : ℕ | ∀ (V : Type) [Finite V] (G : SimpleGraph V), treewidth G ≤ k →
    ∃ c : V → Bool, ∀ u v (p : G.Walk u v), (∀ x ∈ p.support, c x = c u) → G.edist u v ≤ (b : ℕ∞)}

/-- The two bounds on the function `f` of the source question: `k - 1 ≤ f k ≤ 4 k ^ 2 + 3 k - 2`. -/
theorem optimalBound_bounds {k : ℕ} (hk : 1 ≤ k) :
    k - 1 ≤ optimalBound k ∧ optimalBound k ≤ 4 * k ^ 2 + 3 * k - 2 := by
  have h : 4 * k ^ 2 + 3 * k - 2 ∈ {b : ℕ | ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      treewidth G ≤ k → ∃ c : V → Bool, ∀ u v (p : G.Walk u v), (∀ x ∈ p.support, c x = c u) →
        G.edist u v ≤ (b : ℕ∞)} := fun V _ G hG => two_coloring_of_treewidth_le G hk hG
  refine ⟨?_, Nat.sInf_le h⟩
  obtain ⟨hw, hl⟩ := lower_bound hk
  obtain ⟨c, hc⟩ := Nat.sInf_mem ⟨_, h⟩ _ (triGrid k) hw
  obtain ⟨u, v, p, -, hp, huv⟩ := hl c
  exact Nat.cast_le.1 (huv.trans (hc u v p hp))

/-- Theorem 3 in terms of covers, which is the form used for the Assouad–Nagata dimension: at every
scale `r > 0` there are two families of vertex sets that together cover the graph, such that all
sets have diameter at most `(14 k ^ 2 + 13 k) r` and different sets of the same family are at
distance more than `r`. The constant does not depend on the graph or on `r`. -/
theorem weighted_cover {V : Type u} [Finite V] (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k)
    (hG : treewidth G ≤ k) (len : Sym2 V → ℝ) (hlen : ∀ e ∈ G.edgeSet, 0 < len e) {r : ℝ}
    (hr : 0 < r) :
    ∃ U : Bool → Set (Set V), (∀ v, ∃ b, ∃ s ∈ U b, v ∈ s) ∧
      (∀ b, ∀ s ∈ U b, ∀ x ∈ s, ∀ y ∈ s,
        weightedDist G len x y ≤ ENNReal.ofReal ((14 * k ^ 2 + 13 * k) * r)) ∧
      ∀ b, ∀ s ∈ U b, ∀ t ∈ U b, s ≠ t → ∀ x ∈ s, ∀ y ∈ t,
        ENNReal.ofReal r < weightedDist G len x y := by
  obtain ⟨c, hc⟩ := weighted_two_coloring G hk hG len hlen hr
  let R : V → V → Prop := fun x y => c x = c y ∧ weightedDist G len x y ≤ ENNReal.ofReal r
  have hsymm : ∀ {x y}, ReflTransGen R x y → ReflTransGen R y x := fun h => by
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact ReflTransGen.head ⟨h.1.symm, by rw [weightedDist_comm]; exact h.2⟩ ih
  have hcol : ∀ {x y}, ReflTransGen R x y → c y = c x := fun h => by
    induction h with
    | refl => rfl
    | tail _ h ih => exact h.1.symm.trans ih
  have hseq : ∀ {x y}, ReflTransGen R x y → ∃ (m : ℕ) (z : ℕ → V), z 0 = x ∧ z m = y ∧
      (∀ i ≤ m, c (z i) = c x) ∧
      ∀ i < m, weightedDist G len (z i) (z (i + 1)) ≤ ENNReal.ofReal r := by
    intro x y h
    induction h with
    | refl => exact ⟨0, fun _ => x, rfl, rfl, fun _ _ => rfl, fun i hi => absurd hi (by omega)⟩
    | @tail y w hxy h ih =>
      obtain ⟨m, z, h0, hm, h1, h2⟩ := ih
      refine ⟨m + 1, fun i => if i ≤ m then z i else w, by simp [h0], by simp, ?_, ?_⟩
      · intro i _
        by_cases hi : i ≤ m
        · simpa [hi] using h1 i hi
        · simpa [hi] using h.1.symm.trans (hcol hxy)
      · intro i hi
        rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with h' | rfl
        · simpa [h'.le, Nat.succ_le_of_lt h'] using h2 i h'
        · simpa [hm] using h.2
  refine ⟨fun b => {s | ∃ a, c a = b ∧ s = {x | ReflTransGen R a x}},
    fun v => ⟨c v, _, ⟨v, rfl, rfl⟩, ReflTransGen.refl⟩, ?_, ?_⟩
  · rintro b _ ⟨a, -, rfl⟩ x hx y hy
    obtain ⟨m, z, rfl, rfl, h1, h2⟩ := hseq ((hsymm hx).trans hy)
    exact hc m z h1 h2
  · rintro b _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ hne x hx y hy
    by_contra hxy
    have h : ReflTransGen R a a' := (hx.tail ⟨(hcol hx).trans
      (ha.trans (ha'.symm.trans (hcol hy).symm)), not_lt.1 hxy⟩).trans (hsymm hy)
    exact hne (Set.ext fun z => ⟨fun hz => (hsymm h).trans hz, fun hz => h.trans hz⟩)

/-- If all edges have length 1, then `weightedDist` and the usual distance have the same integer
bounds. So `weightedDist` extends the distance of Theorem 1. -/
lemma weightedDist_one_le_iff {V : Type*} [Finite V] (G : SimpleGraph V) (u v : V) (n : ℕ) :
    weightedDist G (fun _ => 1) u v ≤ ENNReal.ofReal n ↔ G.edist u v ≤ (n : ℕ∞) := by
  have h : ∀ p : G.Walk u v, walkLength (fun _ => 1) p = p.length := fun p => by simp [walkLength]
  constructor
  · intro h1
    obtain ⟨p, hp⟩ := exists_walk_of_weightedDist_le (fun _ _ => one_pos) (Nat.cast_nonneg n) h1
    rw [h] at hp
    exact (edist_le p).trans (Nat.cast_le.2 (Nat.cast_le.1 hp))
  · intro h1
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top n) h1)
    rw [← hp] at h1
    refine (weightedDist_le p).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [h]
    exact Nat.cast_le.2 (Nat.cast_le.1 h1)

end Consequences

end TreewidthWeakDiameter

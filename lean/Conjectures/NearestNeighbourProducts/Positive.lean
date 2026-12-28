import Conjectures.NearestNeighbourProducts.Placement
import Mathlib.Combinatorics.Pigeonhole

/-!
# The cases in which Conjecture 28 is true

* `hasWidthAtMost_nnGraph_one`: a `1`-nearest-neighbour graph has treewidth at most two;
* `hasWidthAtMost_nnGraph_line`: a `k`-nearest-neighbour graph on the line has treewidth at most
  `k`;
* `exists_nearestChoice`: a set of more than `k` points has a choice of `k` closest other points.
-/

namespace NearestNeighbourProducts

open SimpleGraph
open scoped Classical

/-! ## One neighbour -/

/-- The graph in which every vertex `x` is joined to `f x`. -/
def funGraph {V : Type*} (f : V → V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (y = f x ∨ x = f y)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- If every vertex chooses one vertex, then the treewidth is at most two. The proof eliminates a
vertex that is chosen by at most one other vertex. -/
lemma hasWidthAtMost_funGraph {V : Type*} (n : ℕ) : ∀ (S : Finset V), S.card = n → ∀ f : V → V,
    HasWidthAtMost ((funGraph f).induce (S : Set V)) 2 := by
  induction n with
  | zero =>
    intro S hS f
    exact hasWidthAtMost_of_card _ (by rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]; omega)
  | succ n ih =>
    intro S hS f
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨v, hv, hfib⟩ := Finset.exists_card_fiber_le_of_card_le_mul (s := S) (t := S) (f := f)
      (n := 1) hne (by omega)
    let f' : V → V := fun x => if f x = v then f v else f x
    let K : Finset V := (insert (f v) (S.filter fun x => f x = v)).filter fun x => x ∈ S.erase v
    have hmem : ∀ x, x ∈ K ↔ (x = f v ∨ (x ∈ S ∧ f x = v)) ∧ x ∈ S.erase v := by
      intro x; simp only [K, Finset.mem_filter, Finset.mem_insert]
    have h := HasWidthAtMost.eliminate (G := funGraph f') (G' := funGraph f) (S := S.erase v)
      (K := K) (v := v) (k := 2) (Finset.notMem_erase v S) (fun x hx => ((hmem x).1 hx).2)
      ?_ ?_ ?_ ?_ (ih _ (by rw [Finset.card_erase_of_mem hv]; omega) f')
    · have e : (insert v (S.erase v : Finset V) : Set V) = S := by
        rw [← Finset.coe_insert, Finset.insert_erase hv]
      rwa [e] at h
    · exact (Finset.card_filter_le _ _).trans ((Finset.card_insert_le _ _).trans (by omega))
    · intro x hx y hy hxy
      obtain ⟨hx1, -⟩ := (hmem x).1 hx
      obtain ⟨hy1, -⟩ := (hmem y).1 hy
      refine ⟨hxy, ?_⟩
      rcases hx1 with rfl | hx1 <;> rcases hy1 with rfl | hy1
      · exact absurd rfl hxy
      · right; simp [f', hy1.2]
      · left; simp [f', hx1.2]
      · exact absurd (Finset.card_le_one.1 hfib x (Finset.mem_filter.2 hx1) y
          (Finset.mem_filter.2 hy1)) hxy
    · intro x hx hvx
      refine (hmem x).2 ⟨?_, hx⟩
      exact hvx.2.imp id fun h => ⟨Finset.mem_of_mem_erase hx, h.symm⟩
    · intro x hx y hy hxy
      refine ⟨hxy.1, hxy.2.imp (fun h => ?_) fun h => ?_⟩
      · simp only [f']; rw [ite_eq_right]; exacts [h, h ▸ Finset.ne_of_mem_erase hy]
      · simp only [f']; rw [ite_eq_right]; exacts [h, h ▸ Finset.ne_of_mem_erase hx]

/-- A bound for the treewidth of the graph that is induced on all vertices holds for the graph. -/
lemma hasWidthAtMost_of_induce_univ {V : Type*} [Fintype V] {G H : SimpleGraph V} {k : ℕ}
    (hle : G ≤ H) (h : HasWidthAtMost (H.induce ((Finset.univ : Finset V) : Set V)) k) :
    HasWidthAtMost G k :=
  h.of_embedding (fun x => ⟨x, by simp⟩) (fun _ _ h => congrArg Subtype.val h) fun _ _ h => hle h

/-- A `1`-nearest-neighbour graph has treewidth at most two. -/
theorem hasWidthAtMost_nnGraph_one {d : ℕ} {P : Finset (Space d)} {N : P → Finset P}
    (hN : IsNearestChoice P 1 N) : HasWidthAtMost (nnGraph N) 2 := by
  choose f hf using fun p => Finset.card_eq_one.1 (hN p).2.1
  refine hasWidthAtMost_of_induce_univ (H := funGraph f) ?_
    (hasWidthAtMost_funGraph _ Finset.univ rfl f)
  rintro p q ⟨hne, h⟩
  refine ⟨hne, ?_⟩
  rwa [hf, hf, Finset.mem_singleton, Finset.mem_singleton] at h

/-! ## The line -/

section Line

variable {V : Type*} (x : V → ℝ)

/-- The elements of `S` that lie strictly between `a` and `b`. -/
noncomputable def between (S : Finset V) (a b : V) : Finset V :=
  S.filter fun z => (x a < x z ∧ x z < x b) ∨ (x b < x z ∧ x z < x a)

lemma between_comm (S : Finset V) (a b : V) : between x S a b = between x S b a := by
  unfold between; simp only [or_comm]

/-- Two points are joined if fewer than `k` points of `S` lie strictly between them. -/
def bandGraph (k : ℕ) (S : Finset V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ (between x S a b).card < k
  symm := ⟨fun a b h => ⟨h.1.symm, by rw [between_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma hasWidthAtMost_bandGraph (hx : Function.Injective x) (k n : ℕ) : ∀ S : Finset V, S.card = n →
    HasWidthAtMost ((bandGraph x k S).induce (S : Set V)) k := by
  induction n with
  | zero =>
    intro S hS
    exact hasWidthAtMost_of_card _ (by rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]; omega)
  | succ n ih =>
    intro S hS
    obtain ⟨v, hv, hmax⟩ := S.exists_max_image x (Finset.card_pos.1 (by omega))
    have hlt : ∀ z ∈ S.erase v, x z < x v := fun z hz =>
      lt_of_le_of_ne (hmax z (Finset.mem_of_mem_erase hz))
        fun h => Finset.ne_of_mem_erase hz (hx h)
    let K : Finset V := (S.erase v).filter fun z => (between x S z v).card < k
    have h := HasWidthAtMost.eliminate (G := bandGraph x k (S.erase v)) (G' := bandGraph x k S)
      (S := S.erase v) (K := K) (v := v) (k := k) (Finset.notMem_erase v S)
      (Finset.filter_subset _ _) ?_ ?_ ?_ ?_ (ih _ (by rw [Finset.card_erase_of_mem hv]; omega))
    · have e : (insert v (S.erase v : Finset V) : Set V) = S := by
        rw [← Finset.coe_insert, Finset.insert_erase hv]
      rwa [e] at h
    · rcases K.eq_empty_or_nonempty with hK | hK
      · rw [hK]; simp
      · obtain ⟨w, hw, hmin⟩ := K.exists_min_image x hK
        have h1 : K.erase w ⊆ between x S w v := by
          intro z hz
          have hzK := Finset.mem_of_mem_erase hz
          have hzS := (Finset.mem_filter.1 hzK).1
          refine Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase hzS, Or.inl ⟨?_, hlt z hzS⟩⟩
          exact lt_of_le_of_ne (hmin z hzK) fun h => Finset.ne_of_mem_erase hz (hx h.symm)
        have h2 := Finset.card_le_card h1
        have h3 := (Finset.mem_filter.1 hw).2
        rw [Finset.card_erase_of_mem hw] at h2
        omega
    · have key : ∀ a ∈ K, ∀ b ∈ K, x a < x b → (between x (S.erase v) a b).card < k := by
        intro a ha b hb hab
        refine lt_of_le_of_lt (Finset.card_le_card ?_) (Finset.mem_filter.1 ha).2
        intro z hz
        obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
        refine Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase hz1, Or.inl ⟨?_, hlt z hz1⟩⟩
        rcases hz2 with h | h
        · exact h.1
        · exact absurd (h.1.trans h.2) hab.not_gt
      intro a ha b hb hab
      refine ⟨hab, ?_⟩
      rcases lt_or_gt_of_ne fun h => hab (hx h) with h | h
      · exact key a ha b hb h
      · rw [between_comm]; exact key b hb a ha h
    · intro z hz hvz
      exact Finset.mem_filter.2 ⟨hz, by rw [between_comm]; exact hvz.2⟩
    · intro a _ b _ hab
      refine ⟨hab.1, lt_of_le_of_lt (Finset.card_le_card ?_) hab.2⟩
      exact Finset.filter_subset_filter _ (Finset.erase_subset _ _)

end Line

/-- A `k`-nearest-neighbour graph of points on the line has treewidth at most `k`. -/
theorem hasWidthAtMost_nnGraph_line {k : ℕ} {P : Finset (Space 1)} {N : P → Finset P}
    (hN : IsNearestChoice P k N) : HasWidthAtMost (nnGraph N) k := by
  let x : P → ℝ := fun p => (p : Space 1) 0
  have hdist : ∀ p q : P, dist (p : Space 1) q = |x p - x q| := by
    intro p q
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.dist_eq, sq_abs, Real.sqrt_sq_eq_abs]
  have hx : Function.Injective x := by
    intro p q h
    have h1 := hdist p q
    rw [h, sub_self, abs_zero] at h1
    exact Subtype.ext (dist_eq_zero.1 h1)
  refine hasWidthAtMost_of_induce_univ (H := bandGraph x k Finset.univ) ?_
    (hasWidthAtMost_bandGraph x hx k _ _ rfl)
  have key : ∀ p q, q ∈ N p → (between x Finset.univ p q).card < k := by
    intro p q hq
    obtain ⟨h1, h2, h3⟩ := hN p
    rw [← h2]
    refine Finset.card_lt_card ⟨fun z hz => ?_, fun h => ?_⟩
    · obtain ⟨-, hz⟩ := Finset.mem_filter.1 hz
      by_contra hzN
      have hzp : z ≠ p := by
        rintro rfl
        rcases hz with h | h
        · exact lt_irrefl _ h.1
        · exact lt_irrefl _ h.2
      have h4 := h3 q hq z hzp hzN
      rw [hdist, hdist] at h4
      rcases hz with ⟨h5, h6⟩ | ⟨h5, h6⟩
      · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at h4; linarith
      · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at h4; linarith
    · obtain ⟨-, h⟩ := Finset.mem_filter.1 (h hq)
      rcases h with h | h
      · exact lt_irrefl _ h.2
      · exact lt_irrefl _ h.1
  rintro p q ⟨hne, h | h⟩
  · exact ⟨hne, key p q h⟩
  · exact ⟨hne, by rw [between_comm]; exact key q p h⟩

/-! ## Existence of choices -/

/-- A set of more than `k` points has a choice of `k` closest other points for every point. -/
theorem exists_nearestChoice {d k : ℕ} (P : Finset (Space d)) (h : k < P.card) :
    ∃ N, IsNearestChoice P k N := by
  have key : ∀ (p : P) (j : ℕ), j < P.card → ∃ M : Finset P, p ∉ M ∧ M.card = j ∧
      ∀ q ∈ M, ∀ l, l ≠ p → l ∉ M → dist (p : Space d) q ≤ dist (p : Space d) l := by
    intro p j
    induction j with
    | zero => exact fun _ => ⟨∅, by simp, rfl, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨M, h1, h2, h3⟩ := ih (by omega)
      have hne : (Finset.univ \ insert p M).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_insert_of_notMem h1, Finset.card_univ, Fintype.card_coe]
        omega
      obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image _ (fun z : P => dist (p : Space d) z) hne
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or] at hz hmin
      refine ⟨insert z M, ?_, by rw [Finset.card_insert_of_notMem hz.2, h2], ?_⟩
      · rw [Finset.mem_insert, not_or]; exact ⟨Ne.symm hz.1, h1⟩
      · intro q hq l hl hlM
        rw [Finset.mem_insert, not_or] at hlM
        rcases Finset.mem_insert.1 hq with rfl | hq
        · exact hmin l ⟨hl, hlM.2⟩
        · exact h3 q hq l hl hlM.2
  choose N hN using fun p => key p k h
  exact ⟨N, hN⟩

end NearestNeighbourProducts

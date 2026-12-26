import StarPack
import StarRows
import StarAvoid
import StarRoutes

/-! # Greedy embedding from rows that work in one order

In each prefix fiber the candidate rows have a density margin proportional
to the number of remaining levels. At each step we avoid the subtrees of
earlier siblings and retain that margin in some one-coordinate refinement.
-/

namespace Stars
open Finset

variable {r : ℕ} {A : Type*} [DecidableEq A]

private def Uses (l : List (Fin r)) (i : ℕ) (X : Finset (Fin r → A))
    (U : Finset A) : Prop :=
  ∀ u ∈ U, ∃ z ∈ X, ∃ j ∈ l.drop i, z j = u

private theorem build {E : Finset (Finset A)} {d : ℕ → ℕ} {R X : Finset (Fin r → A)}
    {l : List (Fin r)} {x : Fin r → A} {i k C : ℕ}
    (edges : ∀ x ∈ R, Function.Injective x ∧ univ.image x ∈ E)
    (col : A → Fin r) (partite : ∀ z ∈ R, ∀ y, col (z y) = y)
    (pos : ∀ j ∈ Ico 1 r, 0 < d j) (nd : l.Nodup) (all : l.toFinset = univ)
    (hx : x ∈ R) (size : i + k = r)
    (sub : X ⊆ fiber R (l.take i).toFinset x)
    (good : ∀ z ∈ X, LevelWorks R d C l z)
    (large : k*r*(fiber R (l.take i).toFinset x).card < C*X.card) :
    ∃ U, Branch E d k ((l.take i).toFinset.image x) U ∧ Uses l i X U ∧
      ∀ t ∈ l.drop i, (layer col t U).card ≤ nodeProduct d i (l.idxOf t + 1) := by
  induction k generalizing i X x with
  | zero =>
    have len : l.length = r := by
      rw [← List.toFinset_card_of_nodup nd, all, card_univ, Fintype.card_fin]
    refine ⟨∅, .leaf ?_, by simp [Uses, layer]⟩
    rw [List.take_of_length_le (by omega), all]
    exact (edges x hx).2
  | succ k ih =>
    have hi : i < r := by omega
    let P := (l.take i).toFinset.image x
    obtain ⟨y, hy, ins, tail, fresh, card⟩ := extend_prefix nd all hi (edges x hx).1
    change P.card = i at card
    let p := fun c : A × Finset A =>
      c.1 ∉ P ∧ c.1 ∉ c.2 ∧ Branch E d k (insert c.1 P) c.2 ∧ Uses l i X (used c)
    let b := fun t => blockProduct d (i+1) (l.idxOf t + 1)
    have level (t) (ht : t ∈ l.drop i) :
        fan d i * b t = nodeProduct d i (l.idxOf t + 1) := by
      obtain ⟨j,hj,eq⟩ := List.mem_drop_iff_getElem.mp ht
      have idx : l.idxOf t = i + j := by
        rw [← eq]
        exact nd.idxOf_getElem _ _
      rw [nodeProduct_head d (show i < l.idxOf t + 1 by omega),
        nodeProduct_eq d (Nat.succ_pos i)]
    have take (B : Finset A) (small : ∀ t, (layer col t B).card ≤ fan d i * b t)
        (split : 1 < fan d i ∨ B = ∅) :
        ∃ c, p c ∧ (∀ t, (layer col t (used c)).card ≤ b t) ∧ Disjoint (used c) B := by
      have unused : B = ∅ ∨ (1 ≤ i ∧ 1 < d i ∧ ∀ t ∈ l.drop i,
          (layer col t B).card ≤ blockProduct d i (l.idxOf t + 1)) := by
        rcases split with split | empty
        · have lo : 1 ≤ i := by
            by_contra! h
            have : i = 0 := by omega
            simp [fan, this] at split
          simp only [fan, ite_eq_right (show i ≠ 0 by omega)] at split
          exact Or.inr ⟨lo, split, fun t ht => (small t).trans_eq
            ((level t ht).trans (nodeProduct_eq d lo))⟩
        · exact Or.inl empty
      obtain ⟨Y, subY, avoid, largeY⟩ := level_remove_used col partite nd hi sub good large unused
      have inc : (l.take i).toFinset ⊆ (l.take (i+1)).toFinset := by
        rw [ins]
        exact subset_insert _ _
      obtain ⟨z, hz, next⟩ := prefix_density (subY.trans sub) inc largeY
      obtain ⟨hzR, agree⟩ := mem_fiber.mp (sub (subY hz))
      have eq : (l.take i).toFinset.image z = P := image_congr agree.symm
      have hzy : z y ∉ P := by
        rw [← eq]
        intro h
        obtain ⟨j, hj, e⟩ := mem_image.mp h
        exact fresh (mem_image_of_mem x ((edges z hzR).1 e ▸ hj))
      obtain ⟨U, branch, source, layers⟩ := ih hzR (show i + 1 + k = r by omega)
        (fiber_subset_of_prefix (subY.trans sub))
        (fun w hw => good w (subY (mem_fiber.mp hw).1)) next
      rw [ins, image_insert, eq] at branch
      have ct : (insert (z y) P).card = i + 1 := by rw [card_insert_of_notMem hzy, card]
      have depth : (insert (z y) P).card + k = r := by omega
      have notChild : z y ∉ U := fun h =>
        (mem_sdiff.mp (branch.support pos depth h)).2 (mem_insert_self _ _)
      have origin : Uses l i Y (insert (z y) U) := by
        intro u hu
        rcases mem_insert.mp hu with rfl | h
        · exact ⟨z, hz, y, hy, rfl⟩
        · obtain ⟨w, hw, j, hj, h⟩ := source u h
          exact ⟨w, (mem_fiber.mp hw).1, j, List.mem_toFinset.mp
            (tail (List.mem_toFinset.mpr hj)), h⟩
      refine ⟨(z y, U), ⟨hzy, notChild, branch, ?_⟩, ?_, ?_⟩
      · intro u hu
        obtain ⟨w, hw, j, hj, e⟩ := origin u hu
        exact ⟨w, subY hw, j, hj, e⟩
      · intro t
        change (layer col t (insert (z y) U)).card ≤ b t
        by_cases later : t ∈ l.drop (i+1)
        · have diff : y ≠ t := by
            intro h
            have nodup : (l.take (i+1) ++ l.drop (i+1)).Nodup := by simpa using nd
            have inFirst : y ∈ l.take (i+1) :=
              List.mem_toFinset.mp (by rw [ins]; exact mem_insert_self _ _)
            exact (List.nodup_append.mp nodup).2.2 y inFirst t later h
          have same : layer col t (insert (z y) U) = layer col t U := by
            simp [layer, filter_insert, partite z hzR, diff]
          rw [same]
          exact (layers t later).trans_eq (nodeProduct_eq d (Nat.succ_pos i))
        · have empty : layer col t (insert (z y) U) ⊆ {z y} := by
            intro v hv
            obtain ⟨mem, color⟩ := mem_filter.mp hv
            rcases mem_insert.mp mem with h | h
            · exact mem_singleton.mpr h
            obtain ⟨w, hw, j, hj, rfl⟩ := source v h
            have wr := (mem_fiber.mp (sub (subY (mem_fiber.mp hw).1))).1
            rw [partite w wr] at color
            exact (later (color ▸ hj)).elim
          have bound := card_le_card empty
          rw [card_singleton] at bound
          have len : l.length = r := by
            rw [← List.toFinset_card_of_nodup nd, all, card_univ, Fintype.card_fin]
          have mem : t ∈ l := List.mem_toFinset.mp (by rw [all]; exact mem_univ _)
          have idx := List.idxOf_lt_length_iff.mpr mem
          exact bound.trans (blockProduct_pos pos (by omega) (by omega))
      · apply disjoint_left.mpr
        intro u hu
        obtain ⟨w, hw, j, hj, rfl⟩ := origin u hu
        exact avoid w hw j hj
    obtain ⟨D, count, ok, apart, budget⟩ := layer_pack col p (fan d i) b take
    refine ⟨D.biUnion used, .step D (by rw [← card] at count; exact count)
      (fun c hc => ⟨(ok c hc).1, (ok c hc).2.1⟩) apart (fun c hc => (ok c hc).2.2.1),
      ?_, fun t ht => (budget t).trans_eq (level t ht)⟩
    intro u hu
    obtain ⟨c, hc, h⟩ := mem_biUnion.mp hu
    exact (ok c hc).2.2.2 u h

/-- A margin of one density unit per level suffices. -/
def workingFactor (r : ℕ) := (r*r+1) * (2*r.factorial)

theorem embedding {E : Finset (Finset A)} {d : ℕ → ℕ} {R X : Finset (Fin r → A)}
    {l : List (Fin r)} (edges : ∀ x ∈ R, Function.Injective x ∧ univ.image x ∈ E)
    (col : A → Fin r) (partite : ∀ z ∈ R, ∀ y, col (z y) = y)
    (pos : ∀ j ∈ Ico 1 r, 0 < d j) (ne : R.Nonempty)
    (nd : l.Nodup) (all : l.toFinset = univ) (sub : X ⊆ R)
    (good : ∀ z ∈ X, LevelWorks R d (workingFactor r) l z)
    (many : R.card ≤ 2*r.factorial*X.card) : HasStar E r d := by
  obtain ⟨x, hx⟩ := ne
  have eq : fiber R (l.take 0).toFinset x = R := by
    ext z
    simp [mem_fiber, Agree]
  have large : r*r*(fiber R (l.take 0).toFinset x).card < workingFactor r*X.card := by
    rw [eq, workingFactor, mul_assoc (r*r+1)]
    have step := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (r*r))
      (card_pos.mpr (show R.Nonempty from ⟨x, hx⟩))
    exact step.trans_le (Nat.mul_le_mul_left _ many)
  obtain ⟨U, b, _⟩ := build edges col partite pos nd all hx (Nat.zero_add r) (by rw [eq]; exact sub) good large
  exact ⟨U, by simpa using b⟩

end Stars

import SuffixPowers

/-!
# A cardinality bound for obstructing relations

For the conditional support reduction in reduction.md, the suffix at
split i needs threshold D(i,r). Every test ending earlier has a threshold
at most this large. The three alternatives below are the initial term,
a suffix volume and a comparison raised to an adjacent gap.
-/

namespace Stars
open Finset

private theorem chain_of_adjacent {P : ℕ → ℕ → Prop} (L : List ℕ)
    (h : ∀ i j, List.IsInfix [i,j] L → P i j) : L.IsChain P := by
  induction L with
  | nil => exact .nil
  | cons i rest ih =>
    cases rest with
    | nil => exact .singleton _
    | cons j tail =>
      exact .cons_cons (h i j ⟨[],tail,rfl⟩) (ih fun a b adj => h a b (List.infix_cons adj))

variable {V A : Type*} [DecidableEq V] [Fintype V] [DecidableEq A] [Fintype A]

/-- The three natural-number alternatives for a finite obstructing relation. -/
theorem obstruction_bound (R : Finset (V → A)) (r n : ℕ) (d : ℕ → ℕ) (a : ℕ)
    (tail : List ℕ) (hr : Fintype.card V = r) (size : Fintype.card A ≤ n)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (sorted : (a :: tail).Pairwise (· < ·))
    (active : ∀ k, k ∈ a :: tail ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (small : blockProduct d a r ≤ n) (obs : Obstructing R d) :
    let p := min (a + 1) (r - a)
    R.card ≤ n ^ (r - p) * blockProduct d a r ^ p ∨
    (∃ i ∈ a :: tail, R.card ≤ n ^ i * blockProduct d i r ^ (r - i)) ∨
    ∃ i j, List.IsInfix [i,j] (a :: tail) ∧
      R.card ^ (j - i) * d i ^ (r - i - 1) ≤ (n ^ (r - 1) * blockProduct d i r) ^ (j - i) := by
  let p := min (a + 1) (r - a)
  have ha := (active a).mp (by simp)
  have aq := blockProduct_pos pos ha.1 (le_refl r)
  dsimp only
  by_contra bad
  have large : n ^ (r - p) * blockProduct d a r ^ p < R.card :=
    lt_of_not_ge fun le => bad (.inl le)
  have ne : R.Nonempty := card_pos.mp ((Nat.zero_le _).trans_lt large)
  let level (i : ℕ) := (r - i, blockProduct d i r)
  have steps : ((a :: tail).map level).IsChain (RelationStep r n R.card) := by
    rw [List.isChain_map]
    apply chain_of_adjacent
    intro i j adj
    have ij : i < j := by simpa using sorted.sublist adj.sublist
    have mem : i ∈ a :: tail := adj.subset (by simp)
    have hi := (active i).mp mem
    have hj := (active j).mp (adj.subset (by simp))
    have ai : a ≤ i := by
      rcases List.mem_cons.mp mem with rfl | inTail
      · exact le_rfl
      exact ((List.pairwise_cons.mp sorted).1 i inTail).le
    have qn : blockProduct d i r ≤ n := calc
      _ ≤ blockProduct d a i * blockProduct d i r :=
        Nat.le_mul_of_pos_left _ (blockProduct_pos pos ha.1 hi.2.1.le)
      _ = blockProduct d a r := prod_Ico_consecutive d ai hi.2.1.le
      _ ≤ n := small
    exact power_step ij hj.2.1 (blockProduct_pos pos hj.1 le_rfl)
      (Nat.zero_lt_of_lt hi.2.2) (adjacent_product pos sorted active adj) qn
      (lt_of_not_ge fun le => bad (.inr (.inl ⟨i,mem,le⟩)))
      (lt_of_not_ge fun le => bad (.inr (.inr ⟨i,j,adj,le⟩)))
  have first := volume_log_lt (aq.trans_le small) aq (show p ≤ r by unfold p; omega) large
  obtain ⟨l, nd, enum, good⟩ :=
    relation_order R ne n size (level a) (tail.map level)
      (by rw [hr]; exact Nat.sub_le _ _)
      (by simpa only [hr, level, Nat.sub_sub_self ha.2.1.le] using first)
      (by rw [hr]; exact steps)
  obtain ⟨i,j,lo,ij,jr,split,y,entry,limit⟩ := obs l nd enum
  rw [hr] at jr
  have hi := (active i).mpr ⟨lo,ij.trans_le jr,split⟩
  have later : y ∈ l.drop i := by
    apply List.mem_of_getElem? (i := j - 1 - i)
    rw [List.getElem?_drop, show i + (j - 1 - i) = j - 1 by omega, entry]
  have high := (good (level i) (List.mem_map_of_mem (f := level) hi)).2
  simp only [level, hr, Nat.sub_sub_self (ij.le.trans jr)] at high
  obtain ⟨x,hx,many⟩ := high y later
  have le : blockProduct d i j ≤ blockProduct d i r := calc
    _ ≤ blockProduct d i j * blockProduct d j r :=
      Nat.le_mul_of_pos_right _ (blockProduct_pos pos (lo.trans ij.le) le_rfl)
    _ = _ := prod_Ico_consecutive d ij.le jr
  exact many.not_ge ((limit x hx).trans le)

end Stars

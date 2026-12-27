import StarMaxima

/-!
# A greedy interval bound for obstructing relations

At each step choose a coordinate minimizing its largest conditional support.
The target of an obstruction is still available throughout its interval.
Consequently every step there has cost at most the same branching product.
Counting projections and applying the finite reduction gives a bound on
star-free families in arbitrary uniformity.
-/

namespace Stars
open Finset

variable {V A : Type*} [DecidableEq A]

/-- Maximum support over the prefixes that actually occur. -/
def peak (R : Finset (V → A)) (S : Finset V) (y : V) : ℕ :=
  R.sup fun x => ((fiber R S x).image fun z => z y).card

theorem peak_mono (R : Finset (V → A)) {S T : Finset V} (sub : S ⊆ T) (y : V) :
    peak R T y ≤ peak R S y := by
  refine Finset.sup_le fun x hx => le_trans ?_ (Finset.le_sup hx)
  apply card_le_card
  apply image_subset_image
  intro z hz
  obtain ⟨hr, agree⟩ := mem_fiber.mp hz
  exact mem_fiber.mpr ⟨hr, agree.mono sub⟩

variable [DecidableEq V]

/-- Enumerate the remaining coordinates T, starting with S already known. -/
theorem greedy_order (R : Finset (V → A)) (S T : Finset V) :
    ∃ l : List V, l.Nodup ∧ l.toFinset = T ∧
      ∀ k z, l[k]? = some z → ∀ y ∈ l.drop k,
        peak R (S ∪ (l.take k).toFinset) z ≤ peak R (S ∪ (l.take k).toFinset) y := by
  induction T using Finset.strongInductionOn generalizing S with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | ne
    · exact ⟨[], by simp⟩
    obtain ⟨x, hx, best⟩ := exists_min_image T (peak R S) ne
    obtain ⟨l, nd, rows, good⟩ := ih (T.erase x) (erase_ssubset hx) (insert x S)
    have fresh : x ∉ l := by rw [← List.mem_toFinset, rows]; exact notMem_erase _ _
    have enum : (x :: l).toFinset = T := by rw [List.toFinset_cons, rows, insert_erase hx]
    refine ⟨x :: l, List.nodup_cons.mpr ⟨fresh, nd⟩, enum, ?_⟩
    intro k z hz y hy
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hz
      subst z
      have mem : y ∈ T := by rw [← enum, List.mem_toFinset]; exact hy
      simpa using best y mem
    | succ k =>
      rw [List.take_succ_cons, List.toFinset_cons, Finset.union_insert, ← Finset.insert_union]
      exact good k z hz y hy

def words (R : Finset (V → A)) (l : List V) : Finset (List A) :=
  R.image fun x => l.map x

/-- Each realized prefix has at most b extensions. -/
theorem words_step (R : Finset (V → A)) (l : List V) (y : V)
    {b : ℕ} (cost : peak R l.toFinset y ≤ b) :
    (words R (l ++ [y])).card ≤ (words R l).card * b := by
  let ext (p : List A) := (R.filter fun x => l.map x = p).image fun z => z y
  let next (p : List A) := (ext p).image fun a => p ++ [a]
  have cover : words R (l ++ [y]) ⊆ (words R l).biUnion next := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    exact mem_biUnion.mpr ⟨l.map x, mem_image_of_mem _ hx,
      mem_image.mpr ⟨x y, mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩, rfl⟩, by simp⟩⟩
  refine (card_le_card cover).trans (card_biUnion_le_card_mul _ _ _ ?_)
  intro p hp
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
  have sub : R.filter (fun z => l.map z = l.map x) ⊆ fiber R l.toFinset x := by
    intro z hz
    obtain ⟨hz, eq⟩ := mem_filter.mp hz
    exact mem_fiber.mpr ⟨hz, fun i hi => List.map_eq_map_iff.mp eq.symm i (List.mem_toFinset.mp hi)⟩
  exact card_image_le.trans ((card_le_card (image_subset_image sub)).trans
    ((Finset.sup_le_iff.mp cost) x hx))

/-- Multiply the step bound only across the specified interval. -/
theorem words_interval (R : Finset (V → A)) (l : List V) {i j b : ℕ}
    (ij : i ≤ j) (len : j ≤ l.length)
    (cost : ∀ k, i ≤ k → k < j → ∀ z, l[k]? = some z → peak R (l.take k).toFinset z ≤ b) :
    (words R (l.take j)).card ≤ (words R (l.take i)).card * b^(j-i) := by
  induction j, ij using Nat.le_induction with
  | base => simp
  | succ k ik ih =>
    have hk : k < l.length := len
    have step := words_step R (l.take k) l[k] (cost k ik (Nat.lt_succ_self _) _
      (List.getElem?_eq_getElem hk))
    have prior := ih hk.le (fun a ha lt => cost a ha (lt.trans (Nat.lt_succ_self k)))
    rw [List.take_succ_eq_append_getElem hk, Nat.succ_sub ik, pow_succ, ← Nat.mul_assoc]
    exact step.trans (Nat.mul_le_mul_right _ prior)

variable [Fintype A]

/-- Greedy choice after any prescribed first coordinate is enough.
The same product bounds every intervening step in the chosen order. -/
theorem greedy_test_bound [Fintype V] (R : Finset (V → A)) (r n : ℕ)
    (d : ℕ → ℕ) (hr : Fintype.card V = r) (size : Fintype.card A ≤ n)
    (obs : Obstructing R d) (l : List V) (nd : l.Nodup) (enum : l.toFinset = univ)
    (greedy : ∀ k, 1 ≤ k → ∀ z, l[k]? = some z → ∀ y ∈ l.drop k,
      peak R (l.take k).toFinset z ≤ peak R (l.take k).toFinset y) :
    ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ r ∧ 1 < d i ∧
      R.card ≤ n^(r-(j-i)) * (min n (blockProduct d i j))^(j-i) ∧
      ∀ k, i ≤ k → k < j → ∀ z, l[k]? = some z →
        peak R (l.take k).toFinset z ≤ blockProduct d i j := by
  have len : l.length = r := by
    rw [← List.toFinset_card_of_nodup nd, enum, card_univ, hr]
  obtain ⟨i, j, lo, ij, jr, split, y, atY, limit⟩ := obs l nd enum
  rw [hr] at jr
  have cheap : peak R (l.take i).toFinset y ≤ blockProduct d i j :=
    Finset.sup_le limit
  have alphabet (S : Finset V) (z : V) : peak R S z ≤ n :=
    Finset.sup_le fun _ _ => (card_le_univ _).trans size
  let b := min n (blockProduct d i j)
  have costs (k : ℕ) (ik : i ≤ k) (kj : k < j) (z : V) (atZ : l[k]? = some z) :
      peak R (l.take k).toFinset z ≤ blockProduct d i j := by
    have remains : y ∈ l.drop k := by
      apply List.mem_of_getElem? (i := j-1-k)
      rw [List.getElem?_drop, show k+(j-1-k) = j-1 by omega, atY]
    have sub : (l.take i).toFinset ⊆ (l.take k).toFinset := by
      intro v hv
      exact List.mem_toFinset.mpr
        ((List.take_sublist_take_left ik).subset (List.mem_toFinset.mp hv))
    exact (greedy k (lo.trans ik) z atZ y remains).trans ((peak_mono R sub y).trans cheap)
  refine ⟨i, j, lo, ij, jr, split, ?_, costs⟩
  have middle : (words R (l.take j)).card ≤ (words R (l.take i)).card * b^(j-i) := by
    apply words_interval R l ij.le (by omega)
    exact fun k ik kj z atZ => le_min (alphabet _ _) (costs k ik kj z atZ)
  have start : (words R (l.take 0)).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨_, _, rfl⟩ := mem_image.mp hp
    obtain ⟨_, _, rfl⟩ := mem_image.mp hq
    simp
  have first : (words R (l.take i)).card ≤ n^i := by
    have h := words_interval R l (Nat.zero_le i) (by omega)
      (fun _ _ _ z _ => alphabet _ z)
    simpa using h.trans (Nat.mul_le_mul_right _ start)
  have last := words_interval R l jr len.ge (fun _ _ _ z _ => alphabet _ z)
  have full : (words R (l.take r)).card = R.card := by
    rw [List.take_of_length_le len.le]
    apply card_image_of_injective
    intro x z eq
    exact funext fun v => List.map_eq_map_iff.mp eq v
      (List.mem_toFinset.mp (by rw [enum]; exact mem_univ _))
  rw [full] at last
  refine last.trans ((Nat.mul_le_mul_right _
    (middle.trans (Nat.mul_le_mul_right _ first))).trans_eq ?_)
  rw [Nat.mul_right_comm, ← Nat.pow_add, show i + (r-j) = r-(j-i) by omega]

/-- For some active interval the branching product bounds the number of
choices at every step after the prefix through the target position. -/
theorem greedy_obstruction_bound [Fintype V] (R : Finset (V → A)) (r n : ℕ)
    (d : ℕ → ℕ) (hr : Fintype.card V = r) (size : Fintype.card A ≤ n)
    (obs : Obstructing R d) :
    ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ r ∧ 1 < d i ∧
      R.card ≤ n^(r-(j-i)) * (min n (blockProduct d i j))^(j-i) := by
  obtain ⟨l, nd, enum, greedy⟩ := greedy_order R ∅ univ
  simp only [Finset.empty_union] at greedy
  obtain ⟨i, j, lo, ij, hi, split, bound, _⟩ :=
    greedy_test_bound R r n d hr size obs l nd enum (fun k _ => greedy k)
  exact ⟨i, j, lo, ij, hi, split, bound⟩

/-- The same interval bound for a star-free uniform family, up to the
rank-dependent factor from the conditional support reduction. -/
theorem greedy_star_bound (E : Finset (Finset A)) (r n : ℕ) (d : ℕ → ℕ)
    (size : Fintype.card A ≤ n) (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (split : ∃ i ∈ Ico 1 r, 1 < d i) (uniform : Uniform E r) (free : ¬ HasStar E r d) :
    ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ r ∧ 1 < d i ∧
      E.card ≤ upperFactor r * (n^(r-(j-i)) * (min n (blockProduct d i j))^(j-i)) := by
  obtain ⟨a, ha, many⟩ := split
  obtain ⟨lo, hi⟩ := mem_Ico.mp ha
  rcases E.eq_empty_or_nonempty with empty | ne
  · exact ⟨a, a+1, lo, Nat.lt_succ_self _, hi, many, by simp [empty]⟩
  obtain ⟨R, obs, bound⟩ := extract_relation E d (by omega) pos uniform free ne
  obtain ⟨i, j, left, ij, right, active, count⟩ :=
    greedy_obstruction_bound R r n d (Fintype.card_fin r) size obs
  exact ⟨i, j, left, ij, right, active, bound.trans (Nat.mul_le_mul_left _ count)⟩

/-- Taking the maximum over all active intervals gives the displayed
relation bound without the cap on each branching product. -/
theorem greedy_relation_maximum (r n : ℕ) (d : ℕ → ℕ) :
    relationMaximum r n d ≤
      ((Ico 1 r).filter fun i => 1 < d i).sup fun i =>
        (Ioc i r).sup fun j => n^(r-(j-i)) * blockProduct d i j^(j-i) := by
  classical
  apply Finset.sup_le
  intro R hR
  obtain ⟨i, j, lo, ij, jr, active, bound⟩ :=
    greedy_obstruction_bound R r n d (Fintype.card_fin r) (Fintype.card_fin n).le
      (mem_filter.mp hR).2
  refine Finset.le_sup_of_le (b := i)
    (mem_filter.mpr ⟨mem_Ico.mpr ⟨lo, ij.trans_le jr⟩, active⟩) ?_
  refine Finset.le_sup_of_le (b := j) (mem_Ioc.mpr ⟨ij, jr⟩) ?_
  exact bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (min_le_right _ _) _))

end Stars

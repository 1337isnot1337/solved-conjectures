import WildRootDefs

/-! # Doubles on a five-set and their four-point supports -/

namespace WildFour.Factorization.Rooted
open Finset

variable {V C : Type*} [DecidableEq V] (F : Factorization V C) {S T Q : Finset V}

/-- Matching endpoints come in pairs, even inside a prescribed subset. -/
private theorem paired (c : C) (S : Finset V) : (F.ends S c).card % 2 = 0 := by
  suffices ∀ A : Finset V, (∀ x ∈ A, F.mate c x ∈ A) → A.card % 2 = 0 by
    apply this
    intro x hx
    rw [ends, mem_filter, F.invol]
    exact (mem_filter.mp hx).symm
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro closed
    rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    let y := F.mate c x
    have yx : y ≠ x := F.ne c x
    have hy := mem_erase.mpr ⟨yx, closed x hx⟩
    have sub := (erase_subset y (A.erase x)).trans_ssubset (erase_ssubset hx)
    have even := ih _ sub (by
      intro b hb
      obtain ⟨by', bx, ba⟩ := (show b ≠ y ∧ b ≠ x ∧ b ∈ A by simpa using hb)
      exact mem_erase.mpr ⟨(F.mate_inj c).ne bx, mem_erase.mpr
        ⟨fun e => by' ((F.invol c b).symm.trans (congrArg (F.mate c) e)), closed b ba⟩⟩)
    have := card_erase_add_one hy
    have := card_erase_add_one hx
    omega

variable [Fintype C]

private theorem support_eq (size : S.card = 5) (ht : T ∈ S.powersetCard 4) (c : C) :
    c ∈ F.doubles T ↔ F.ends S c = T := by
  obtain ⟨ts, four⟩ := mem_powersetCard.mp ht
  constructor
  · intro hc
    have all : F.ends T c = T :=
      eq_of_subset_of_card_le (filter_subset _ _) (by rw [(mem_filter.mp hc).2, four])
    have sub : T ⊆ F.ends S c := by
      intro x hx
      have h : x ∈ F.ends T c := all.symm ▸ hx
      exact mem_filter.mpr ⟨ts hx, ts (mem_filter.mp h).2⟩
    have := card_le_card (show F.ends S c ⊆ S from filter_subset _ _)
    have := paired F c S
    exact (eq_of_subset_of_card_le sub (by omega)).symm
  intro eq
  have all : F.ends T c = T := by
    apply Subset.antisymm (filter_subset _ _)
    intro x hx
    have endx : x ∈ F.ends S c := eq.symm ▸ hx
    apply mem_filter.mpr
    refine ⟨hx, ?_⟩
    rw [← eq, ends, mem_filter, F.invol]
    exact (mem_filter.mp endx).symm
  exact mem_filter.mpr ⟨mem_univ _, by rw [all, four]⟩

/-- Count doubles once, by the four vertices covered by the colour. -/
private theorem support_sum (size : S.card = 5) :
    ∑ T ∈ S.powersetCard 4, (F.doubles T).card = (F.doubles S).card := by
  have map : ∀ c ∈ F.doubles S, F.ends S c ∈ S.powersetCard 4 :=
    fun c hc => mem_powersetCard.mpr ⟨filter_subset _ _, (mem_filter.mp hc).2⟩
  have count := sum_fiberwise_of_maps_to map (fun _ => (1 : ℕ))
  simp only [← card_eq_sum_ones] at count
  refine Eq.trans (sum_congr rfl ?_) count
  intro T ht
  congr 1
  ext c
  rw [support_eq F size ht, mem_filter]
  exact ⟨fun eq => ⟨mem_filter.mpr ⟨mem_univ _, by rw [eq, (mem_powersetCard.mp ht).2]⟩,
    eq⟩, And.right⟩

private theorem doubles_bound (size : S.card = 5) : (F.doubles S).card ≤ 5 := by
  have h := sum_le_sum_of_subset_of_nonneg (subset_univ (F.doubles S))
    (f := fun c => (F.ends S c).card) (fun _ _ _ => Nat.zero_le _)
  rw [F.mass, size, sum_const_nat (m := 4) ?_] at h
  · omega
  exact fun _ hc => (mem_filter.mp hc).2

/-- If all ten edges are paired, each deletion leaves a double. Otherwise
the deleted vertex would have five distinct mates inside the five-set. -/
private theorem saturated (size : S.card = 5) (full : (F.doubles S).card = 5)
    (ht : T ∈ S.powersetCard 4) : 0 < (F.doubles T).card := by
  obtain ⟨sub, four⟩ := mem_powersetCard.mp ht
  obtain ⟨x, hx, out⟩ := exists_mem_notMem_of_card_lt_card (show T.card < S.card by omega)
  have eq : T = S.erase x := by
    exact eq_of_subset_of_card_le
      (fun a ha => mem_erase.mpr ⟨fun e => out (e ▸ ha), sub ha⟩)
      (by rw [card_erase_of_mem hx, size, four])
  by_contra! empty
  have map : Set.MapsTo (fun c => F.mate c x) ↑(F.doubles S) ↑(S.erase x) := by
    intro c hc
    apply mem_erase.mpr
    refine ⟨F.ne c x, ?_⟩
    by_contra no
    have same : F.ends S c = T := by
      rw [eq]
      apply eq_of_subset_of_card_le
      · intro a ha
        exact mem_erase.mpr ⟨fun e => no (e ▸ (mem_filter.mp ha).2), (mem_filter.mp ha).1⟩
      rw [(mem_filter.mp hc).2, card_erase_of_mem hx, size]
    exact (card_pos.mpr ⟨c, (support_eq F size ht c).mpr same⟩).not_ge empty
  have small := card_le_card_of_injOn _ map (F.colour_mate_inj x).injOn
  rw [full, card_erase_of_mem hx, size] at small
  omega

variable [Fintype V] (z : V)

private theorem occ_total (hq : Q ∈ (pool z).powersetCard 4) :
    occ F z Q + (F.doubles Q).card = (F.doubles (insert z Q)).card := by
  obtain ⟨sub, size⟩ := mem_powersetCard.mp hq
  have out : z ∉ Q := fun h => notMem_erase z univ (sub h)
  have five : (insert z Q).card = 5 := by rw [card_insert_of_notMem out, size]
  have dis : Disjoint (Q.powersetCard 4) ((Q.powersetCard 3).image (insert z)) := by
    apply disjoint_left.mpr
    intro T ht mem
    obtain ⟨A, _, rfl⟩ := mem_image.mp mem
    exact out ((mem_powersetCard.mp ht).1 (mem_insert_self _ _))
  have inj : Set.InjOn (fun T : Finset V => insert z T) ↑(Q.powersetCard 3) := by
    intro A ha B hb eq
    have na : z ∉ A := fun h => out ((mem_powersetCard.mp ha).1 h)
    have nb : z ∉ B := fun h => out ((mem_powersetCard.mp hb).1 h)
    simpa only [erase_insert na, erase_insert nb] using congrArg (fun T : Finset V => T.erase z) eq
  rw [← support_sum F five, powersetCard_succ_insert out 3, sum_union dis, sum_image inj,
    ← size, powersetCard_self, sum_singleton, add_comm]
  rfl

omit [Fintype V] in
private theorem occ_zero : (faces F z Q).card = 0 ↔ occ F z Q = 0 := by
  rw [faces, card_eq_zero, filter_eq_empty_iff, occ, sum_eq_zero_iff_of_nonneg
    (fun _ _ => Nat.zero_le _)]
  simp

omit [Fintype V] in
/-- The number of supported triples ignores multiplicities. -/
theorem faces_le : (faces F z Q).card ≤ occ F z Q := by
  rw [faces, card_filter, occ]
  apply sum_le_sum
  intro T _
  split <;> omega

private theorem all_faces (hq : Q ∈ (pool z).powersetCard 4)
    (full : occ F z Q + (F.doubles Q).card = 5) : (faces F z Q).card = 4 := by
  rw [occ_total F z hq] at full
  obtain ⟨sub, size⟩ := mem_powersetCard.mp hq
  have out : z ∉ Q := fun h => notMem_erase z univ (sub h)
  have five : (insert z Q).card = 5 := by rw [card_insert_of_notMem out, size]
  have yes (T : Finset V) (ht : T ∈ Q.powersetCard 3) : 0 < wt F z T := by
    obtain ⟨tq, three⟩ := mem_powersetCard.mp ht
    apply saturated F five full
    exact mem_powersetCard.mpr ⟨insert_subset_insert z tq,
      by rw [card_insert_of_notMem (fun h => out (tq h)), three]⟩
  rw [faces, filter_true_of_mem yes, card_powersetCard, size]
  decide

private theorem costs (h v q : ℕ) (le : q ≤ h) (zero : q = 0 ↔ h = 0)
    (cap : h + v ≤ 5) (sat : h + v = 5 → q = 4) :
    h * v ≤ 3 * (if 0 < q then v else 0) + (if q = 4 ∧ 0 < v then 1 else 0) ∧
    h * v ≤ 2 * (if 0 < q then v else 0) + (if q = 3 ∧ 0 < v then 1 else 0) +
      2 * (if q = 4 ∧ 0 < v then 1 else 0) + (h - q) := by
  by_cases small : h ≤ 2
  · by_cases hz : h = 0
    · simp [hz]
    rw [ite_eq_left (show 0 < q by omega)]
    have := Nat.mul_le_mul_right v small
    omega
  by_cases vz : v = 0
  · simp [vz]
  rw [show v = 1 by omega, mul_one]
  split_ifs <;> omega

/-- Two charges for simultaneous doubles through the root and off the root. -/
theorem local_bound (hq : Q ∈ (pool z).powersetCard 4) :
    (occ F z Q * (F.doubles Q).card ≤
      3 * (if 0 < (faces F z Q).card then (F.doubles Q).card else 0) +
      (if (faces F z Q).card = 4 ∧ 0 < (F.doubles Q).card then 1 else 0)) ∧
    (occ F z Q * (F.doubles Q).card ≤
      2 * (if 0 < (faces F z Q).card then (F.doubles Q).card else 0) +
      (if (faces F z Q).card = 3 ∧ 0 < (F.doubles Q).card then 1 else 0) +
      2 * (if (faces F z Q).card = 4 ∧ 0 < (F.doubles Q).card then 1 else 0) +
      (occ F z Q - (faces F z Q).card)) := by
  refine costs _ _ _ (faces_le F z) (occ_zero F z) ?_ (all_faces F z hq)
  rw [occ_total F z hq]
  obtain ⟨sub, size⟩ := mem_powersetCard.mp hq
  exact doubles_bound F (by rw [card_insert_of_notMem (fun h => notMem_erase z univ (sub h)), size])

omit [Fintype C] in
private theorem mem_fives : S ∈ F.rainbowFives univ ↔ S.card = 5 ∧
    ∀ c, (F.ends S c).card = 0 ∨ (F.ends S c).card = 2 := by
  classical
  rw [rainbowFives, mem_filter, mem_powersetCard, and_iff_right (subset_univ S)]

/-- No supported rooted triple and no ordinary double is exactly the
rainbow condition on the five-set formed by adjoining the root. -/
theorem rainbow_iff (hq : Q ∈ (pool z).powersetCard 4) :
    insert z Q ∈ F.rainbowFives univ ↔ (faces F z Q).card = 0 ∧ (F.doubles Q).card = 0 := by
  classical
  obtain ⟨sub, size⟩ := mem_powersetCard.mp hq
  have out : z ∉ Q := fun h => notMem_erase z univ (sub h)
  have five : (insert z Q).card = 5 := by rw [card_insert_of_notMem out, size]
  rw [mem_fives, and_iff_right five,
    occ_zero, ← Nat.add_eq_zero_iff, occ_total F z hq, doubles, card_eq_zero, filter_eq_empty_iff]
  constructor
  · intro rain c _
    specialize rain c
    omega
  · intro free c
    have := card_le_card (show F.ends (insert z Q) c ⊆ insert z Q from filter_subset _ _)
    have := paired F c (insert z Q)
    have := free (mem_univ c)
    omega

/-- Inserting z and deleting z give inverse bijections. -/
theorem clear_zero :
    clear F z 0 = ((F.rainbowFives univ).filter fun S => z ∈ S).card := by
  classical
  refine card_bij' (fun Q _ => insert z Q) (fun S _ => S.erase z) ?_ ?_ ?_ ?_
  · intro Q hq
    obtain ⟨ord, zero⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨(rainbow_iff F z ord).mpr zero, mem_insert_self _ _⟩
  · intro S hs
    obtain ⟨rain, hz⟩ := mem_filter.mp hs
    have size : S.card = 5 := ((mem_fives F).mp rain).1
    have ord : S.erase z ∈ (pool z).powersetCard 4 :=
      mem_powersetCard.mpr ⟨erase_subset_erase z (subset_univ _),
        by rw [card_erase_of_mem hz, size]⟩
    exact mem_filter.mpr ⟨ord, (rainbow_iff F z ord).mp (by rw [insert_erase hz]; exact rain)⟩
  · intro Q hq
    have sub := (mem_powersetCard.mp (mem_filter.mp hq).1).1
    exact erase_insert (fun h => notMem_erase z univ (sub h))
  · intro S hs
    exact insert_erase (mem_filter.mp hs).2

end WildFour.Factorization.Rooted

import StarNestedSelection
import StarNestedCost

/-!
# Two consecutive splits strictly before the middle

The two terms in the relation bound are attained by a restricted alphabet
and a cyclic sum as in trailing.md. Here we prove the upper bound, including
the first possible rank r = 2b + 1. We use the existing definitions of
obstruction and the two finite maxima.
-/

namespace Stars.Nested
open Finset

variable {r n a b : ℕ} {d : ℕ → ℕ} {R : Finset (Fin r → Fin n)}

private theorem product_bound (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : b = a+1)
    (active : ∀ k, k ∈ [a,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    {i j : ℕ} (ai : a ≤ i) (jr : j ≤ r) :
    blockProduct d i j ≤ d a * d b := by
  obtain ⟨lo, ar, _⟩ := (active a).mp (by simp)
  have br := ((active b).mp (by simp)).2.1
  have prod : blockProduct d a r = d a * d b := by
    have eq : ∏ k ∈ ({a,b} : Finset ℕ), d k = blockProduct d a r := by
      apply prod_subset
      · exact insert_subset_iff.mpr ⟨mem_Ico.mpr ⟨le_rfl, ar⟩,
          singleton_subset_iff.mpr (mem_Ico.mpr ⟨by omega, br⟩)⟩
      intro k hk other
      obtain ⟨ak, kr⟩ := mem_Ico.mp hk
      have one := pos k (mem_Ico.mpr ⟨lo.trans ak, kr⟩)
      by_contra ne
      have hit := (active k).mpr ⟨lo.trans ak, kr, by omega⟩
      exact other (by simpa using hit)
    rw [← eq, prod_insert (by simp [ab]), prod_singleton]
  rw [← prod]
  apply prod_le_prod_of_subset_of_one_le
  · intro k hk
    obtain ⟨ik, kj⟩ := mem_Ico.mp hk
    exact mem_Ico.mpr ⟨ai.trans ik, kj.trans_le jr⟩
  intro k hk _
  obtain ⟨ak, kr⟩ := mem_Ico.mp hk
  exact pos k (mem_Ico.mpr ⟨lo.trans ak, kr⟩)

/-- Place z just before the safe suffix S. A test cannot target any
point of S, so it must end at position b and have cost d a. -/
private theorem forced_cost (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : b = a+1)
    (active : ∀ k, k ∈ [a,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (obs : Obstructing R d) {S : Finset (Fin r)} (size : Sᶜ.card = b)
    (good : safe R (d a * d b) S) (z : Fin r) (hz : z ∈ Sᶜ) :
    peak R (Sᶜ.erase z) z ≤ d a := by
  let p := (Sᶜ.erase z).toList
  let l := p ++ z :: S.toList
  have len : p.length = a := by
    unfold p
    rw [length_toList, card_erase_of_mem hz, size, ab]
    omega
  have sep : p.Disjoint (z :: S.toList) := by
    intro x hx mem
    obtain ⟨ne, out⟩ := mem_erase.mp (mem_toList.mp hx)
    exact (mem_compl.mp out) (mem_toList.mp ((List.mem_cons.mp mem).resolve_left ne))
  have nd : l.Nodup := (nodup_toList _).append
    (List.nodup_cons.mpr ⟨fun h => (mem_compl.mp hz) (mem_toList.mp h), nodup_toList _⟩) sep
  have alt : l = (p ++ [z]) ++ S.toList := by simp [l]
  have pre : (p ++ [z]).toFinset = Sᶜ := by simp [p, insert_erase hz]
  have all : l.toFinset = univ := by
    rw [alt, List.toFinset_append, pre, toList_toFinset]
    ext x
    simp only [mem_union, mem_compl, mem_univ, iff_true]
    exact (Classical.em _).symm
  obtain ⟨i,j,lo,ij,jr,split,y,entry,test⟩ := obs l nd all
  rw [Fintype.card_fin] at jr
  have which : i = a ∨ i = b := by simpa using (active i).mpr ⟨lo, ij.trans_le jr, split⟩
  have limit : peak R (l.take i).toFinset y ≤ blockProduct d i j := Finset.sup_le test
  by_cases late : b < j
  · have prelen : (p ++ [z]).length = b := by simp [len, ab]
    have ys : y ∈ S := by
      have hd : y ∈ l.drop b := by
        apply List.mem_of_getElem? (i := j-1-b)
        rw [List.getElem?_drop, show b + (j-1-b) = j-1 by omega, entry]
      rw [alt, List.drop_left' prelen] at hd
      exact mem_toList.mp hd
    have sub : (l.take i).toFinset ⊆ Sᶜ := by
      have known : (l.take b).toFinset = Sᶜ := by rw [alt, List.take_left' prelen, pre]
      rw [← known]
      intro x hx
      exact List.mem_toFinset.mpr ((List.take_sublist_take_left (by omega : i ≤ b)).subset
        (List.mem_toFinset.mp hx))
    exact ((good y ys).not_ge ((peak_mono R sub y).trans
      (limit.trans (product_bound pos ab active (by omega) jr)))).elim
  have ia : i = a := by omega
  have jb : j = a+1 := by omega
  rw [jb, Nat.add_sub_cancel, show l = p ++ z :: S.toList from rfl,
    List.getElem?_append_right len.le, len, Nat.sub_self, List.getElem?_cons_zero,
    Option.some.injEq] at entry
  subst y
  rw [ia, jb, show l = p ++ z :: S.toList from rfl, List.take_left' len,
    show p.toFinset = Sᶜ.erase z from toList_toFinset _] at limit
  simpa [blockProduct, prod_Ico_succ_top] using limit

/-- A safe suffix forces all individual costs in its complement. If a
free b-set avoided that complement it could therefore be enlarged. -/
private theorem must_meet {I Z : Finset (Fin r)} {D A : ℕ}
    (free : ∀ T ⊆ I, T.Nonempty → ¬ safe R D T)
    (pieces : ∀ P : Finset (Fin r), P.card = I.card + 1 →
      ∃ T ⊆ P, T.Nonempty ∧ safe R D T)
    (ne : Z.Nonempty) (cheap : ∀ z ∈ Z, peak R (Z.erase z) z ≤ A) (ad : A ≤ D) :
    ¬ Disjoint I Z := by
  intro dis
  obtain ⟨z, hz⟩ := ne
  have fresh : z ∉ I := fun h => disjoint_left.mp dis h hz
  obtain ⟨T, sub, nt, good⟩ := pieces _ (card_insert_of_notMem fresh)
  by_cases zt : z ∈ T
  · have known : Z.erase z ⊆ Tᶜ := by
      intro y hy
      obtain ⟨yz, inside⟩ := mem_erase.mp hy
      exact mem_compl.mpr fun yt =>
        disjoint_left.mp dis ((mem_insert.mp (sub yt)).resolve_left yz) inside
    exact (good _ zt).not_ge ((peak_mono R known z).trans ((cheap _ hz).trans ad))
  apply free T _ nt good
  intro y hy
  exact (mem_insert.mp (sub hy)).resolve_left (fun eq => zt (eq ▸ hy))

/-- At consecutive levels a and b with 2b < r, the two prefix terms
give an upper bound for every obstructing relation. -/
theorem obstruction_bound (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : b = a+1)
    (active : ∀ k, k ∈ [a,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (rank : 2*b < r) (obs : Obstructing R d) :
    R.card ≤ max (n^(r-b-1) * (d a * d b)^(b+1))
      (n^(r-b) * (d a * d b)^(b-1) * d a) := by
  let D := d a * d b
  have ad : d a ≤ D := Nat.le_mul_of_pos_right _ ((active b).mp (by simp)).2.2.le
  have empty : safe R D ∅ := by simp [safe]
  have card : (univ : Finset (Fin r)).card = r := by simp
  have size (S : Finset (Fin r)) (hs : S.card = r-b) : Sᶜ.card = b := by
    rw [card_compl, Fintype.card_fin, hs]
    omega
  by_cases small : R.card ≤ n^(r-b-1) * D^(b+1)
  · exact small.trans (le_max_left _ _)
  have pieces (P : Finset (Fin r)) (count : P.card = b+1) :
      ∃ T ⊆ P, T.Nonempty ∧ safe R D T :=
    safe_piece (by rw [count, ← Nat.sub_sub]; exact not_le.mp small)
  -- Every (b+1)-set has a safe part, giving a suffix of size r-b.
  obtain ⟨S, _, hs, good⟩ := select_exact univ (r-b) (by omega) (safe R D) empty
    safe_union (fun P _ h => pieces P (by omega))
  have cheap := forced_cost pos ab active obs (size S hs) good
  -- Some b-set is free. Otherwise two nested members defeat obstruction.
  have free : ∃ I : Finset (Fin r), I.card = b ∧
      ∀ T ⊆ I, T.Nonempty → ¬ safe R D T := by
    by_contra! covered
    obtain ⟨U, _, hu, ok, z, hz, grow⟩ :=
      select_nested univ b (r-b) (by omega) (by omega) (safe R D) empty safe_union
        (fun P _ h => covered P h)
    have cost := forced_cost pos ab active obs (size U hu) ok z
      (mem_compl.mpr (mem_sdiff.mp hz).2)
    have high := grow z (mem_insert_self _ _)
    rw [compl_insert] at high
    exact high.not_ge (cost.trans ad)
  obtain ⟨I, hi, free⟩ := free
  have meet := must_meet free (fun P h => pieces P (by omega))
    (show Sᶜ.Nonempty from card_pos.mp (by rw [size S hs]; omega)) cheap ad
  have bound := replacement free meet cheap
  rw [hi] at bound
  exact bound.trans (le_max_right _ _)

/-- Upper bound for the actual finite maximum on r coordinates. -/
theorem relation_upper (n : ℕ) (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : b = a+1)
    (active : ∀ k, k ∈ [a,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (rank : 2*b < r) :
    relationMaximum r n d ≤ max (n^(r-b-1) * (d a * d b)^(b+1))
      (n^(r-b) * (d a * d b)^(b-1) * d a) := by
  classical
  apply Finset.sup_le
  intro R hR
  exact obstruction_bound pos ab active rank (mem_filter.mp hR).2

/-- Transfer the upper bound using the existing rank-dependent factor. -/
theorem star_upper (room : r ≤ n) (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : b = a+1)
    (active : ∀ k, k ∈ [a,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (rank : 2*b < r) :
    starMaximum r n d ≤ upperFactor r * max (n^(r-b-1) * (d a * d b)^(b+1))
      (n^(r-b) * (d a * d b)^(b-1) * d a) := by
  obtain ⟨lo, hi, split⟩ := (active a).mp (by simp)
  have bound := maxima_reduction r n d room pos ⟨a, mem_Ico.mpr ⟨lo, hi⟩, split⟩
  exact bound.1.trans (Nat.mul_le_mul_left _ (relation_upper n pos ab active rank))

end Stars.Nested

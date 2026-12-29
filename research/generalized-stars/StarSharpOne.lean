import StarSharpDefs

/-!
# Rows omitting at most one column

For a set of omitted columns, retain the rows that omit nothing outside it.
Choosing a representative for each column and padding with retained rows
bounds how many indices can remain. Averaging over all sets of a fixed
size gives the complementary lower bound, including all full rows.
-/
namespace Stars.Extras.Sharp
open Finset

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]
    {I : Finset V} {X : Finset ι} {C : ι → Finset V} {q j : ℕ}

/-- If each row omits at most one column, choosing one row for each
omission in S uses only rows whose omissions lie in S. -/
private theorem representatives (small : ∀ i ∈ X, (I ∩ C i).card ≤ 1)
    {S : Finset V} (sub : S ⊆ I ∩ X.biUnion C) :
    ∃ R ⊆ X.filter (fun i => I ∩ C i ⊆ S), R.card ≤ S.card ∧ S ⊆ R.biUnion C := by
  have one (x : S) : ∃ i ∈ X.filter (fun i => I ∩ C i ⊆ S), x.val ∈ C i := by
    obtain ⟨xi, hit⟩ := mem_inter.mp (sub x.property)
    obtain ⟨i, hi, xc⟩ := mem_biUnion.mp hit
    refine ⟨i, mem_filter.mpr ⟨hi, ?_⟩, xc⟩
    intro y hy
    have eq := card_le_one.mp (small i hi) _ hy _ (mem_inter.mpr ⟨xi, xc⟩)
    exact eq.symm ▸ x.property
  let f (x : S) := (one x).choose
  refine ⟨S.attach.image f, ?_, card_image_le.trans card_attach.le, ?_⟩
  · intro i hi
    obtain ⟨x, _, rfl⟩ := mem_image.mp hi
    exact (one x).choose_spec.1
  · intro x hx
    let z : S := ⟨x,hx⟩
    exact mem_biUnion.mpr ⟨f z, mem_image_of_mem _ (mem_attach _ z), (one z).choose_spec.2⟩

/-- Pad the representatives to the intersection size plus the shift.
If q more rows remain, the selection would succeed. -/
private theorem retained_bound (fail : ¬ ExtraRows I X C q (j+1))
    (small : ∀ i ∈ X, (I ∩ C i).card ≤ 1)
    {S : Finset V} (sub : S ⊆ I ∩ X.biUnion C) (fit : 2*S.card ≤ I.card+j+1) :
    (X.filter fun i => I ∩ C i ⊆ S).card + S.card ≤ I.card+q+j := by
  let K := X.filter fun i => I ∩ C i ⊆ S
  have kx : K ⊆ X := filter_subset _ _
  have size := card_sdiff_of_subset (sub.trans inter_subset_left)
  have low := card_le_card (sub.trans inter_subset_left)
  by_contra! large
  change I.card+q+j < K.card + S.card at large
  obtain ⟨R, rk, few, cover⟩ := representatives small sub
  change R ⊆ K at rk
  obtain ⟨Y, ry, yk, count⟩ := exists_subsuperset_card_eq rk
    (show R.card ≤ (I \ S).card + (j+1) by omega) (by omega)
  have avoid (i : ι) (hi : i ∈ K) : Disjoint (I \ S) (C i) := by
    refine disjoint_left.mpr fun x hx hit => ?_
    obtain ⟨xi, out⟩ := mem_sdiff.mp hx
    exact out ((mem_filter.mp hi).2 (mem_inter.mpr ⟨xi, hit⟩))
  have left : I \ Y.biUnion C = I \ S := by
    ext x
    constructor
    · intro hx
      obtain ⟨xi, out⟩ := mem_sdiff.mp hx
      refine mem_sdiff.mpr ⟨xi, fun hit => out ?_⟩
      obtain ⟨i, hi, xc⟩ := mem_biUnion.mp (cover hit)
      exact mem_biUnion.mpr ⟨i, ry hi, xc⟩
    · intro hx
      refine mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, ?_⟩
      intro hit
      obtain ⟨i, hi, xc⟩ := mem_biUnion.mp hit
      exact disjoint_left.mp (avoid i (yk hi)) hx xc
  obtain ⟨E, extra, eq⟩ := exists_subset_card_eq
    (show q ≤ (K \ Y).card by rw [card_sdiff_of_subset yk]; omega)
  apply fail
  refine ⟨Y, yk.trans kx, card_pos.mp (by omega), by rw [left, count], E, ?_, eq, ?_⟩
  · intro i hi
    obtain ⟨ik, out⟩ := mem_sdiff.mp (extra hi)
    exact mem_sdiff.mpr ⟨kx ik, out⟩
  · rw [left]
    exact fun i hi => avoid i (mem_sdiff.mp (extra hi)).1

omit [DecidableEq ι] in
/-- For each row, choose its omitted column, or any column if the row
is full. Every u-set containing this column
retains the row. Count pairs of u-sets and retained indices. -/
private theorem popular (small : ∀ i ∈ X, (I ∩ C i).card ≤ 1)
    {D : Finset V} (cover : ∀ i ∈ X, I ∩ C i ⊆ D)
    {u : ℕ} (pos : 1 ≤ u) (fit : u ≤ D.card) :
    ∃ S ⊆ D, S.card = u ∧
      X.card*u ≤ D.card*(X.filter fun i => I ∩ C i ⊆ S).card := by
  let P := powersetCard u D
  let K (S : Finset V) := X.filter fun i => I ∩ C i ⊆ S
  have count : P.card = D.card.choose u := card_powersetCard _ _
  have ne : 0 < P.card := count.symm ▸ Nat.choose_pos fit
  obtain ⟨S, hs, best⟩ := exists_max_image P (fun T => (K T).card) (card_pos.mp ne)
  obtain ⟨sub, size⟩ := mem_powersetCard.mp hs
  refine ⟨S, sub, size, ?_⟩
  have lower (i : ι) (hi : i ∈ X) :
      (D.card-1).choose (u-1) ≤ ∑ T ∈ P, if I ∩ C i ⊆ T then 1 else 0 := by
    obtain ⟨A, ia, ad, one⟩ := exists_subsuperset_card_eq (cover i hi) (small i hi)
      (pos.trans fit)
    rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_one]
    have exactCount := card_filter_powersetCard_subset A D u ad (one.trans_le pos)
    rw [one] at exactCount
    rw [← exactCount]
    apply card_le_card
    intro T ht
    obtain ⟨tp, inc⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨tp, ia.trans inc⟩
  have upper (T : Finset V) (ht : T ∈ P) :
      (∑ i ∈ X, if I ∩ C i ⊆ T then 1 else 0) ≤ (K S).card := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_one]
    exact best T ht
  have lo := sum_le_sum lower
  have hi := sum_le_sum upper
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, sum_comm] at lo
  rw [sum_const, nsmul_eq_mul, Nat.cast_id] at hi
  have identity : P.card * u = D.card * (D.card-1).choose (u-1) := by
    simpa only [count, Nat.choose_one_right] using Nat.choose_mul (n := D.card) pos
  apply Nat.le_of_mul_le_mul_left _ ne
  calc
    P.card * (X.card*u) = X.card * (P.card*u) := by ac_rfl
    _ = D.card * (X.card * (D.card-1).choose (u-1)) := by rw [identity]; ac_rfl
    _ ≤ D.card * (P.card * (K S).card) := Nat.mul_le_mul_left _ (lo.trans hi)
    _ = P.card * (D.card * (K S).card) := by ac_rfl

/-- The one-omission estimate, with j one less than the shift. -/
theorem one_omission (hj : 1 ≤ j) (many : I.card+q+j ≤ X.card)
    (fail : ¬ ExtraRows I X C q (j+1)) (bad : ¬ ∀ i ∈ X, Disjoint I (C i))
    (small : ∀ i ∈ X, I.card ≤ (I \ C i).card+1) :
    (I.card+X.card)*(I.card+j) ≤ 2*I.card*(I.card+q+j) := by
  let D := I ∩ X.biUnion C
  let u := (I.card+j+1)/2
  have small' (i : ι) (hi : i ∈ X) : (I ∩ C i).card ≤ 1 := by
    have := card_sdiff_add_card_inter I (C i)
    have := small i hi
    omega
  have cover (i : ι) (hi : i ∈ X) : I ∩ C i ⊆ D :=
    inter_subset_inter_left (subset_biUnion_of_mem C hi)
  have fit : u ≤ D.card := by
    by_contra! lt
    have cap := retained_bound fail small' (S := D) Subset.rfl (by unfold u at lt; omega)
    rw [filter_eq_self.mpr cover] at cap
    have zero : D = ∅ := card_eq_zero.mp (by omega)
    apply bad
    intro i hi
    exact disjoint_iff_inter_eq_empty.mpr
      (subset_empty.mp (zero ▸ cover i hi))
  obtain ⟨S, sd, size, keep⟩ := popular small' cover (show 1 ≤ u by unfold u; omega) fit
  have cap := retained_bound fail small' sd (by rw [size]; unfold u; omega)
  rw [size] at cap
  have sub : D.card ≤ I.card := card_le_card inter_subset_left
  have bound := keep.trans (Nat.mul_le_mul_right _ sub)
  have half : I.card+j ≤ 2*u := by unfold u; omega
  calc
    (I.card+X.card)*(I.card+j) ≤ (I.card+X.card)*(2*u) := Nat.mul_le_mul_left _ half
    _ = 2*(X.card*u + I.card*u) := by ring
    _ ≤ 2*(I.card*(X.filter fun i => I ∩ C i ⊆ S).card + I.card*u) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right bound _)
    _ ≤ 2*I.card*(I.card+q+j) := by
      rw [← Nat.mul_add, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ cap

end Stars.Extras.Sharp

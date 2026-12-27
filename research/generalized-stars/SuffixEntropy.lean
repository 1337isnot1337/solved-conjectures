import SuffixLoss

/-!
# A step between two safe suffixes

All thresholds are in logarithmic units. For joint entropy, H is the entropy
of a coordinate set, N is log n, D is log (AB), and B is log B. The argument
uses only the polymatroid inequalities and the bound N on singleton values.
-/

namespace Stars
open Finset

variable {V R : Type*} [DecidableEq V] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {H : Finset V → R} {N D B : R} {Ω U S T : Finset V}

/-- A normalized monotone submodular function with singleton bound N. -/
structure Polymatroid (H : Finset V → R) (N : R) : Prop where
  zero : H ∅ = 0
  mono : ∀ ⦃S T⦄, S ⊆ T → H S ≤ H T
  submod : ∀ S T, H (S ∪ T) + H (S ∩ T) ≤ H S + H T
  single : ∀ x, H {x} ≤ N

/-- Conditioning always uses the complement in the full coordinate set Ω. -/
def Safe (H : Finset V → R) (Ω : Finset V) (D : R) (U : Finset V) : Prop :=
  ∀ x ∈ U, D < H (insert x (Ω \ U)) - H (Ω \ U)

private theorem Polymatroid.subadditive (h : Polymatroid H N) (S T : Finset V) :
    H (S ∪ T) ≤ H S + H T := by
  have nonneg := h.mono (empty_subset (S ∩ T))
  rw [h.zero] at nonneg
  exact (le_add_of_nonneg_right nonneg).trans (h.submod S T)

theorem Polymatroid.bound (h : Polymatroid H N) (S : Finset V) :
    H S ≤ (S.card : R) * N := by
  induction S using Finset.induction_on with
  | empty => simp [h.zero]
  | @insert x S hx ih =>
    have le := h.subadditive S {x}
    rw [union_singleton] at le
    rw [card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one]
    linarith [h.single x]

/-- The loss on S conditional on the fixed outside set O. -/
private def loss (H : Finset V → R) (N : R) (O S : Finset V) : R :=
  (S.card : R) * N - (H (O ∪ S) - H O)

private theorem loss_mono (h : Polymatroid H N) (O : Finset V) (sub : S ⊆ T) :
    loss H N O S ≤ loss H N O T := by
  have grow := h.subadditive (O ∪ S) (T \ S)
  rw [union_assoc, union_sdiff_of_subset sub] at grow
  have bound := h.bound (T \ S)
  rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub)] at bound
  unfold loss
  linarith

/-- Conditioning on more coordinates increases the loss increment. -/
private theorem loss_inc (h : Polymatroid H N) (O S T P : Finset V)
    (sub : T ⊆ P) (disj : Disjoint S P) :
    loss H N O (S ∪ T) - loss H N O T ≤ loss H N O (S ∪ P) - loss H N O P := by
  have left : O ∪ (S ∪ P) ⊆ (O ∪ (S ∪ T)) ∪ (O ∪ P) := by
    intro x hx
    simp only [mem_union] at hx ⊢
    tauto
  have right : O ∪ T ⊆ (O ∪ (S ∪ T)) ∩ (O ∪ P) := by
    intro x hx
    have tx : x ∈ T → x ∈ P := fun ht => sub ht
    simp only [mem_inter, mem_union] at hx ⊢
    tauto
  have step := (add_le_add (h.mono left) (h.mono right)).trans (h.submod _ _)
  simp only [loss, card_union_of_disjoint disj, card_union_of_disjoint
    (disjoint_of_subset_right sub disj), Nat.cast_add]
  linarith

private theorem loss_bound (h : Polymatroid H N) (sub : U ⊆ Ω) :
    H Ω ≤ (Ω.card : R) * N - loss H N (Ω \ U) U := by
  have bound := h.bound (Ω \ U)
  rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub)] at bound
  rw [loss, sdiff_union_of_subset sub]
  linarith

/-- If no suffix of size |U| - g is safe at B, the full value is bounded by
the maximum of the two logarithmic terms from the suffix estimate. -/
theorem suffix_bound (h : Polymatroid H N) (sub : U ⊆ Ω) (g : ℕ)
    (hg : 0 < g) (hm : g < U.card) (hd : D ≤ N) (hb : B ≤ D)
    (safe : Safe H Ω D U)
    (blocked : ∀ T ⊆ U, T.card = U.card - g → ¬ Safe H Ω B T) :
    H Ω ≤ max (((Ω.card : R) - U.card) * N + U.card * D)
      (((Ω.card : R) - 1) * N + D - ((U.card : R) - 1) * (D - B) / g) := by
  let w := loss H N (Ω \ U)
  have single : ∀ x ∈ U, w {x} ≤ N - D := by
    intro x hx
    simp only [w, loss, card_singleton, Nat.cast_one, one_mul, union_singleton]
    linarith only [safe x hx]
  have bad : ∀ Y ⊆ U, Y.card = g →
      ∃ x ∈ U, x ∉ Y ∧ N - D + (D - B) ≤ w (insert x Y) - w Y := by
    intro Y yu size
    have eq : (U \ Y).card = U.card - g := by rw [card_sdiff_of_subset yu, size]
    obtain ⟨x, hx⟩ := not_forall.mp (blocked (U \ Y) sdiff_subset eq)
    obtain ⟨mem, low⟩ := not_imp.mp hx
    obtain ⟨xu, xy⟩ := mem_sdiff.mp mem
    rw [sdiff_sdiff_eq_sdiff_union (yu.trans sub)] at low
    refine ⟨x, xu, xy, ?_⟩
    simp only [w, loss, card_insert_of_notMem xy, Nat.cast_add, Nat.cast_one, union_insert]
    linarith only [not_lt.mp low]
  have pair := suffix_loss U w g (N - D) (D - B) hg hm (sub_nonneg.mpr hd)
    (sub_nonneg.mpr hb) (by simp [w, loss]) (fun _ _ st _ => loss_mono h _ st)
    (fun S T P tp _ _ disj => loss_inc h _ S T P tp disj) single bad
  have cap : H Ω ≤ (Ω.card : R) * N - w U := loss_bound h sub
  apply le_max_iff.mpr
  rcases min_le_iff.mp (pair.1.trans pair.2) with l | r
  · left
    linarith only [l, cap]
  right
  linarith only [r, cap]

/-- Above both terms a smaller safe suffix exists inside the given one. -/
theorem suffix_step (h : Polymatroid H N) (sub : U ⊆ Ω) (g : ℕ)
    (hg : 0 < g) (hm : g < U.card) (hd : D ≤ N) (hb : B ≤ D)
    (safe : Safe H Ω D U)
    (large : max (((Ω.card : R) - U.card) * N + U.card * D)
      (((Ω.card : R) - 1) * N + D - ((U.card : R) - 1) * (D - B) / g) < H Ω) :
    ∃ T ⊆ U, T.card = U.card - g ∧ Safe H Ω B T := by
  by_contra fail
  exact large.not_ge (suffix_bound h sub g hg hm hd hb safe
    (fun T tu size good => fail ⟨T, tu, size, good⟩))

/-! ## The first suffix -/

/-- Diminishing returns under conditioning. -/
private theorem marginal (h : Polymatroid H N) (sub : S ⊆ T) (x : V) :
    H (insert x T) - H T ≤ H (insert x S) - H S := by
  have step := h.submod (insert x S) T
  rw [insert_union, union_eq_right.mpr sub] at step
  have low := h.mono (subset_inter (subset_insert x S) sub)
  linarith

theorem safe_union (h : Polymatroid H N) (left : Safe H Ω D S) (right : Safe H Ω D T) :
    Safe H Ω D (S ∪ T) := by
  intro x hx
  rcases mem_union.mp hx with xs | xt
  · exact (left x xs).trans_le (marginal h (sdiff_subset_sdiff (Subset.refl Ω)
      subset_union_left) x)
  exact (right x xt).trans_le (marginal h (sdiff_subset_sdiff (Subset.refl Ω)
    subset_union_right) x)

/-- Peel a low-marginal point at a time until all of S has been specified. -/
theorem peel (sub : S ⊆ Ω) (bad : ∀ T ⊆ S, T.Nonempty → ¬ Safe H Ω D T) :
    H Ω ≤ H (Ω \ S) + (S.card : R) * D := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases empty : S = ∅
    · simp [empty]
    obtain ⟨x, hx⟩ := not_forall.mp (bad S (Subset.refl _) (nonempty_iff_ne_empty.mpr empty))
    obtain ⟨xs, low⟩ := not_imp.mp hx
    have smaller := ih _ (erase_ssubset xs) ((erase_subset _ _).trans sub)
      (fun T ts ht => bad _ (ts.trans (erase_subset _ _)) ht)
    rw [sdiff_erase (sub xs)] at smaller
    rw [← card_erase_add_one xs, Nat.cast_add, Nat.cast_one]
    linarith only [smaller, not_lt.mp low]

/-- A p-set must contain a nonempty safe subset once the p-point cost is exceeded. -/
theorem safe_piece (h : Polymatroid H N) (sub : S ⊆ Ω)
    (large : ((Ω.card : R) - S.card) * N + S.card * D < H Ω) :
    ∃ T ⊆ S, T.Nonempty ∧ Safe H Ω D T := by
  by_contra fail
  have cost := peel (H := H) (D := D) sub (fun T ts ne safe => fail ⟨T, ts, ne, safe⟩)
  have bound := h.bound (Ω \ S)
  rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub)] at bound
  exact large.not_ge (cost.trans (add_le_add_left bound _))

/-- Frankl–Katona for the sets I \ C i indexed by i in X, with repetitions
allowed. The intersection over Y is I \ (Y.biUnion C). -/
def FranklKatona (V : Type*) [DecidableEq V] : Prop :=
  ∀ (I X : Finset V), X.card = I.card + 1 → ∀ C : V → Finset V,
    ∃ Y ⊆ X, Y.Nonempty ∧ (I \ Y.biUnion C).card + 1 = Y.card

/-- Count each incidence with weight 1 / d(x). Each nonempty row has weight
at least one by the degree condition. Each column has weight at most one. -/
private theorem incidence_count (I X : Finset V) (C : V → Finset V)
    (rows : ∀ i ∈ X, (I \ C i).Nonempty)
    (bound : ∀ i ∈ X, ∀ x ∈ I \ C i,
      (X.filter fun j => x ∉ C j).card ≤ (I \ C i).card) :
    X.card ≤ I.card := by
  let d (x : V) := (X.filter fun j => x ∉ C j).card
  let w (x : V) : ℚ := 1 / d x
  have row (i : V) (hi : i ∈ X) : (1 : ℚ) ≤ ∑ x ∈ I, if x ∉ C i then w x else 0 := by
    rw [← sum_filter, filter_notMem_eq_sdiff]
    calc
      (1 : ℚ) = ∑ _x ∈ I \ C i, 1 / ((I \ C i).card : ℚ) := by
        have pos : (0 : ℚ) < (I \ C i).card := Nat.cast_pos.mpr (card_pos.mpr (rows i hi))
        rw [sum_const, nsmul_eq_mul, mul_one_div, div_self pos.ne']
      _ ≤ _ := by
        apply sum_le_sum
        intro x hx
        have pos : 0 < d x := card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, (mem_sdiff.mp hx).2⟩⟩
        exact one_div_le_one_div_of_le (Nat.cast_pos.mpr pos) (Nat.cast_le.mpr (bound i hi x hx))
  have col (x : V) : (∑ i ∈ X, if x ∉ C i then w x else 0) ≤ 1 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    change (d x : ℚ) * (1 / (d x : ℚ)) ≤ 1
    rw [mul_one_div]
    by_cases zero : (d x : ℚ) = 0
    · simp [zero]
    exact (div_self zero).le
  apply (Nat.cast_le (α := ℚ)).mp
  calc
    (X.card : ℚ) = ∑ _i ∈ X, (1 : ℚ) := by simp
    _ ≤ ∑ i ∈ X, ∑ x ∈ I, if x ∉ C i then w x else 0 := sum_le_sum row
    _ = ∑ x ∈ I, ∑ i ∈ X, if x ∉ C i then w x else 0 := sum_comm
    _ ≤ ∑ _x ∈ I, (1 : ℚ) := sum_le_sum (fun x _ => col x)
    _ = (I.card : ℚ) := by simp

/-- The intersection lemma of P. Frankl and G. O. H. Katona (1979).
The degree induction follows Bradač, Bucić and Sudakov, *Turán numbers of
sunflowers*, Proposition 6 (https://doi.org/10.1090/proc/16160). We conclude
by summing reciprocal degrees. -/
theorem frankl_katona : FranklKatona V := by
  intro I
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    intro X size C
    by_contra fail
    have rows (i : V) (hi : i ∈ X) : (I \ C i).Nonempty := by
      apply nonempty_iff_ne_empty.mpr
      intro empty
      exact fail ⟨{i}, singleton_subset_iff.mpr hi, singleton_nonempty i,
        by rw [singleton_biUnion, empty, card_empty, card_singleton]⟩
    suffices X.card ≤ I.card by omega
    refine incidence_count I X C rows ?_
    intro i hi x hx
    by_contra! big
    -- Choose enough other rows through x to apply induction on the smaller ground.
    let J := X.filter fun j => x ∉ C j
    have ij : i ∈ J := mem_filter.mpr ⟨hi, (mem_sdiff.mp hx).2⟩
    have enough : (I \ C i).card ≤ (J.erase i).card := by
      change (I \ C i).card < J.card at big
      have := card_erase_add_one ij
      omega
    obtain ⟨Z, sub, sizeZ⟩ := exists_subset_card_eq enough
    have proper : (I \ C i).erase x ⊂ I :=
      Finset.ssubset_of_ssubset_of_subset (erase_ssubset hx) sdiff_subset
    obtain ⟨Y, yz, _, count⟩ := ih _ proper Z (sizeZ.trans (card_erase_add_one hx).symm) C
    have yj := yz.trans sub
    have fresh : i ∉ Y := fun iy => (notMem_erase i J) (yj iy)
    have avoid : x ∉ Y.biUnion C := by
      intro mem
      obtain ⟨j, jy, xj⟩ := mem_biUnion.mp mem
      exact (mem_filter.mp (mem_of_mem_erase (yj jy))).2 xj
    -- Adding row i restores exactly x to the intersection.
    have lift : I \ (insert i Y).biUnion C =
        insert x (((I \ C i).erase x) \ Y.biUnion C) := by
      rw [biUnion_insert]
      ext y
      by_cases eq : y = x
      · subst y
        simp [(mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2, avoid]
      simp [eq, not_or, and_assoc]
    apply fail
    refine ⟨insert i Y, insert_subset_iff.mpr ⟨hi, ?_⟩, insert_nonempty _ _, ?_⟩
    · exact yj.trans ((erase_subset _ _).trans (filter_subset _ _))
    rw [lift, card_insert_of_notMem (fun h => (notMem_erase _ _) ((mem_sdiff.mp h).1)),
      card_insert_of_notMem fresh, count]

/-- A maximal set I containing no nonempty member has fewer than p points.
Each point x outside I belongs to a member contained in I together with x. -/
private theorem representatives (Ω : Finset V) (p : ℕ) (Good : Finset V → Prop)
    (pieces : ∀ P ⊆ Ω, P.card = p → ∃ T ⊆ P, T.Nonempty ∧ Good T) :
    ∃ I ⊆ Ω, I.card < p ∧ ∃ F : V → Finset V,
      ∀ x ∈ Ω \ I, x ∈ F x ∧ F x ⊆ insert x I ∧ Good (F x) := by
  classical
  let bad (I : Finset V) := ∀ T ⊆ I, T.Nonempty → ¬ Good T
  have empty : bad ∅ := by
    intro T sub ne
    exact (not_nonempty_empty (ne.mono sub)).elim
  obtain ⟨I, hi, maximal⟩ := exists_max_image (Ω.powerset.filter bad) card
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), empty⟩⟩
  obtain ⟨mem, none⟩ := mem_filter.mp hi
  have sub := mem_powerset.mp mem
  have small : I.card < p := by
    by_contra! large
    obtain ⟨P, pin, size⟩ := exists_subset_card_eq large
    obtain ⟨T, tin, ne, good⟩ := pieces _ (pin.trans sub) size
    exact none _ (tin.trans pin) ne good
  refine ⟨I, sub, small, ?_⟩
  refine (Classical.skolem (p := fun x (A : Finset V) =>
    x ∈ Ω \ I → x ∈ A ∧ A ⊆ insert x I ∧ Good A)).mp ?_
  intro x
  by_cases hx : x ∈ Ω \ I
  · obtain ⟨xΩ, xi⟩ := mem_sdiff.mp hx
    have grow : ¬ bad (insert x I) := by
      intro larger
      have le := maximal (insert x I) (mem_filter.mpr
        ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨xΩ, sub⟩), larger⟩)
      rw [card_insert_of_notMem xi] at le
      omega
    obtain ⟨A, hA⟩ := not_forall.mp grow
    obtain ⟨ain, rest⟩ := not_imp.mp hA
    obtain ⟨ne, ok⟩ := not_imp.mp rest
    have good := not_not.mp ok
    refine ⟨A, fun _ => ⟨?_, ain, good⟩⟩
    by_contra xa
    apply none A _ ne good
    intro y hy
    exact (mem_insert.mp (ain hy)).resolve_left (fun eq => xa (eq ▸ hy))
  exact ⟨∅, fun h => (hx h).elim⟩

private theorem good_union (Good : Finset V → Prop) (empty : Good ∅)
    (join : ∀ {S T}, Good S → Good T → Good (S ∪ T))
    (Z : Finset V) (F : V → Finset V) (all : ∀ x ∈ Z, Good (F x)) :
    Good (Z.biUnion F) := by
  induction Z using Finset.induction_on with
  | empty => simpa using empty
  | @insert x Z _ ih =>
    rw [biUnion_insert]
    exact join (all x (mem_insert_self _ _)) (ih (fun y hy => all _ (mem_insert_of_mem hy)))

/-- The exact-size case of the set selection argument for union-closed families.
Keep m - |I| - 1 outside points fixed and use Frankl–Katona on the other
|I| + 1 outside points. -/
theorem select_exact (Ω : Finset V) (m : ℕ) (hm : m ≤ Ω.card)
    (Good : Finset V → Prop) (empty : Good ∅)
    (join : ∀ {S T}, Good S → Good T → Good (S ∪ T))
    (pieces : ∀ P ⊆ Ω, P.card = min (Ω.card - m + 1) m → ∃ T ⊆ P, T.Nonempty ∧ Good T) :
    ∃ U ⊆ Ω, U.card = m ∧ Good U := by
  obtain ⟨I, sub, small, F, cover⟩ := representatives Ω _ Good pieces
  have many : m ≤ (Ω \ I).card := by rw [card_sdiff_of_subset sub]; omega
  obtain ⟨A, outside, sizeA⟩ := exists_subset_card_eq many
  obtain ⟨X, xa, sizeX⟩ := exists_subset_card_eq (show I.card + 1 ≤ A.card by omega)
  let L := A \ X
  obtain ⟨Y, yx, ne, sizeY⟩ := frankl_katona I X sizeX (fun x => L.biUnion F ∪ F x)
  have const : Y.biUnion (fun _ => L.biUnion F) = L.biUnion F := by
    ext x
    obtain ⟨y, hy⟩ := ne
    exact ⟨fun h => (mem_biUnion.mp h).choose_spec.2, fun h => mem_biUnion.mpr ⟨y, hy, h⟩⟩
  rw [biUnion_union (t₁ := fun _ => L.biUnion F) (t₂ := F), const, ← union_biUnion] at sizeY
  let Z := L ∪ Y
  have za : Z ⊆ A := union_subset sdiff_subset (yx.trans xa)
  have zo := za.trans outside
  have low : Z ⊆ Z.biUnion F := fun x hx => mem_biUnion.mpr ⟨x, hx, (cover _ (zo hx)).1⟩
  have high : Z.biUnion F ⊆ Z ∪ I := by
    refine biUnion_subset.mpr ?_
    intro x hx
    exact (cover _ (zo hx)).2.1.trans
      (insert_subset_iff.mpr ⟨mem_union_left _ hx, subset_union_right⟩)
  have full : Z.biUnion F ∪ I = Z ∪ I :=
    Subset.antisymm (union_subset high subset_union_right)
      (union_subset (low.trans subset_union_left) subset_union_right)
  refine ⟨Z.biUnion F, high.trans (union_subset (zo.trans sdiff_subset) sub), ?_,
    good_union Good empty join Z F (fun x hx => (cover _ (zo hx)).2.2)⟩
  have sep : Disjoint Z I := disjoint_left.mpr fun _ hz => (mem_sdiff.mp (zo hz)).2
  have count := card_union_of_disjoint
    (show Disjoint (Z.biUnion F) (I \ Z.biUnion F) from
      disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha)
  rw [union_sdiff_self_eq_union, full, card_union_of_disjoint sep] at count
  have ly : Disjoint L Y := disjoint_left.mpr fun _ hl hy => (mem_sdiff.mp hl).2 (yx hy)
  have sizeZ : Z.card = A.card - X.card + Y.card := by
    rw [show Z = L ∪ Y from rfl, card_union_of_disjoint ly, card_sdiff_of_subset xa]
  change (I \ Z.biUnion F).card + 1 = Y.card at sizeY
  omega

/-- Initial suffix of size m. For m = r - i the threshold size p is
min (i + 1) m. -/
theorem initial_suffix (h : Polymatroid H N) (Ω : Finset V)
    (m : ℕ) (hm : m ≤ Ω.card) (p : ℕ) (size : p = min (Ω.card - m + 1) m)
    (large : ((Ω.card : R) - p) * N + p * D < H Ω) :
    ∃ U ⊆ Ω, U.card = m ∧ Safe H Ω D U := by
  refine select_exact Ω m hm (Safe H Ω D) (by simp [Safe]) (safe_union h) ?_
  intro P sub card
  apply safe_piece h sub
  rwa [card, ← size]

end Stars

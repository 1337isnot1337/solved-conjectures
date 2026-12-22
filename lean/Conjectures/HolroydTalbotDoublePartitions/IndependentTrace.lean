import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Conjectures.HolroydTalbotDoublePartitions.Graph
import Conjectures.HolroydTalbotDoublePartitions.Trace

/-!
# Intersections witnessed in an independent set

The weighted star bound for an arbitrary finite graph, for families of independent sets whose
members pairwise meet inside one fixed independent set.
-/

set_option linter.unusedSectionVars false

namespace HolroydTalbotDoublePartitions

open Finset

section IndependentTrace

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (O : Finset V)

open Classical in
/-- Independent `k`-sets with a prescribed property of the trace on `O`. -/
noncomputable def indQ (Q : Finset V → Prop) (k : ℕ) : Finset (Finset V) :=
  univ.filter fun A => G.IsIndepSet (A : Set V) ∧ A.card = k ∧ Q (A ∩ O)

open Classical in
/-- The vertices of `O` with no neighbour in `U`. -/
noncomputable def avail (U : Finset V) : Finset V := O.filter fun v => ∀ u ∈ U, ¬ G.Adj u v

open Classical in
/-- Independent `l`-sets outside `O` with available set exactly `S`. -/
noncomputable def outside (S : Finset V) (l : ℕ) : Finset (Finset V) :=
  univ.filter fun U => G.IsIndepSet (U : Set V) ∧ (∀ v ∈ U, v ∉ O) ∧ U.card = l ∧ avail G O U = S

variable {G O}

theorem mem_indQ {Q : Finset V → Prop} {k : ℕ} {A : Finset V} :
    A ∈ indQ G O Q k ↔ G.IsIndepSet (A : Set V) ∧ A.card = k ∧ Q (A ∩ O) := by simp [indQ]

theorem mem_avail {U : Finset V} {v : V} :
    v ∈ avail G O U ↔ v ∈ O ∧ ∀ u ∈ U, ¬ G.Adj u v := by simp [avail]

theorem mem_outside {S : Finset V} {l : ℕ} {U : Finset V} : U ∈ outside G O S l ↔
    G.IsIndepSet (U : Set V) ∧ (∀ v ∈ U, v ∉ O) ∧ U.card = l ∧ avail G O U = S := by
  simp [outside]

theorem indep_iff {A : Finset V} :
    G.IsIndepSet (A : Set V) ↔ ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v := by
  constructor
  · intro h u hu v hv huv
    exact h (mem_coe.2 hu) (mem_coe.2 hv) huv.ne huv
  · intro h u hu v hv _
    exact h u hu v hv

theorem indep_mono {A B : Finset V} (h : A ⊆ B) (hB : G.IsIndepSet (B : Set V)) :
    G.IsIndepSet (A : Set V) :=
  indep_iff.2 fun u hu v hv => indep_iff.1 hB u (h hu) v (h hv)

variable (hO : G.IsIndepSet (O : Set V))

include hO in
theorem card_indQ (Q : Finset V → Prop) (k : ℕ) :
    (indQ G O Q k).card = ∑ S ∈ O.powerset, ∑ t ∈ range (k + 1),
      (outside G O S (k - t)).card * trc Q S t := by
  classical
  rw [← sum_product (s := O.powerset) (t := range (k + 1))
    (f := fun q => (outside G O q.1 (k - q.2)).card * trc Q q.1 q.2)]
  rw [card_eq_sum_card_fiberwise (f := fun A => (avail G O (A \ O), (A ∩ O).card))
    (t := O.powerset ×ˢ range (k + 1))]
  · refine sum_congr rfl fun q hq => ?_
    obtain ⟨S, t⟩ := q
    have ht : t ≤ k := Nat.lt_succ_iff.1 (mem_range.1 (mem_product.1 hq).2)
    have hSO : S ⊆ O := mem_powerset.1 (mem_product.1 hq).1
    unfold trc
    rw [← card_product]
    refine card_bij (fun A _ => (A \ O, A ∩ O)) ?_ ?_ ?_
    · intro A hA
      obtain ⟨h1, h2⟩ := mem_filter.1 hA
      obtain ⟨a, b, c⟩ := mem_indQ.1 h1
      simp only [Prod.mk.injEq] at h2
      have h3 := card_sdiff_add_card_inter A O
      refine mem_product.2 ⟨mem_outside.2 ⟨indep_mono sdiff_subset a,
        fun v hv => (mem_sdiff.1 hv).2, by dsimp only; omega, h2.1⟩,
        mem_filter.2 ⟨mem_powersetCard.2 ⟨?_, h2.2⟩, c⟩⟩
      intro v hv
      obtain ⟨hv1, hv2⟩ := mem_inter.1 hv
      rw [← h2.1]
      exact mem_avail.2 ⟨hv2, fun u hu => indep_iff.1 a u (mem_sdiff.1 hu).1 v hv1⟩
    · intro A _ B _ h
      simp only [Prod.mk.injEq] at h
      rw [← sdiff_union_inter A O, h.1, h.2, sdiff_union_inter]
    · rintro ⟨U, T⟩ h
      obtain ⟨h1, h2⟩ := mem_product.1 h
      obtain ⟨a, b, c, d⟩ := mem_outside.1 h1
      obtain ⟨h3, h4⟩ := mem_filter.1 h2
      obtain ⟨h5, h6⟩ := mem_powersetCard.1 h3
      dsimp only at a b c d h4 h5 h6
      have hTO : T ⊆ O := h5.trans hSO
      have hUO : Disjoint U O := disjoint_left.2 b
      have e1 : (U ∪ T) \ O = U := by
        rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.2 hTO, union_empty,
          sdiff_eq_self_of_disjoint hUO]
      have e2 : (U ∪ T) ∩ O = T := by
        rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.1 hUO, empty_union,
          inter_eq_left.2 hTO]
      have hUT : ∀ u ∈ U, ∀ v ∈ T, ¬ G.Adj u v := fun u hu v hv =>
        (mem_avail.1 (d.symm ▸ h5 hv)).2 u hu
      refine ⟨U ∪ T, mem_filter.2 ⟨mem_indQ.2 ⟨indep_iff.2 ?_, ?_, by rw [e2]; exact h4⟩, ?_⟩, ?_⟩
      · intro u hu v hv
        rcases mem_union.1 hu with hu | hu <;> rcases mem_union.1 hv with hv | hv
        · exact indep_iff.1 a u hu v hv
        · exact hUT u hu v hv
        · exact fun h => hUT v hv u hu h.symm
        · exact indep_iff.1 hO u (hTO hu) v (hTO hv)
      · rw [card_union_of_disjoint (disjoint_of_subset_right hTO hUO), c, h6]; omega
      · rw [e1, e2, d, h6]
      · rw [e1, e2]
  · intro A hA
    obtain ⟨a, b, c⟩ := mem_indQ.1 (mem_coe.1 hA)
    refine mem_coe.2 (mem_product.2 ⟨mem_powerset.2 (filter_subset _ _), mem_range.2 ?_⟩)
    have := card_le_card (inter_subset_left (s₁ := A) (s₂ := O))
    dsimp only; omega

/-- Every independent set lies in a maximal one, of size at least `minMaximalIndep G`. -/
theorem exists_maximal_indep {A : Finset V} (hA : G.IsIndepSet (A : Set V)) :
    ∃ M : Finset V, A ⊆ M ∧ Maximal (fun B : Finset V => G.IsIndepSet (B : Set V)) M ∧
      minMaximalIndep G ≤ M.card := by
  obtain ⟨M, h1, h2⟩ := (Set.toFinite {B : Finset V | G.IsIndepSet (B : Set V)}).exists_le_maximal
    (a := A) hA
  exact ⟨M, h1, h2, Nat.sInf_le ⟨M, h2, rfl⟩⟩

include hO in
/-- Short outside sets extend while keeping the available set. -/
theorem outside_extension {m : ℕ} (hm : m ≤ minMaximalIndep G) (S : Finset V) (l : ℕ)
    (hl : S.card + l < m) :
    ((m - S.card - l : ℕ) : ℝ) * (outside G O S l).card ≤
      (l + 1) * (outside G O S (l + 1)).card := by
  classical
  have key : (outside G O S l).card * (m - S.card - l) ≤
      (outside G O S (l + 1)).card * (l + 1) := by
    refine card_mul_le_card_mul (fun U U' : Finset V => U ⊆ U') ?_ ?_
    · intro U hU
      obtain ⟨a, b, c, d⟩ := mem_outside.1 hU
      have hSO : S ⊆ O := d ▸ filter_subset _ _
      have hUS : G.IsIndepSet ((U ∪ S : Finset V) : Set V) := by
        refine indep_iff.2 fun u hu v hv => ?_
        have hUT : ∀ u ∈ U, ∀ v ∈ S, ¬ G.Adj u v := fun u hu v hv =>
          (mem_avail.1 (d.symm ▸ hv)).2 u hu
        rcases mem_union.1 hu with hu | hu <;> rcases mem_union.1 hv with hv | hv
        · exact indep_iff.1 a u hu v hv
        · exact hUT u hu v hv
        · exact fun h => hUT v hv u hu h.symm
        · exact indep_iff.1 hO u (hSO hu) v (hSO hv)
      obtain ⟨M, hM1, hM2, hM3⟩ := exists_maximal_indep hUS
      have hMi := indep_iff.1 hM2.prop
      have hUSc : (U ∪ S).card ≤ l + S.card := (card_union_le _ _).trans (by rw [c])
      have h1 : m - S.card - l ≤ (M \ (U ∪ S)).card := by
        have := le_card_sdiff (U ∪ S) M
        omega
      -- the new vertices lie outside `O`
      have hout : ∀ v ∈ M \ (U ∪ S), v ∉ O := by
        intro v hv hvO
        obtain ⟨h2, h3⟩ := mem_sdiff.1 hv
        apply h3
        refine mem_union_right _ (d ▸ mem_avail.2 ⟨hvO, fun u hu => ?_⟩)
        exact hMi u (hM1 (mem_union_left _ hu)) v h2
      refine h1.trans (card_le_card_of_injOn (fun v => insert v U) ?_ ?_)
      · intro v hv
        obtain ⟨hv1, hv2⟩ := mem_sdiff.1 (mem_coe.1 hv)
        have hvU : v ∉ U := fun h => hv2 (mem_union_left _ h)
        have hsub : insert v U ⊆ M := insert_subset hv1 (subset_union_left.trans hM1)
        refine mem_coe.2 (mem_filter.2 ⟨mem_outside.2 ⟨indep_mono hsub hM2.prop, ?_, ?_, ?_⟩,
          subset_insert _ _⟩)
        · intro x hx
          rcases mem_insert.1 hx with h | h
          · rw [h]; exact hout v (mem_coe.1 hv)
          · exact b x h
        · rw [card_insert_of_notMem hvU, c]
        · rw [← d]
          ext y
          rw [mem_avail, mem_avail]
          constructor
          · rintro ⟨h2, h3⟩; exact ⟨h2, fun u hu => h3 u (mem_insert_of_mem hu)⟩
          · rintro ⟨h2, h3⟩
            refine ⟨h2, fun u hu => ?_⟩
            rcases mem_insert.1 hu with h | h
            · rw [h]
              exact hMi v hv1 y (hM1 (mem_union_right _ (d ▸ mem_avail.2 ⟨h2, h3⟩)))
            · exact h3 u h
      · intro v hv v' hv' h
        have h1 : v ∉ U := fun h => (mem_sdiff.1 (mem_coe.1 hv)).2 (mem_union_left _ h)
        have h2 : v ∈ insert v' U := by
          have h3 : insert v U = insert v' U := h
          rw [← h3]; exact mem_insert_self _ _
        exact (mem_insert.1 h2).resolve_right h1
    · intro U' hU'
      obtain ⟨-, -, c', -⟩ := mem_outside.1 hU'
      have : (U'.powersetCard l).card = l + 1 := by
        rw [card_powersetCard, c', Nat.choose_succ_self_right]
      rw [← this]
      refine card_le_card fun U hU => ?_
      obtain ⟨h1, h2⟩ := mem_filter.1 hU
      exact mem_powersetCard.2 ⟨h2, (mem_outside.1 h1).2.2.1⟩
  have : ((outside G O S l).card : ℝ) * ((m - S.card - l : ℕ) : ℝ) ≤
      (outside G O S (l + 1)).card * ((l + 1 : ℕ) : ℝ) := by exact_mod_cast key
  push_cast at this ⊢
  linarith

theorem trc_through (S : Finset V) (x : V) (t : ℕ) :
    (trc (fun T => x ∈ T) S t : ℝ) = if x ∈ S then cc S.card t else 0 := by
  have hdec : trc (fun T => x ∈ T) S t = ((S.powersetCard t).filter (x ∈ ·)).card := by
    unfold trc; congr
  rw [hdec]
  unfold cc
  split_ifs with h1 h2
  · subst h2; simp
  · have := card_supersets S {x} (by simpa using h1) t (by rw [card_singleton]; omega)
    simp only [singleton_subset_iff, card_singleton] at this
    norm_cast
  · rw [Nat.cast_eq_zero, card_eq_zero]
    refine eq_empty_of_forall_notMem fun T hT => ?_
    obtain ⟨h2, h3⟩ := mem_filter.1 hT
    exact h1 ((mem_powersetCard.1 h2).1 h3)

include hO in
theorem sum_groups_through (p : V → ℝ) (k : ℕ) :
    ∑ S ∈ O.powerset, (∑ x ∈ S, p x) *
        ∑ t ∈ range (k + 1), ((outside G O S (k - t)).card : ℝ) * cc S.card t =
      ∑ x ∈ O, p x * ((indQ G O (fun T => x ∈ T) k).card : ℝ) := by
  classical
  have h : ∀ x, p x * ((indQ G O (fun T => x ∈ T) k).card : ℝ) = ∑ S ∈ O.powerset,
      if x ∈ S then
        p x * ∑ t ∈ range (k + 1), ((outside G O S (k - t)).card : ℝ) * cc S.card t else 0 := by
    intro x
    rw [card_indQ hO]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun S _ => ?_
    simp only [trc_through]
    split_ifs <;> simp
  rw [sum_congr rfl fun x _ => h x, sum_comm]
  refine sum_congr rfl fun S hS => ?_
  rw [← sum_filter, sum_mul]
  refine sum_congr ?_ fun _ _ => rfl
  ext x
  rw [mem_filter]
  exact ⟨fun hx => ⟨mem_powerset.1 hS hx, hx⟩, fun hx => hx.2⟩

/-- Up-closure of the traces on `O`. -/
def traceUp (O : Finset V) (F : Finset (Finset V)) (T : Finset V) : Prop := ∃ A ∈ F, A ∩ O ⊆ T

variable {F : Finset (Finset V)} (htr : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B ∩ O).Nonempty)

include htr in
theorem traceUp_inter (T T' : Finset V) (h : traceUp O F T) (h' : traceUp O F T') :
    (T ∩ T').Nonempty := by
  obtain ⟨A, hA, hAT⟩ := h
  obtain ⟨B, hB, hBT⟩ := h'
  obtain ⟨y, hy⟩ := htr A hA B hB
  simp only [mem_inter] at hy
  exact ⟨y, mem_inter.2 ⟨hAT (mem_inter.2 ⟨hy.1.1, hy.2⟩), hBT (mem_inter.2 ⟨hy.1.2, hy.2⟩)⟩⟩

theorem traceUp_mono (T T' : Finset V) (h : traceUp O F T) (h' : T ⊆ T') : traceUp O F T' := by
  obtain ⟨A, hA, hAT⟩ := h
  exact ⟨A, hA, hAT.trans h'⟩

include hO htr in
theorem outside_group_le {R k : ℕ} {p : V → ℝ} (hp : Allocated (traceUp O F) R p) (hk : k ≤ R)
    (hμ : R + k ≤ minMaximalIndep G) (S : Finset V) :
    ∑ t ∈ range (k + 1), ((outside G O S (k - t)).card : ℝ) * trc (traceUp O F) S t ≤
      (∑ x ∈ S, p x) *
        ∑ t ∈ range (k + 1), ((outside G O S (k - t)).card : ℝ) * cc S.card t := by
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, sum_empty, zero_mul]
    refine (sum_eq_zero fun t _ => ?_).le
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [trc_zero (traceUp_inter htr)]; simp
    · rw [trc_eq_zero_of_lt _ (by simpa using ht)]; simp
  · exact group_bound (traceUp_inter htr) traceUp_mono hp S (card_pos.2 h) hk
      (fun l => ((outside G O S l).card : ℝ)) (fun l => by positivity)
      (fun l hl => outside_extension hO hμ S l hl)

theorem card_through {k : ℕ} {x : V} (hx : x ∈ O) :
    (indQ G O (fun T => x ∈ T) k) = fullStar G {k} x := by
  ext A
  rw [mem_indQ, mem_fullStar, mem_inter, mem_singleton]
  tauto

include hO in
theorem family_subset (hF : ∀ A ∈ F, G.IsIndepSet (A : Set V)) (k : ℕ) :
    (F.filter fun A => A.card = k) ⊆ indQ G O (traceUp O F) k := by
  intro A hA
  obtain ⟨a, b⟩ := mem_filter.1 hA
  exact mem_indQ.2 ⟨hF A a, b, A, a, Subset.rfl⟩

include hO htr in
/-- **Independent-trace inequality** (Theorem 1 of `independent-traces.md`). Let `O` be an
independent set of a finite graph and let every two members of a family of independent sets of size
at most `R` (a member paired with itself included) meet inside `O`. There are nonnegative weights
on `O` of total at most one, the same for every rank, such that for `1 ≤ k ≤ R` with `R + k ≤ μ(G)`
the number of members of size `k` is at most the weighted sum of the star sizes at rank `k`. -/
theorem independent_trace_bound (R : ℕ)
    (hF : ∀ A ∈ F, G.IsIndepSet (A : Set V) ∧ A.card ≤ R) :
    ∃ w : V → ℝ, (∀ x, 0 ≤ w x) ∧ ∑ x ∈ O, w x ≤ 1 ∧
      ∀ k, 1 ≤ k → k ≤ R → R + k ≤ minMaximalIndep G →
        ((F.filter fun A => A.card = k).card : ℝ) ≤
          ∑ x ∈ O, w x * ((fullStar G {k} x).card : ℝ) := by
  obtain ⟨p, hp⟩ := exists_allocated (traceUp_inter htr) (traceUp_mono (O := O) (F := F)) R
  refine ⟨p, hp.nonneg, (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    fun x _ _ => hp.nonneg x).trans hp.total, fun k _ hk hμ => ?_⟩
  calc ((F.filter fun A => A.card = k).card : ℝ) ≤ (indQ G O (traceUp O F) k).card :=
        Nat.cast_le.2 (card_le_card (family_subset hO (fun A hA => (hF A hA).1) k))
    _ ≤ ∑ S ∈ O.powerset, (∑ x ∈ S, p x) *
        ∑ t ∈ range (k + 1), ((outside G O S (k - t)).card : ℝ) * cc S.card t := by
        rw [card_indQ hO]
        push_cast
        exact sum_le_sum fun S _ => outside_group_le hO htr hp hk hμ S
    _ = _ := by
        rw [sum_groups_through hO]
        exact sum_congr rfl fun x hx => by rw [card_through hx]

include hO htr in
/-- **Holroyd–Talbot bound under an independent trace.** If one independent set meets every pairwise
intersection of a family of independent `r`-sets and `2r ≤ μ(G)`, some star has at least as many
members. -/
theorem independent_trace_star_bound {r : ℕ} (hr : 1 ≤ r)
    (hF : ∀ A ∈ F, G.IsIndepSet (A : Set V) ∧ A.card = r) (hμ : 2 * r ≤ minMaximalIndep G) :
    ∃ x, F.card ≤ (fullStar G {r} x).card := by
  obtain ⟨w, h0, h1, h2⟩ := independent_trace_bound hO htr r fun A hA =>
    ⟨(hF A hA).1, (hF A hA).2.le⟩
  have h3 := h2 r hr le_rfl (by omega)
  rw [filter_true_of_mem fun A hA => (hF A hA).2] at h3
  by_contra hcon
  push Not at hcon
  have hpos : 0 < minMaximalIndep G := by omega
  obtain ⟨M, -, -, hM⟩ := exists_maximal_indep (G := G) (A := ∅)
    (indep_iff.2 fun u hu => absurd hu (notMem_empty u))
  obtain ⟨z, -⟩ := card_pos.1 (hpos.trans_le hM)
  have hF0 : (0 : ℝ) < F.card := by exact_mod_cast (Nat.zero_le _).trans_lt (hcon z)
  by_cases hw : ∀ x ∈ O, w x = 0
  · rw [sum_eq_zero fun x hx => by rw [hw x hx, zero_mul]] at h3
    linarith
  · push Not at hw
    obtain ⟨x, hx, hwx⟩ := hw
    have h4 : ∑ x ∈ O, w x * ((fullStar G {r} x).card : ℝ) < ∑ x ∈ O, w x * F.card := by
      refine sum_lt_sum (fun y _ => mul_le_mul_of_nonneg_left
        (Nat.cast_le.2 (hcon y).le) (h0 y)) ⟨x, hx, ?_⟩
      exact mul_lt_mul_of_pos_left (Nat.cast_lt.2 (hcon x)) (lt_of_le_of_ne (h0 x) hwx.symm)
    rw [← sum_mul] at h4
    nlinarith

include hO htr in
/-- **Strict clause.** If moreover `2r < μ(G)` and the family is at least as large as every star,
then it is a full star. -/
theorem independent_trace_strict {r : ℕ} (hr : 1 ≤ r)
    (hF : ∀ A ∈ F, G.IsIndepSet (A : Set V) ∧ A.card = r) (hμ : 2 * r < minMaximalIndep G)
    (hmax : ∀ x, (fullStar G {r} x).card ≤ F.card) :
    ∃ x, F = fullStar G {r} x := by
  classical
  obtain ⟨M, hOM, hM, hMc⟩ := exists_maximal_indep hO
  have htr' : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B ∩ M).Nonempty := fun A hA B hB =>
    (htr A hA B hB).mono (inter_subset_inter_left hOM)
  have hMi := hM.prop
  obtain ⟨p, hp⟩ := exists_allocated (traceUp_inter htr') (traceUp_mono (O := M) (F := F)) r
  have hg := outside_group_le (R := r) hMi htr' hp le_rfl (by omega)
  have h1 : (F.card : ℝ) ≤ (indQ G M (traceUp M F) r).card := by
    have := card_le_card (family_subset hMi (fun A hA => (hF A hA).1) r)
    rw [filter_true_of_mem fun A hA => (hF A hA).2] at this
    exact_mod_cast this
  have h2 : ((indQ G M (traceUp M F) r).card : ℝ) ≤
      ∑ x ∈ M, p x * ((indQ G M (fun T => x ∈ T) r).card : ℝ) := by
    rw [card_indQ hMi, ← sum_groups_through hMi]
    push_cast
    exact sum_le_sum fun S _ => hg S
  have h3 : ∑ x ∈ M, p x * ((indQ G M (fun T => x ∈ T) r).card : ℝ) ≤ (∑ x ∈ M, p x) * F.card := by
    rw [sum_mul]
    refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (hp.nonneg x)
    rw [card_through hx]; exact Nat.cast_le.2 (hmax x)
  have h4 : ∑ x ∈ M, p x ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hp.nonneg x).trans hp.total
  have hF0 : (0 : ℝ) < F.card := by
    obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < M.card)
    obtain ⟨K, k1, k2, k3⟩ := exists_subsuperset_card_eq (singleton_subset_iff.2 hx)
      (by rw [card_singleton]; omega) (by omega : r ≤ M.card)
    have : 0 < (fullStar G {r} x).card := card_pos.2 ⟨K, mem_fullStar.2
      ⟨indep_mono k2 hMi, mem_singleton.2 k3, k1 (mem_singleton_self x)⟩⟩
    exact_mod_cast this.trans_le (hmax x)
  have h5 : (∑ x ∈ M, p x) * F.card ≤ F.card := by nlinarith
  have h6 : ∑ x ∈ M, p x = 1 := mul_right_cancel₀ hF0.ne' (by linarith)
  have h7 := h2.antisymm (by linarith)
  rw [card_indQ hMi, ← sum_groups_through hMi] at h7
  push_cast at h7
  have h8 := (sum_eq_sum_iff_of_le fun S _ => hg S).1 h7 M (mem_powerset.2 Subset.rfl)
  have hempty : ∀ l, 0 < l → (outside G M M l).card = 0 := by
    intro l hl
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro U hU
    obtain ⟨-, b, c, d⟩ := mem_outside.1 hU
    obtain ⟨u, hu⟩ := card_pos.1 (c ▸ hl : 0 < U.card)
    have h9 : G.IsIndepSet ((insert u M : Finset V) : Set V) := by
      have key : ∀ v ∈ M, ¬ G.Adj u v := fun v hv => (mem_avail.1 (d.symm ▸ hv)).2 u hu
      refine indep_iff.2 fun x hx y hy => ?_
      rcases mem_insert.1 hx with hx | hx <;> rcases mem_insert.1 hy with hy | hy
      · rw [hx, hy]; exact G.irrefl
      · rw [hx]; exact key y hy
      · rw [hy]; exact fun h => key x hx h.symm
      · exact indep_iff.1 hMi x hx y hy
    exact b u hu (hM.le_of_ge h9 (subset_insert _ _) (mem_insert_self _ _))
  have hone : (outside G M M 0).card = 1 := by
    rw [card_eq_one]
    refine ⟨∅, ?_⟩
    ext U
    rw [mem_outside, mem_singleton]
    constructor
    · rintro ⟨-, -, h1, -⟩; exact card_eq_zero.1 h1
    · rintro rfl
      refine ⟨indep_iff.2 fun u hu => absurd hu (notMem_empty u), by simp, by simp, ?_⟩
      ext v; simp [mem_avail]
  have key : ∀ g : ℕ → ℝ,
      ∑ t ∈ range (r + 1), ((outside G M M (r - t)).card : ℝ) * g t = g r := by
    intro g
    rw [sum_eq_single r]
    · rw [Nat.sub_self, hone]; simp
    · intro t ht htr
      have := mem_range.1 ht
      rw [hempty _ (by omega)]; simp
    · intro h; exact absurd (mem_range.2 (by omega)) h
  rw [key, key, h6, one_mul] at h8
  obtain ⟨x, hx, h9⟩ := pure_equality (traceUp_inter htr') M (by omega) (by omega) h8
  refine ⟨x, eq_of_subset_of_card_le (fun A hA => mem_fullStar.2
    ⟨(hF A hA).1, mem_singleton.2 (hF A hA).2, ?_⟩) (hmax x)⟩
  by_contra hxA
  have h10 : r ≤ (M \ A).card := by
    have := le_card_sdiff A M
    have := (hF A hA).2
    omega
  obtain ⟨T, t1, t2, t3⟩ := exists_subsuperset_card_eq
    (singleton_subset_iff.2 (mem_sdiff.2 ⟨hx, hxA⟩)) (by rw [card_singleton]; omega) h10
  obtain ⟨B, hB, hBT⟩ := h9 T (t2.trans sdiff_subset) t3 (t1 (mem_singleton_self x))
  obtain ⟨y, hy⟩ := htr' A hA B hB
  simp only [mem_inter] at hy
  exact (mem_sdiff.1 (t2 (hBT (mem_inter.2 ⟨hy.1.2, hy.2⟩)))).2 hy.1.1

end IndependentTrace

end HolroydTalbotDoublePartitions

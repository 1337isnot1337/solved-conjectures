import Conjectures.RamaniPortCost.Minima

/-!
# The exact value of the product bound

`Reduction J w W L R` records a run of the removal procedure of the written proof: starting from
the vertex set `W`, an independent set `S` with `w(S) > w(Γ(S))` and the largest ratio
`w(S) / w(Γ(S))` is removed together with its neighbors, until no such set remains.  `L` lists the
recorded pairs and `R` is the final vertex set.
-/

namespace RamaniPortCost

open Finset

variable {V : Type*}

/-- Total weight of a vertex set. -/
def wt (w : V → ℝ) (S : Finset V) : ℝ := ∑ i ∈ S, w i

/-- The vertices of `W` adjacent to some member of `S`. -/
noncomputable def nbr (J : SimpleGraph V) (W S : Finset V) : Finset V := by
  classical exact W.filter fun j => ∃ i ∈ S, J.Adj i j

/-- The largest weight of an independent set contained in `W`. -/
noncomputable def indepWeight (J : SimpleGraph V) (w : V → ℝ) (W : Finset V) : ℝ := by
  classical exact
    (W.powerset.filter fun S : Finset V => J.IsIndepSet (S : Set V)).sup' ⟨∅, by simp⟩ (wt w)

open Classical in
/-- Runs of the removal procedure. -/
inductive Reduction (J : SimpleGraph V) (w : V → ℝ) :
    Finset V → List (ℝ × ℝ) → Finset V → Prop
  /-- Stop when every independent set has at least its weight in neighbors. -/
  | stop {W : Finset V}
      (h : ∀ S ⊆ W, J.IsIndepSet (S : Set V) → wt w S ≤ wt w (nbr J W S)) : Reduction J w W [] W
  /-- Remove an independent set of maximum ratio, and its neighbors. -/
  | remove {W S R : Finset V} {L : List (ℝ × ℝ)} (hS : S ⊆ W) (ind : J.IsIndepSet (S : Set V))
      (gt : wt w (nbr J W S) < wt w S)
      (max : ∀ T ⊆ W, J.IsIndepSet (T : Set V) → T.Nonempty →
        wt w T / wt w (nbr J W T) ≤ wt w S / wt w (nbr J W S))
      (rest : Reduction J w (W \ (S ∪ nbr J W S)) L R) :
      Reduction J w W ((wt w S, wt w (nbr J W S)) :: L) R

/-- No vertex of `W` is isolated in the graph induced on `W`. -/
def NoIsolates (J : SimpleGraph V) (W : Finset V) : Prop := ∀ i ∈ W, ∃ j ∈ W, J.Adj i j

theorem mem_nbr {J : SimpleGraph V} {W S : Finset V} {j : V} :
    j ∈ nbr J W S ↔ j ∈ W ∧ ∃ i ∈ S, J.Adj i j := by simp [nbr]

theorem nbr_subset (J : SimpleGraph V) (W S : Finset V) : nbr J W S ⊆ W :=
  fun _ h => (mem_nbr.1 h).1

theorem isIndepSet_iff {J : SimpleGraph V} {S : Finset V} :
    J.IsIndepSet (S : Set V) ↔ ∀ i ∈ S, ∀ j ∈ S, ¬J.Adj i j := by
  constructor
  · intro h i hi j hj hij
    exact h hi hj hij.ne hij
  · intro h i hi j hj _
    exact h i hi j hj

theorem disjoint_nbr {J : SimpleGraph V} {W S : Finset V} (ind : J.IsIndepSet (S : Set V)) :
    Disjoint S (nbr J W S) := by
  rw [Finset.disjoint_left]
  intro j hj h
  obtain ⟨_, i, hi, hij⟩ := mem_nbr.1 h
  exact isIndepSet_iff.1 ind i hi j hj hij

theorem wt_mul (w : V → ℝ) (S : Finset V) (c : ℝ) : wt w S * c = ∑ i ∈ S, w i * c :=
  sum_mul _ _ _

theorem wt_nonneg {w : V → ℝ} (hw : ∀ i, 0 < w i) (S : Finset V) : 0 ≤ wt w S :=
  sum_nonneg fun i _ => (hw i).le

theorem wt_pos {w : V → ℝ} (hw : ∀ i, 0 < w i) {S : Finset V} (h : S.Nonempty) : 0 < wt w S :=
  sum_pos (fun i _ => hw i) h

theorem wt_mono {w : V → ℝ} (hw : ∀ i, 0 < w i) {S T : Finset V} (h : S ⊆ T) : wt w S ≤ wt w T :=
  sum_le_sum_of_subset_of_nonneg h fun i _ _ => (hw i).le

theorem nbr_nonempty {J : SimpleGraph V} {W S : Finset V} (hW : NoIsolates J W) (hS : S ⊆ W)
    (h : S.Nonempty) : (nbr J W S).Nonempty := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj, hij⟩ := hW i (hS hi)
  exact ⟨j, mem_nbr.2 ⟨hj, i, hi, hij⟩⟩

theorem wt_le_indepWeight {J : SimpleGraph V} {w : V → ℝ} {W S : Finset V} (hS : S ⊆ W)
    (ind : J.IsIndepSet (S : Set V)) : wt w S ≤ indepWeight J w W := by
  classical
  unfold indepWeight
  exact le_sup' (wt w) (by simpa using ⟨hS, ind⟩)

theorem exists_indepWeight (J : SimpleGraph V) (w : V → ℝ) (W : Finset V) :
    ∃ S ⊆ W, J.IsIndepSet (S : Set V) ∧ wt w S = indepWeight J w W := by
  classical
  unfold indepWeight
  obtain ⟨S, hS, h⟩ := exists_mem_eq_sup' (s := W.powerset.filter fun S : Finset V =>
    J.IsIndepSet (S : Set V)) ⟨∅, by simp⟩ (wt w)
  rw [mem_filter, mem_powerset] at hS
  exact ⟨S, hS.1, hS.2, h.symm⟩

/-- A weighted Hall condition compares sums along a neighborhood relation. -/
theorem sum_le_sum_nbr {J : SimpleGraph V} {w : V → ℝ} (hw : ∀ i, 0 < w i) {W U : Finset V}
    {c d : ℝ} (hd : 0 ≤ d) (hall : ∀ T ⊆ U, c * wt w T ≤ d * wt w (nbr J W T)) {φ ψ : V → ℕ}
    (h : ∀ i ∈ U, ∀ j ∈ W, J.Adj i j → φ i ≤ ψ j) :
    c * ∑ i ∈ U, w i * φ i ≤ d * ∑ j ∈ nbr J W U, w j * ψ j := by
  classical
  obtain ⟨M, hM⟩ : ∃ M, ∀ i ∈ U ∪ nbr J W U, φ i + ψ i ≤ M :=
    ⟨(U ∪ nbr J W U).sup fun i => φ i + ψ i, fun i hi => le_sup (f := fun i => φ i + ψ i) hi⟩
  have layer : ∀ (A : Finset V) (g : V → ℕ), (∀ i ∈ A, g i ≤ M) →
      ∑ i ∈ A, w i * (g i : ℝ) = ∑ h ∈ range M, wt w (A.filter fun i => h < g i) := by
    intro A g hg
    simp only [wt, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_filter]
    have : (range M).filter (fun h => h < g i) = range (g i) := by
      ext h; simp only [mem_filter, mem_range]; have := hg i hi; omega
    rw [this]; simp [mul_comm]
  rw [layer U φ fun i hi => (Nat.le_add_right _ _).trans (hM i (mem_union_left _ hi)),
    layer (nbr J W U) ψ fun i hi => (Nat.le_add_left _ _).trans (hM i (mem_union_right _ hi)),
    mul_sum, mul_sum]
  refine sum_le_sum fun m _ => (hall _ (filter_subset _ _)).trans ?_
  refine mul_le_mul_of_nonneg_left (wt_mono hw fun j hj => ?_) hd
  obtain ⟨hjW, i, hi, hij⟩ := mem_nbr.1 hj
  rw [mem_filter] at hi
  exact mem_filter.2 ⟨mem_nbr.2 ⟨hjW, i, hi.1, hij⟩, hi.2.trans_le (h i hi.1 j hjW hij)⟩

section Step

variable {J : SimpleGraph V} {w : V → ℝ} {W S : Finset V}

/-- The maximality condition in product form. -/
theorem ratio_cross (hw : ∀ i, 0 < w i) (hW : NoIsolates J W) (hS : S ⊆ W) (hSn : S.Nonempty)
    (max : ∀ T ⊆ W, J.IsIndepSet (T : Set V) → T.Nonempty →
      wt w T / wt w (nbr J W T) ≤ wt w S / wt w (nbr J W S)) (T : Finset V) (hT : T ⊆ W)
    (ind : J.IsIndepSet (T : Set V)) :
    wt w T * wt w (nbr J W S) ≤ wt w S * wt w (nbr J W T) := by
  rcases T.eq_empty_or_nonempty with rfl | hTn
  · simpa [wt] using mul_nonneg (wt_nonneg hw S) (wt_nonneg hw (nbr J W ∅))
  · exact (div_le_div_iff₀ (wt_pos hw (nbr_nonempty hW hT hTn))
      (wt_pos hw (nbr_nonempty hW hS hSn))).1 (max T hT ind hTn)

theorem nonempty_of_gt (hw : ∀ i, 0 < w i) (gt : wt w (nbr J W S) < wt w S) : S.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  have := wt_nonneg hw (nbr J W ∅)
  simp only [wt, sum_empty] at *
  linarith

open Classical in
/-- Inequality (5): after a removal, the ratios of the remaining independent sets do not exceed the
ratio just recorded. -/
theorem residual_ratio (hw : ∀ i, 0 < w i) (hW : NoIsolates J W) (hS : S ⊆ W)
    (ind : J.IsIndepSet (S : Set V)) (hSn : S.Nonempty)
    (max : ∀ T ⊆ W, J.IsIndepSet (T : Set V) → T.Nonempty →
      wt w T / wt w (nbr J W T) ≤ wt w S / wt w (nbr J W S)) (T : Finset V)
    (hT : T ⊆ W \ (S ∪ nbr J W S)) (indT : J.IsIndepSet (T : Set V)) :
    wt w T * wt w (nbr J W S) ≤ wt w S * wt w (nbr J (W \ (S ∪ nbr J W S)) T) := by
  have hT' : ∀ i ∈ T, i ∈ W ∧ i ∉ S ∧ i ∉ nbr J W S := fun i hi => by
    have := hT hi
    simp only [mem_sdiff, mem_union, not_or] at this
    exact this
  have hST : ∀ i ∈ S, ∀ j ∈ T, ¬J.Adj i j := fun i hi j hj hij =>
    (hT' j hj).2.2 (mem_nbr.2 ⟨(hT' j hj).1, i, hi, hij⟩)
  have indU : J.IsIndepSet ((S ∪ T : Finset V) : Set V) := by
    rw [isIndepSet_iff] at *
    intro i hi j hj hij
    rw [mem_union] at hi hj
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact ind i hi j hj hij
    · exact hST i hi j hj hij
    · exact hST j hj i hi hij.symm
    · exact indT i hi j hj hij
  have h1 := ratio_cross hw hW hS hSn max (S ∪ T)
    (union_subset hS fun i hi => (hT' i hi).1) indU
  have h2 : wt w (S ∪ T) = wt w S + wt w T :=
    sum_union (Finset.disjoint_left.2 fun i hi hi' => (hT' i hi').2.1 hi)
  have h3 : nbr J W (S ∪ T) ⊆ nbr J W S ∪ nbr J (W \ (S ∪ nbr J W S)) T := by
    intro j hj
    obtain ⟨hjW, i, hi, hij⟩ := mem_nbr.1 hj
    by_cases hjS : j ∈ nbr J W S
    · exact mem_union_left _ hjS
    · refine mem_union_right _ (mem_nbr.2 ⟨?_, ?_⟩)
      · refine mem_sdiff.2 ⟨hjW, fun h => ?_⟩
        rcases mem_union.1 h with h | h
        · rcases mem_union.1 hi with hi | hi
          · exact isIndepSet_iff.1 ind i hi j h hij
          · exact hST j h i hi hij.symm
        · exact hjS h
      · rcases mem_union.1 hi with hi | hi
        · exact absurd (mem_nbr.2 ⟨hjW, i, hi, hij⟩) hjS
        · exact ⟨i, hi, hij⟩
  have h4 : wt w (nbr J W (S ∪ T)) ≤ wt w (nbr J W S) + wt w (nbr J (W \ (S ∪ nbr J W S)) T) := by
    refine (wt_mono hw h3).trans ?_
    unfold wt
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => (hw i).le)
  rw [h2] at h1
  have h5 := mul_le_mul_of_nonneg_left h4 (wt_nonneg hw S)
  linarith

open Classical in
/-- A removal creates no isolated vertices. -/
theorem noIsolates_residual (hw : ∀ i, 0 < w i) (hW : NoIsolates J W) (hS : S ⊆ W)
    (ind : J.IsIndepSet (S : Set V)) (hSn : S.Nonempty)
    (max : ∀ T ⊆ W, J.IsIndepSet (T : Set V) → T.Nonempty →
      wt w T / wt w (nbr J W T) ≤ wt w S / wt w (nbr J W S)) :
    NoIsolates J (W \ (S ∪ nbr J W S)) := by
  intro i hi
  by_contra hno
  have h := residual_ratio hw hW hS ind hSn max {i} (by simpa using hi) (by simp)
  have h0 : nbr J (W \ (S ∪ nbr J W S)) {i} = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro j hj
    obtain ⟨hjW, k, hk, hkj⟩ := mem_nbr.1 hj
    rw [mem_singleton] at hk
    subst hk
    exact hno ⟨j, hjW, hkj⟩
  rw [h0] at h
  have h1 := wt_pos hw (singleton_nonempty i)
  have h2 := wt_pos hw (nbr_nonempty hW hS hSn)
  have : wt w (∅ : Finset V) = 0 := sum_empty
  rw [this, mul_zero] at h
  exact absurd h (not_le.2 (mul_pos h1 h2))

end Step

open Classical in
/-- A run of the procedure exists from every vertex set without isolated vertices. -/
theorem exists_reduction (J : SimpleGraph V) {w : V → ℝ} (hw : ∀ i, 0 < w i) (W : Finset V)
    (hW : NoIsolates J W) : ∃ L R, Reduction J w W L R := by
  induction W using Finset.strongInduction with
  | H W ih =>
    by_cases h : ∀ S ⊆ W, J.IsIndepSet (S : Set V) → wt w S ≤ wt w (nbr J W S)
    · exact ⟨[], W, .stop h⟩
    · push Not at h
      obtain ⟨S₀, hS₀, ind₀, hgt₀⟩ := h
      have hn₀ := nonempty_of_gt hw hgt₀
      obtain ⟨S, hS, hmax⟩ := exists_max_image
        (W.powerset.filter fun S : Finset V => J.IsIndepSet (S : Set V) ∧ S.Nonempty)
        (fun S : Finset V => wt w S / wt w (nbr J W S)) ⟨S₀, by simpa using ⟨hS₀, ind₀, hn₀⟩⟩
      simp only [mem_filter, mem_powerset, and_imp] at hS hmax
      obtain ⟨hSW, ind, hSn⟩ := hS
      have h1 : 1 < wt w S₀ / wt w (nbr J W S₀) :=
        (one_lt_div (wt_pos hw (nbr_nonempty hW hS₀ hn₀))).2 hgt₀
      have gt : wt w (nbr J W S) < wt w S :=
        (one_lt_div (wt_pos hw (nbr_nonempty hW hSW hSn))).1 (h1.trans_le (hmax S₀ hS₀ ind₀ hn₀))
      obtain ⟨L, R, hr⟩ := ih (W \ (S ∪ nbr J W S))
        (sdiff_ssubset (union_subset hSW (nbr_subset J W S)) (hSn.mono subset_union_left))
        (noIsolates_residual hw hW hSW ind hSn hmax)
      exact ⟨_, R, .remove hSW ind gt hmax hr⟩

/-- Recorded pairs satisfy `0 < B < A`. -/
theorem Reduction.pair_pos {J : SimpleGraph V} {w : V → ℝ} (hw : ∀ i, 0 < w i) {W R : Finset V}
    {L : List (ℝ × ℝ)} (h : Reduction J w W L R) (hW : NoIsolates J W) :
    ∀ p ∈ L, 0 < p.2 ∧ p.2 < p.1 := by
  induction h with
  | stop h => simp
  | remove hS ind gt max rest ih =>
    have hSn := nonempty_of_gt hw gt
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨wt_pos hw (nbr_nonempty hW hS hSn), gt⟩
    · exact ih (noIsolates_residual hw hW hS ind hSn max) p hp

/-- If every independent set of `W` has ratio at most `A / B`, so does every recorded pair. -/
theorem Reduction.ratio_le {J : SimpleGraph V} {w : V → ℝ} (hw : ∀ i, 0 < w i) {W R : Finset V}
    {L : List (ℝ × ℝ)} (h : Reduction J w W L R) (hW : NoIsolates J W) {A B : ℝ}
    (hAB : ∀ T ⊆ W, J.IsIndepSet (T : Set V) → wt w T * B ≤ A * wt w (nbr J W T))
    (hB : 0 ≤ B) : ∀ p ∈ L, p.1 * B ≤ A * p.2 := by
  classical
  induction h with
  | stop h => simp
  | @remove W S R L hS ind gt max rest ih =>
    have hSn := nonempty_of_gt hw gt
    have hYpos := wt_pos hw (nbr_nonempty hW hS hSn)
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hAB S hS ind
    · refine ih (noIsolates_residual hw hW hS ind hSn max) (fun T hT indT => ?_) p hp
      have h1 := residual_ratio hw hW hS ind hSn max T hT indT
      have h2 := hAB S hS ind
      have h3 := mul_le_mul_of_nonneg_right h1 hB
      have h4 := mul_le_mul_of_nonneg_right h2
        (wt_nonneg hw (nbr J (W \ (S ∪ nbr J W S)) T))
      refine le_of_mul_le_mul_right ?_ hYpos
      linarith

/-- The ratios recorded by the procedure are nonincreasing. -/
theorem Reduction.pairwise_ratio {J : SimpleGraph V} {w : V → ℝ} (hw : ∀ i, 0 < w i)
    {W R : Finset V} {L : List (ℝ × ℝ)} (h : Reduction J w W L R) (hW : NoIsolates J W) :
    L.Pairwise fun p q => q.1 / q.2 ≤ p.1 / p.2 := by
  classical
  induction h with
  | stop h => simp
  | @remove W S R L hS ind gt max rest ih =>
    have hSn := nonempty_of_gt hw gt
    have hYpos := wt_pos hw (nbr_nonempty hW hS hSn)
    have hW' := noIsolates_residual hw hW hS ind hSn max
    refine List.pairwise_cons.2 ⟨fun q hq => ?_, ih hW'⟩
    refine (div_le_div_iff₀ (rest.pair_pos hw hW' q hq).1 hYpos).2 ?_
    exact rest.ratio_le hw hW' (fun T hT indT => residual_ratio hw hW hS ind hSn max T hT indT)
      hYpos.le q hq

/-- Splitting a sum over `W` at a removed set, its neighbors and the rest. -/
theorem sum_split {M : Type*} [AddCommMonoid M] [DecidableEq V] {J : SimpleGraph V} {W S : Finset V}
    (hS : S ⊆ W) (ind : J.IsIndepSet (S : Set V)) (g : V → M) :
    ∑ i ∈ W, g i = ∑ i ∈ S, g i + ∑ i ∈ nbr J W S, g i + ∑ i ∈ W \ (S ∪ nbr J W S), g i := by
  rw [← sum_union (disjoint_nbr ind), add_comm,
    sum_sdiff (union_subset hS (nbr_subset J W S))]

/-- The right side of the cost formula for a run `L`, `R`. -/
noncomputable def runCost (J : SimpleGraph V) (w : V → ℝ) (N : ℕ) (L : List (ℝ × ℝ))
    (R : Finset V) : ℝ :=
  (L.map fun p => starMin N p.1 p.2).sum + sideCeil N * wt w R - roundGain N * indepWeight J w R

/-- The final graph of a run has cost at least `t w(R) - ε_N w(U)`, where `U` is the set of
vertices with labels below `t`. -/
theorem residual_lower {J : SimpleGraph V} {w : V → ℝ} (hw : ∀ i, 0 < w i) {N : ℕ}
    {W : Finset V} (h : ∀ S ⊆ W, J.IsIndepSet (S : Set V) → wt w S ≤ wt w (nbr J W S))
    {a : V → ℕ} (ha : ∀ i ∈ W, ∀ j ∈ W, J.Adj i j → N ≤ a i * a j) :
    sideCeil N * wt w W - roundGain N * indepWeight J w W ≤ ∑ i ∈ W, w i * a i := by
  classical
  set t := sideCeil N
  set U := W.filter fun i => a i < t with hU
  have hUW : U ⊆ W := filter_subset _ _
  have ind : J.IsIndepSet (U : Set V) := by
    rw [isIndepSet_iff]
    intro i hi j hj hij
    rw [hU, mem_filter] at hi hj
    have h1 := ha i hi.1 j hj.1 hij
    have h2 := lt_of_lt_sideCeil (N := N) (m := t - 1) (by omega)
    have := Nat.mul_le_mul (Nat.le_sub_one_of_lt hi.2) (Nat.le_sub_one_of_lt hj.2)
    omega
  have key := sum_le_sum_nbr (J := J) hw (W := W) (U := U) (c := 1) (d := 1) zero_le_one
    (fun T hT => by
      rw [one_mul, one_mul]
      exact h T (hT.trans hUW) (ind.mono (by exact_mod_cast hT)))
    (φ := fun i => t - roundGain N - a i) (ψ := fun j => a j - t) (fun i _ j hj hij => by
      have := two_mul_sideCeil_le (ha i (hUW ‹_›) j hj hij)
      omega)
  rw [one_mul, one_mul] at key
  have hlow : ∑ i ∈ U, w i * ((t - roundGain N - a i : ℕ) : ℝ)
      = ∑ i ∈ U, w i * ((t : ℝ) - roundGain N - a i) := by
    refine sum_congr rfl fun i hi => ?_
    have h1 : a i < t := (mem_filter.1 hi).2
    have h2 := roundGain_le_one N
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  have hhigh : ∑ j ∈ nbr J W U, w j * ((a j - t : ℕ) : ℝ)
      = ∑ j ∈ nbr J W U, w j * ((a j : ℝ) - t) := by
    refine sum_congr rfl fun j hj => ?_
    have h1 : j ∉ U := fun hj' => Finset.disjoint_left.1 (disjoint_nbr ind) hj' hj
    have h2 : t ≤ a j := not_lt.1 fun hlt => h1 (mem_filter.2 ⟨nbr_subset _ _ _ hj, hlt⟩)
    rw [Nat.cast_sub h2]
  have hrest : 0 ≤ ∑ i ∈ W \ (U ∪ nbr J W U), w i * ((a i : ℝ) - t) := by
    refine sum_nonneg fun i hi => mul_nonneg (hw i).le ?_
    rw [mem_sdiff, mem_union, not_or] at hi
    have h2 : t ≤ a i := not_lt.1 fun hlt => hi.2.1 (mem_filter.2 ⟨hi.1, hlt⟩)
    exact sub_nonneg.2 (by exact_mod_cast h2)
  have hsplit := sum_split hUW ind fun i => w i * ((a i : ℝ) - t)
  have e1 : ∑ i ∈ W, w i * ((a i : ℝ) - t) = ∑ i ∈ W, w i * a i - t * wt w W := by
    simp only [mul_sub, sum_sub_distrib, wt, mul_sum]
    exact congrArg _ (sum_congr rfl fun i _ => mul_comm _ _)
  have e2 : ∑ i ∈ U, w i * ((t : ℝ) - roundGain N - a i)
      = - ∑ i ∈ U, w i * ((a i : ℝ) - t) - roundGain N * wt w U := by
    rw [wt, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hU' := mul_le_mul_of_nonneg_left (wt_le_indepWeight (w := w) hUW ind)
    (Nat.cast_nonneg (α := ℝ) (roundGain N))
  rw [hlow, hhigh, e2] at key
  linarith

theorem Reduction.lower {J : SimpleGraph V} {w : V → ℝ} (hw : ∀ i, 0 < w i) {N : ℕ} (hN : 1 ≤ N)
    {W R : Finset V} {L : List (ℝ × ℝ)} (h : Reduction J w W L R) (hW : NoIsolates J W)
    {a : V → ℕ} (ha1 : ∀ i, 1 ≤ a i) (ha : ∀ i ∈ W, ∀ j ∈ W, J.Adj i j → N ≤ a i * a j) :
    runCost J w N L R ≤ ∑ i ∈ W, w i * a i := by
  classical
  induction h with
  | stop h => simpa [runCost] using residual_lower hw h ha
  | @remove W S R L hS ind gt max rest ih =>
    have hSn := nonempty_of_gt hw gt
    have hA := wt_pos hw hSn
    have hB := (wt_pos hw (nbr_nonempty hW hS hSn)).le
    have ih := ih (noIsolates_residual hw hW hS ind hSn max) fun i hi j hj =>
      ha i (mem_sdiff.1 hi).1 j (mem_sdiff.1 hj).1
    rw [sum_split hS ind]
    have key := sum_le_sum_nbr (J := J) hw (W := W) (U := S) (c := wt w (nbr J W S))
      (d := wt w S) hA.le (fun T hT => by
        rw [mul_comm]
        exact ratio_cross hw hW hS hSn max T (hT.trans hS) (ind.mono (by exact_mod_cast hT)))
      (φ := fun i => cdiv N (a i)) (ψ := a)
      (fun i hi j hj hij => (ceilDiv_le (ha1 i)).2 (ha i (hS hi) j hj hij))
    have h1 : wt w S * starMin N (wt w S) (wt w (nbr J W S)) ≤
        wt w S * ∑ i ∈ S, w i * a i + wt w (nbr J W S) * ∑ i ∈ S, w i * (cdiv N (a i) : ℝ) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      rw [wt_mul]
      refine sum_le_sum fun i _ => ?_
      have := mul_le_mul_of_nonneg_left
        (starMin_le hN hA.le hB (ha1 i) (le_mul_ceilDiv (ha1 i))) (hw i).le
      linarith
    have h2 : starMin N (wt w S) (wt w (nbr J W S)) ≤
        ∑ i ∈ S, w i * a i + ∑ i ∈ nbr J W S, w i * a i := by
      refine le_of_mul_le_mul_left ?_ hA
      linarith
    unfold runCost at *
    simp only [List.map_cons, List.sum_cons]
    linarith

open Classical in
/-- The cost of the residual labels: `t - ε_N` on `M` and `t` elsewhere. -/
theorem residual_sum (w : V → ℝ) {N : ℕ} (hN : 1 ≤ N) {W M : Finset V} (hM : M ⊆ W) :
    ∑ i ∈ W, w i * ((if i ∈ M then sideCeil N - roundGain N else sideCeil N : ℕ) : ℝ) =
      sideCeil N * wt w W - roundGain N * wt w M := by
  have e : ∀ i, w i * ((if i ∈ M then sideCeil N - roundGain N else sideCeil N : ℕ) : ℝ)
      = sideCeil N * w i - if i ∈ M then roundGain N * w i else 0 := by
    intro i
    split_ifs
    · rw [Nat.cast_sub (by have := roundGain_le_one N; have := sideCeil_pos hN; omega)]; ring
    · ring
  simp only [e, sum_sub_distrib, sum_ite_mem, inter_eq_right.2 hM, ← mul_sum, wt]

/-- Labels attaining the formula, all at least any prescribed `k₀` below the recorded least
minimizers. -/
theorem Reduction.upper {J : SimpleGraph V} {w : V → ℝ} (hw : ∀ i, 0 < w i) {N : ℕ} (hN : 1 ≤ N)
    {W R : Finset V} {L : List (ℝ × ℝ)} (h : Reduction J w W L R) (hW : NoIsolates J W) {k₀ : ℕ}
    (hk : k₀ ≤ sideCeil N - roundGain N)
    (hL : ∀ p ∈ L, ∀ k, IsLeastMinimizer N p.1 p.2 k → k₀ ≤ k) :
    ∃ a : V → ℕ, (∀ i, 1 ≤ a i) ∧ (∀ i ∈ W, k₀ ≤ a i) ∧
      (∀ i ∈ W, ∀ j ∈ W, J.Adj i j → N ≤ a i * a j) ∧
      ∑ i ∈ W, w i * a i = runCost J w N L R := by
  classical
  induction h generalizing k₀ with
  | @stop W h =>
    obtain ⟨M, hM, indM, hMw⟩ := exists_indepWeight J w W
    obtain ⟨ht, hNt⟩ := mul_sub_roundGain hN
    have hsub : sideCeil N - roundGain N ≤ sideCeil N := Nat.sub_le _ _
    refine ⟨fun i => if i ∈ M then sideCeil N - roundGain N else sideCeil N, fun i => ?_,
      fun i _ => ?_, fun i _ j _ hij => ?_, ?_⟩
    · dsimp only; split_ifs <;> omega
    · dsimp only; split_ifs <;> omega
    · dsimp only
      split_ifs with hi hj hj
      · exact absurd hij (isIndepSet_iff.1 indM i hi j hj)
      · exact hNt
      · rwa [mul_comm]
      · exact le_sideCeil_sq N
    · rw [residual_sum w hN hM, hMw]
      simp [runCost]
  | @remove W S R L hS ind gt max rest ih =>
    have hSn := nonempty_of_gt hw gt
    have hB := wt_pos hw (nbr_nonempty hW hS hSn)
    have hW' := noIsolates_residual hw hW hS ind hSn max
    obtain ⟨k, hkm, hkf⟩ := exists_isLeastMinimizer hN (wt_nonneg hw S) hB.le
    have hkt := hkm.le_sideCeil_sub hN hB.le gt
    have hlt := hkm.sideCeil_le hN hB.le gt
    have hk0 := hL _ List.mem_cons_self k hkm
    have hkl := le_mul_ceilDiv (N := N) hkm.one_le
    obtain ⟨a, ha1, hak, hae, hac⟩ := ih hW' hkt (by
      intro p hp k' hk'
      refine hkm.mono hk' hB (rest.pair_pos hw hW' p hp).1 ?_
      exact rest.ratio_le hw hW'
        (fun T hT indT => residual_ratio hw hW hS ind hSn max T hT indT) hB.le p hp)
    have hdis := disjoint_nbr (W := W) ind
    set l := cdiv N k with hl
    have hSY : ∀ i ∈ S, ∀ j ∈ W, J.Adj i j → j ∈ nbr J W S := fun i hi j hj hij =>
      mem_nbr.2 ⟨hj, i, hi, hij⟩
    have h1k := hkm.one_le
    have hkl' : k ≤ l := by omega
    have hmem : ∀ i ∈ W, i ∉ S → i ∉ nbr J W S → i ∈ W \ (S ∪ nbr J W S) := by
      intro i hi h1 h2
      simp only [mem_sdiff, mem_union, not_or]
      exact ⟨hi, h1, h2⟩
    have hge : ∀ i ∈ W, k ≤ if i ∈ S then k else if i ∈ nbr J W S then l else a i := by
      intro i hi
      split_ifs with h1 h2
      · exact le_rfl
      · exact hkl'
      · exact hak i (hmem i hi h1 h2)
    have hYprod : ∀ m, k ≤ m → N ≤ l * m := fun m hm =>
      hkl.trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ hm)
    refine ⟨fun i => if i ∈ S then k else if i ∈ nbr J W S then l else a i, fun i => ?_,
      fun i hi => hk0.trans (hge i hi), fun i hi j hj hij => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact h1k
      · omega
      · exact ha1 i
    · dsimp only
      by_cases hiY : i ∈ nbr J W S
      · rw [ite_eq_right (Finset.disjoint_right.1 hdis hiY), ite_eq_left hiY]
        exact hYprod _ (hge j hj)
      by_cases hjY : j ∈ nbr J W S
      · rw [ite_eq_right (Finset.disjoint_right.1 hdis hjY), ite_eq_left hjY, mul_comm]
        exact hYprod _ (hge i hi)
      have hiS : i ∉ S := fun h => hjY (hSY i h j hj hij)
      have hjS : j ∉ S := fun h => hiY (hSY j h i hi hij.symm)
      rw [ite_eq_right hiS, ite_eq_right hiY, ite_eq_right hjS, ite_eq_right hjY]
      exact hae i (hmem i hi hiS hiY) j (hmem j hj hjS hjY) hij
    · rw [sum_split hS ind]
      have e1 : ∑ i ∈ S, w i *
          ((if i ∈ S then k else if i ∈ nbr J W S then l else a i : ℕ) : ℝ) = wt w S * k := by
        rw [wt, sum_mul]
        exact sum_congr rfl fun i hi => by rw [ite_eq_left hi]
      have e2 : ∑ i ∈ nbr J W S, w i *
          ((if i ∈ S then k else if i ∈ nbr J W S then l else a i : ℕ) : ℝ)
          = wt w (nbr J W S) * l := by
        rw [wt, sum_mul]
        exact sum_congr rfl fun i hi => by
          rw [ite_eq_right (Finset.disjoint_right.1 hdis hi), ite_eq_left hi]
      have e3 : ∑ i ∈ W \ (S ∪ nbr J W S), w i *
          ((if i ∈ S then k else if i ∈ nbr J W S then l else a i : ℕ) : ℝ)
          = ∑ i ∈ W \ (S ∪ nbr J W S), w i * a i := by
        refine sum_congr rfl fun i hi => ?_
        rw [mem_sdiff, mem_union, not_or] at hi
        rw [ite_eq_right hi.2.1, ite_eq_right hi.2.2]
      rw [e1, e2, e3, hac, hkf]
      unfold runCost
      simp only [List.map_cons, List.sum_cons]
      ring

end RamaniPortCost

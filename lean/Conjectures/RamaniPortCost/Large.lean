import Conjectures.RamaniPortCost.Formula
import Conjectures.RamaniPortCost.HostGraph

/-!
# Port arrays with many rows

Section 5, conditional on the published partite decomposition theorem for the graph `J`: labels
comparable to `√N` and satisfying the product bound are realized, with prescribed fibers, once `N`
is large.  Hence `P_N = L_N` for all large `N`.
-/

namespace RamaniPortCost

open Finset

variable {V : Type*} [Fintype V]

/-- A column with prescribed fiber sizes. -/
theorem IsTarget.exists_column {N m : ℕ} {δ : Fin m → ℕ} (h : IsTarget N m δ) :
    ∃ c : Fin N → Fin m, ∀ x, fiberCard c x = δ x := by
  classical
  have e : Fin N ≃ Σ x, Fin (δ x) := Fintype.equivOfCardEq (by simp [h.2])
  refine ⟨fun r => (e r).1, fun x => ?_⟩
  rw [← card_sigma_fiber δ x, fiberCard]
  refine card_bij (fun r _ => e r) (fun r hr => by simpa using hr) (fun r _ s _ h => e.injective h)
    fun k hk => ⟨e.symm k, by simpa using hk, by simp⟩

theorem IsTarget.equitable {N m : ℕ} {δ : Fin m → ℕ} (h : IsTarget N m δ) {c : Fin N → Fin m}
    (hc : ∀ x, fiberCard c x = δ x) : EquitableColumn c := fun x y => by
  rw [hc, hc]
  have := h.1 x; have := h.1 y
  omega

/-- A decomposition of a host graph with exact degrees is a port array. -/
theorem array_of_decomposition {J : SimpleGraph V} {N : ℕ} {a : V → ℕ} {δ : ∀ i, Fin (a i) → ℕ}
    (hδ : ∀ i, IsTarget N (a i) (δ i)) {G : SimpleGraph (Σ i, Fin (a i))}
    (hdeg : ∀ i j, J.Adj i j → ∀ x, degL (fun x y => G.Adj ⟨i, x⟩ ⟨j, y⟩) x = δ i x)
    (hdec : HasPartiteDecomposition J G) {i₀ j₀ : V} (h₀ : J.Adj i₀ j₀) :
    ∃ ψ, IsPortArray J N a ψ ∧ ∀ i ∈ nonisolates J, ∀ x, fiberCard (ψ i) x = δ i x := by
  classical
  obtain ⟨H, hH, hcov⟩ := hdec
  have hfib : ∀ i j, J.Adj i j → ∀ x, (H.filter fun φ => φ i = x).card = δ i x := by
    intro i j hij x
    rw [← hdeg i j hij x, degL_eq]
    refine card_bij (fun φ _ => φ j) (fun φ hφ => ?_) (fun φ hφ φ' hφ' h => ?_) fun y hy => ?_
    · obtain ⟨h1, rfl⟩ := mem_filter.1 hφ
      exact mem_filter.2 ⟨mem_univ _, hH φ h1 i j hij⟩
    · obtain ⟨h1, rfl⟩ := mem_filter.1 hφ
      obtain ⟨h2, h3⟩ := mem_filter.1 hφ'
      exact (hcov i j _ _ (hH φ h1 i j hij)).2.unique ⟨h1, rfl, rfl⟩ ⟨h2, h3, h.symm⟩
    · obtain ⟨φ, ⟨h1, h2, h3⟩, -⟩ := (hcov i j x y (mem_filter.1 hy).2).2
      exact ⟨φ, mem_filter.2 ⟨h1, h2⟩, h3⟩
  have hcard : H.card = N := by
    rw [card_eq_sum_card_fiberwise (f := fun φ => φ i₀) (t := univ) (by simp),
      sum_congr rfl fun x _ => hfib i₀ j₀ h₀ x, (hδ i₀).2]
  have e : Fin N ≃ H := Fintype.equivOfCardEq (by simp [hcard])
  refine ⟨fun i r => (e r).1 i, fun i j hij r s hrs => ?_, fun i hi x => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hrs
    have h1 : (e r).1 i = (e s).1 i := h1
    have h2 : (e r).1 j = (e s).1 j := h2
    exact e.injective (Subtype.ext ((hcov i j _ _ (hH _ (e r).2 i j hij)).2.unique
      ⟨(e r).2, rfl, rfl⟩ ⟨(e s).2, h1.symm, h2.symm⟩))
  · obtain ⟨j, hij⟩ := mem_nonisolates.1 hi
    rw [← hfib i j hij x, fiberCard]
    refine card_bij (fun r _ => (e r).1) (fun r hr => mem_filter.2 ⟨(e r).2, (mem_filter.1 hr).2⟩)
      (fun r _ s _ h => e.injective (Subtype.ext h)) fun φ hφ => ?_
    exact ⟨e.symm ⟨φ, (mem_filter.1 hφ).1⟩, by simpa using (mem_filter.1 hφ).2, by simp⟩

omit [Fintype V] in
/-- The divisibility conditions follow from exact degrees. -/
theorem partiteDivisible_of_degrees {J : SimpleGraph V} {N : ℕ} {a : V → ℕ}
    {δ : ∀ i, Fin (a i) → ℕ} (hδ : ∀ i, IsTarget N (a i) (δ i))
    {G : SimpleGraph (Σ i, Fin (a i))} (hG : ∀ u v, G.Adj u v → J.Adj u.1 v.1)
    (hdeg : ∀ i j, J.Adj i j → ∀ x, degL (fun x y => G.Adj ⟨i, x⟩ ⟨j, y⟩) x = δ i x) :
    PartiteDivisible J G := by
  classical
  have h2 : ∀ i j x, degL (fun (x : Fin (a i)) (y : Fin (a j)) => G.Adj ⟨i, x⟩ ⟨j, y⟩) x =
      if J.Adj i j then δ i x else 0 := by
    intro i j x
    split_ifs with h
    · exact hdeg i j h x
    · rw [degL, filter_eq_empty_iff.2 fun y _ h' => h (hG _ _ h'), card_empty]
  refine ⟨⟨N, fun i j => ?_⟩, fun i x => ⟨δ i x, fun j => ?_⟩⟩
  · have h3 : (univ.filter fun p : Fin (a i) × Fin (a j) => G.Adj ⟨i, p.1⟩ ⟨j, p.2⟩).card =
        ∑ x, degL (fun (x : Fin (a i)) (y : Fin (a j)) => G.Adj ⟨i, x⟩ ⟨j, y⟩) x := by
      simp only [degL, card_filter]
      exact Fintype.sum_prod_type _
    rw [sum_congr rfl fun x _ => h2 i j x] at h3
    refine (Eq.trans ?_ h3).trans ?_
    · congr!
    · split_ifs with h
      · exact (hδ i).2
      · simp
  · refine Eq.trans ?_ (h2 i j x)
    rw [degL_eq]

/-- The lemma of Section 5 when every label, also at isolated vertices, is comparable to `√N`. -/
theorem exists_array_core (J : SimpleGraph V) (hdec : PartiteDecompositionTheorem J) {i₀ j₀ : V}
    (h₀ : J.Adj i₀ j₀) {c C : ℝ} (hc : 0 < c) (hC : 1 ≤ C) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ a : V → ℕ, (∀ i j, J.Adj i j → N ≤ a i * a j) →
      (∀ i, c * √N ≤ a i ∧ (a i : ℝ) ≤ C * √N) → ∀ δ : ∀ i, Fin (a i) → ℕ,
      (∀ i, IsTarget N (a i) (δ i)) →
      ∃ ψ, IsPortArray J N a ψ ∧ ∀ i ∈ nonisolates J, ∀ x, fiberCard (ψ i) x = δ i x := by
  classical
  have hC0 : 0 < C := by linarith
  set d := min 1 (min (c / C) (1 / C ^ 2)) with hd
  have hd0 : 0 < d := by positivity
  have hd1 : d ≤ 1 := min_le_left _ _
  have hd2 : d ≤ c / C := (min_le_right _ _).trans (min_le_left _ _)
  have hd3 : d ≤ 1 / C ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨s, η, hη, n₁, h₁⟩ := hdec d hd0
  obtain ⟨n₂, h₂⟩ := exists_host J hd0 hd1 s hη
  refine ⟨(n₁ + n₂ + 1) ^ 2, fun N hN a hprod ha δ hδ => ?_⟩
  have hsq : ((n₁ + n₂ + 1 : ℕ) : ℝ) ≤ √N := Real.le_sqrt_of_sq_le (by exact_mod_cast hN)
  have hs0 : 0 < √(N : ℝ) := lt_of_lt_of_le (by positivity) hsq
  have hN' : √(N : ℝ) * √N = N := Real.mul_self_sqrt (Nat.cast_nonneg _)
  set n := ⌊C * √N⌋₊ with hn
  have hnl : n₁ + n₂ + 1 ≤ n := by
    apply Nat.le_floor
    nlinarith
  have hnu : (n : ℝ) ≤ C * √N := Nat.floor_le (by positivity)
  have han : ∀ i, d * n ≤ a i ∧ a i ≤ n := fun i => by
    refine ⟨?_, Nat.le_floor (ha i).2⟩
    calc d * n ≤ c / C * (C * √N) := mul_le_mul hd2 hnu (Nat.cast_nonneg _) (by positivity)
      _ = c * √N := by field_simp
      _ ≤ _ := (ha i).1
  have hNd : ∀ i j, J.Adj i j → d * (a i * a j) ≤ N ∧ N ≤ a i * a j := fun i j hij => by
    refine ⟨?_, hprod i j hij⟩
    calc d * (a i * a j) ≤ 1 / C ^ 2 * (C * √N * (C * √N)) :=
          mul_le_mul hd3 (mul_le_mul (ha i).2 (ha j).2 (Nat.cast_nonneg _) (by positivity))
            (by positivity) (by positivity)
      _ = √N * √N := by field_simp
      _ = N := hN'
  have ha0 : ∀ i, (0 : ℝ) < a i := fun i => (mul_pos hc hs0).trans_le (ha i).1
  obtain ⟨G, g1, g2, g3⟩ := h₂ n (by omega) a han N hNd δ hδ
  have g2' : ∀ i j, J.Adj i j → ∀ x, degL (fun x y => G.Adj ⟨i, x⟩ ⟨j, y⟩) x = δ i x :=
    fun i j hij x => (degL_eq _ _).trans (by convert g2 i j hij x)
  refine array_of_decomposition hδ g2' (h₁ n (by omega) a han _ (fun i j => ?_)
    (fun i j => ?_) (fun i j hij => ?_) G g3 (partiteDivisible_of_degrees hδ g1 g2')) h₀
  · simp only [J.adj_comm i j, mul_comm (a i : ℝ)]
  · split_ifs with h
    · have h2 : (N : ℝ) ≤ a i * a j := by exact_mod_cast (hNd i j h).2
      have := ha0 i; have := ha0 j
      exact ⟨by positivity, (div_le_one (by positivity)).2 h2⟩
    · simp
  · rw [ite_eq_left hij, le_div_iff₀ (mul_pos (ha0 i) (ha0 j))]
    exact (hNd i j hij).1

theorem sideCeil_isTarget {N : ℕ} (hN : 1 ≤ N) :
    ∃ δ : Fin (sideCeil N) → ℕ, IsTarget N (sideCeil N) δ :=
  ⟨_, (residueCol_equitable N (sideCeil N) (sideCeil_pos hN)).isTarget⟩

/-- **The lemma of Section 5**, conditional on the published decomposition theorem.  Labels between
`c √N` and `C √N` on the nonisolated vertices, with edge products at least `N`, are realized by a
port array with arbitrarily prescribed target fibers in every column, once `N` is large in terms of
`J`, `c` and `C`.  Labels of isolated vertices are arbitrary. -/
theorem exists_array_of_decompositionTheorem (J : SimpleGraph V)
    (hdec : PartiteDecompositionTheorem J) {c C : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ a : V → ℕ, (∀ i j, J.Adj i j → N ≤ a i * a j) →
      (∀ i ∈ nonisolates J, c * √N ≤ a i ∧ (a i : ℝ) ≤ C * √N) → ∀ δ : ∀ i, Fin (a i) → ℕ,
      (∀ i, IsTarget N (a i) (δ i)) →
      ∃ ψ, IsPortArray J N a ψ ∧ ∀ i x, fiberCard (ψ i) x = δ i x := by
  classical
  by_cases hedge : ∃ i j, J.Adj i j
  swap
  · push Not at hedge
    refine ⟨0, fun N _ a _ _ δ hδ => ?_⟩
    choose ψ hψ using fun i => (hδ i).exists_column
    exact ⟨ψ, fun i j hij => absurd hij (hedge i j), hψ⟩
  obtain ⟨i₀, j₀, h₀⟩ := hedge
  obtain ⟨N₀, h⟩ := exists_array_core J hdec h₀ (c := min c 1) (C := max C 2)
    (lt_min hc one_pos) ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _))
  refine ⟨N₀ + 1, fun N hN a hprod ha δ hδ => ?_⟩
  obtain ⟨δ₀, hδ₀⟩ := sideCeil_isTarget (N := N) (by omega)
  let q : V → Σ m, Fin m → ℕ := fun i =>
    if i ∈ nonisolates J then ⟨a i, δ i⟩ else ⟨sideCeil N, δ₀⟩
  have hq : ∀ i, i ∈ nonisolates J → q i = ⟨a i, δ i⟩ := fun i hi => ite_eq_left hi
  have hq' : ∀ i, i ∉ nonisolates J → q i = ⟨sideCeil N, δ₀⟩ := fun i hi => ite_eq_right hi
  have hs1 : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ N))
  obtain ⟨ψ, h1, h2⟩ := h N (by omega) (fun i => (q i).1)
    (fun i j hij => by
      rw [hq i (mem_nonisolates.2 ⟨j, hij⟩), hq j (mem_nonisolates.2 ⟨i, hij.symm⟩)]
      exact hprod i j hij)
    (fun i => by
      by_cases hi : i ∈ nonisolates J
      · rw [hq i hi]
        exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (ha i hi).1,
          (ha i hi).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
      · rw [hq' i hi]
        constructor
        · exact (mul_le_of_le_one_left (by positivity) (min_le_right _ _)).trans (Nat.le_ceil _)
        · have h3 : (sideCeil N : ℝ) < √N + 1 := Nat.ceil_lt_add_one (by positivity)
          have h4 := mul_le_mul_of_nonneg_right (le_max_right C 2) (Real.sqrt_nonneg (N : ℝ))
          exact (h3.le.trans (by linarith)).trans h4)
    (fun i => (q i).2)
    (fun i => by
      by_cases hi : i ∈ nonisolates J
      · rw [hq i hi]; exact hδ i
      · rw [hq' i hi]; exact hδ₀)
  have key : ∀ i, ∃ col : Fin N → Fin (a i), (∀ x, fiberCard col x = δ i x) ∧
      (i ∈ nonisolates J → ∀ r s, col r = col s → ψ i r = ψ i s) := by
    intro i
    by_cases hi : i ∈ nonisolates J
    · have h3 := h2 i hi
      generalize ψ i = f at h3
      have h4 := hq i hi
      revert f
      rw [h4]
      exact fun f hf => ⟨f, hf, fun _ _ _ h => h⟩
    · obtain ⟨col, hcol⟩ := (hδ i).exists_column
      exact ⟨col, hcol, fun h => absurd h hi⟩
  choose col hcol hcol' using key
  refine ⟨col, fun i j hij r s hrs => h1 i j hij ?_, hcol⟩
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hrs
  exact Prod.ext (hcol' i (mem_nonisolates.2 ⟨j, hij⟩) r s e1)
    (hcol' j (mem_nonisolates.2 ⟨i, hij.symm⟩) r s e2)

/-- **Theorem 1 for an arbitrary graph**, conditional on the published decomposition theorem: for
all sufficiently large `N` the product bound is attained, by an array whose columns are all
equitable. -/
theorem portCost_eq_of_decompositionTheorem (J : SimpleGraph V) {w : V → ℝ} (hw : ∀ i, 0 < w i)
    (hdec : PartiteDecompositionTheorem J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, portCost J w N = productCost J w N ∧
      ∃ a, EquitablyRealizable J N a ∧ cost w a = portCost J w N := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨1, fun N hN => ?_⟩
    have hr : EquitablyRealizable J N fun _ => 1 :=
      ⟨fun i => hV.elim i, fun i => hV.elim i, fun i => hV.elim i⟩
    obtain ⟨b, -, hb⟩ := (productCost_isLeast J hw (N := N)).1
    have hc : cost w (fun _ => 1) = productCost J w N := by rw [← hb]; simp [cost]
    have := portCost_eq_of_realizable J hw hN hr.realizable hc
    exact ⟨this, _, hr, hc.trans this.symm⟩
  obtain ⟨m, -, hm⟩ := exists_min_image univ w univ_nonempty
  have hm' : ∀ i, w m ≤ w i := fun i => hm i (mem_univ i)
  set U := ∑ i, w i with hU
  have hU0 : 0 < U := sum_pos (fun i _ => hw i) univ_nonempty
  set C := 2 * U / w m with hC
  have hm0 := hw m
  have hC0 : 0 < C := by positivity
  obtain ⟨N₀, h⟩ := exists_array_of_decompositionTheorem J hdec (c := 1 / C) (C := C)
    (by positivity)
  refine ⟨N₀ + 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  have hs1 : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hN1)
  have hs0 : 0 < √(N : ℝ) := by linarith
  have hNs : √(N : ℝ) * √N = N := Real.mul_self_sqrt (Nat.cast_nonneg _)
  obtain ⟨a, ha, hca⟩ := (productCost_isLeast J hw (N := N)).1
  have hle : productCost J w N ≤ U * (2 * √N) := by
    refine ((productCost_isLeast J hw).2 ⟨fun _ => sideCeil N, productFeasible_const J
      (sideCeil_pos hN1) (le_sideCeil_sq N), rfl⟩).trans ?_
    rw [cost, ← sum_mul]
    refine mul_le_mul_of_nonneg_left ?_ hU0.le
    have : (sideCeil N : ℝ) < √N + 1 := Nat.ceil_lt_add_one hs0.le
    linarith
  have hup : ∀ i, (a i : ℝ) ≤ C * √N := fun i => by
    have h1 : w i * a i ≤ U * (2 * √N) := by
      refine le_trans ?_ (hca.le.trans hle)
      exact single_le_sum (f := fun i => w i * (a i : ℝ))
        (fun j _ => mul_nonneg (hw j).le (Nat.cast_nonneg _)) (mem_univ i)
    have h2 : w m * a i ≤ w i * a i := mul_le_mul_of_nonneg_right (hm' i) (Nat.cast_nonneg _)
    rw [hC, div_mul_eq_mul_div, le_div_iff₀ hm0]
    linarith
  have hlow : ∀ i ∈ nonisolates J, 1 / C * √N ≤ a i := fun i hi => by
    obtain ⟨j, hij⟩ := mem_nonisolates.1 hi
    have h1 : (N : ℝ) ≤ a i * a j := by exact_mod_cast ha.2 i j hij
    have h2 : (a i : ℝ) * a j ≤ a i * (C * √N) := mul_le_mul_of_nonneg_left (hup j)
      (Nat.cast_nonneg _)
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hC0]
    refine le_of_mul_le_mul_right ?_ hs0
    rw [hNs]
    linarith
  choose δ hδ using fun i => (⟨_, (residueCol_equitable N (a i) (ha.1 i)).isTarget⟩ :
    ∃ δ, IsTarget N (a i) δ)
  obtain ⟨ψ, h1, h2⟩ := h N (by omega) a ha.2 (fun i hi => ⟨hlow i hi, hup i⟩) δ hδ
  have heq := portCost_eq_of_realizable J hw hN1 ⟨ψ, h1⟩ hca
  exact ⟨heq, a, ⟨ψ, h1, fun i => (hδ i).equitable (h2 i)⟩, hca.trans heq.symm⟩

/-- Changing finitely many values of a function does not affect a bounded error. -/
theorem exists_bound_of_eventually {f g : ℕ → ℝ} {K : ℝ} {N₀ : ℕ}
    (h : ∀ N ≥ N₀, |f N - g N| ≤ K) : ∃ K', ∀ N, 1 ≤ N → |f N - g N| ≤ K' := by
  refine ⟨max K (∑ N ∈ range N₀, |f N - g N|), fun N _ => ?_⟩
  rcases le_or_gt N₀ N with hN | hN
  · exact (h N hN).trans (le_max_left _ _)
  · exact (single_le_sum (f := fun N => |f N - g N|) (fun _ _ => abs_nonneg _)
      (mem_range.2 hN)).trans (le_max_right _ _)

/-- **Equation (3)**, conditional on the published decomposition theorem:
`P_N = w(Z) + C √N + O(1)`, for the leading coefficient `C` of any run of the greedy procedure. -/
theorem portCost_asymptotic (J : SimpleGraph V) {w : V → ℝ} (hw : ∀ i, 0 < w i)
    (hdec : PartiteDecompositionTheorem J) {L : List (ℝ × ℝ)} {R : Finset V}
    (h : Reduction J w (nonisolates J) L R) :
    ∃ K, ∀ N, 1 ≤ N →
      |portCost J w N - (wt w (isolates J) + leadCoeff w L R * √N)| ≤ K := by
  obtain ⟨K, hK⟩ := productCost_asymptotic J hw h
  obtain ⟨N₀, hN₀⟩ := portCost_eq_of_decompositionTheorem J hw hdec
  exact exists_bound_of_eventually (N₀ := N₀ + 1) fun N hN => by
    rw [(hN₀ N (by omega)).1]; exact hK N (by omega)

end RamaniPortCost

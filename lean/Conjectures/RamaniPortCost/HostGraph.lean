import Conjectures.RamaniPortCost.Host

/-!
# The host graph with exact degrees

All pairs of classes of a random typical graph are corrected simultaneously.
-/

namespace RamaniPortCost

open Finset

variable {V : Type*} [Fintype V]

open Classical in
/-- The host graph of Section 5: typical, supported on `J`, and with prescribed exact degrees. -/
theorem exists_host (J : SimpleGraph V) {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (s : ℕ) {η : ℝ}
    (hη : 0 < η) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ a : V → ℕ, (∀ i, d * n ≤ a i ∧ a i ≤ n) →
      ∀ N : ℕ, (∀ i j, J.Adj i j → d * (a i * a j) ≤ N ∧ N ≤ a i * a j) →
      ∀ δ : ∀ i, Fin (a i) → ℕ, (∀ i, IsTarget N (a i) (δ i)) →
      ∃ G : SimpleGraph (Σ i, Fin (a i)), (∀ u v, G.Adj u v → J.Adj u.1 v.1) ∧
        (∀ i j, J.Adj i j → ∀ x,
          (univ.filter fun y : Fin (a j) => G.Adj ⟨i, x⟩ ⟨j, y⟩).card = δ i x) ∧
        Typical G η s fun i j => if J.Adj i j then (N : ℝ) / (a i * a j) else 0 := by
  set β := η * d ^ (s + 1) with hβ
  have hβ0 : 0 < β := by positivity
  set κ := β / (2 * (s + 1)) with hκ
  have hκ0 : 0 < κ := by positivity
  obtain ⟨ε₁, hε₁, n₁, h₁⟩ := pair_correct hd hd1 hκ0
  set ε := min ε₁ (β / 2) with hε
  have hε0 : 0 < ε := lt_min hε₁ (by positivity)
  obtain ⟨n₂, h₂⟩ := exists_random J (max s 2) hε0
  refine ⟨n₁ + n₂ + 1, fun n hn a ha N hN δ hδ => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ha0 : ∀ i, (0 : ℝ) < a i := fun i => (mul_pos hd hn0).trans_le (ha i).1
  let D : V → V → ℝ := fun i j => if J.Adj i j then (N : ℝ) / (a i * a j) else 0
  have hDadj : ∀ {i j}, J.Adj i j → D i j = N / (a i * a j) := fun h => ite_eq_left h
  have hDsymm : ∀ i j, D i j = D j i := fun i j => by
    simp only [D, J.adj_comm i j, mul_comm (a i : ℝ)]
  have hDd : ∀ {i j}, J.Adj i j → d ≤ D i j ∧ D i j ≤ 1 := fun {i j} h => by
    rw [hDadj h, le_div_iff₀ (mul_pos (ha0 i) (ha0 j)), div_le_one (mul_pos (ha0 i) (ha0 j))]
    exact ⟨(hN i j h).1, by exact_mod_cast (hN i j h).2⟩
  have hD01 : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1 := fun i j => by
    by_cases h : J.Adj i j
    · exact ⟨hd.le.trans (hDd h).1, (hDd h).2⟩
    · simp [D, h]
  obtain ⟨G₀, hG₀, hc⟩ := h₂ n (by omega) a (fun i => (ha i).2) D hDsymm hD01
  have hεn : ε * n ≤ ε₁ * n := mul_le_mul_of_nonneg_right (min_le_left _ _) hn0.le
  -- degrees into one class
  have hdeg : ∀ i j, J.Adj i j → ∀ x : Fin (a i),
      |((univ.filter fun y : Fin (a j) => G₀.Adj ⟨i, x⟩ ⟨j, y⟩).card : ℝ) - N / a i| ≤
        ε₁ * n := by
    intro i j hij x
    have h := hc {⟨i, x⟩} (by simp) j (by simpa using hij)
    simp only [mem_singleton, forall_eq, prod_singleton] at h
    rw [hDadj hij] at h
    have e : (a j : ℝ) * (N / (a i * a j)) = N / a i := by
      have := ha0 i; have := ha0 j; field_simp
    rw [e] at h
    exact h.trans hεn
  have hcodeg : ∀ i j, J.Adj i j → ∀ u v : Fin (a j), u ≠ v →
      |((univ.filter fun x : Fin (a i) => G₀.Adj ⟨j, u⟩ ⟨i, x⟩ ∧ G₀.Adj ⟨j, v⟩ ⟨i, x⟩).card : ℝ) -
        (N / (a i * a j)) ^ 2 * a i| ≤ ε₁ * n := by
    intro i j hij u v huv
    have hne : (⟨j, u⟩ : Σ i, Fin (a i)) ≠ ⟨j, v⟩ :=
      fun h => huv (sigma_mk_injective (β := fun i => Fin (a i)) h)
    have h := hc {⟨j, u⟩, ⟨j, v⟩} ((card_le_two).trans (le_max_right _ _)) i
      (by simpa using hij.symm)
    rw [prod_pair hne] at h
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at h
    rw [hDadj hij.symm, mul_comm (a j : ℝ) (a i)] at h
    have e : (a i : ℝ) * (N / (a i * a j) * (N / (a i * a j))) =
        (N / (a i * a j)) ^ 2 * a i := by ring
    rw [e] at h
    exact h.trans hεn
  have hpair : ∀ i j, ∃ R : Fin (a i) → Fin (a j) → Prop, J.Adj i j →
      (∀ x, degL R x = δ i x) ∧ (∀ y, degR R y = δ j y) ∧
      (∀ x, (chL (fun x y => G₀.Adj ⟨i, x⟩ ⟨j, y⟩) R x : ℝ) ≤ κ * n) ∧
      ∀ y, (chR (fun x y => G₀.Adj ⟨i, x⟩ ⟨j, y⟩) R y : ℝ) ≤ κ * n := by
    intro i j
    by_cases hij : J.Adj i j
    swap
    · exact ⟨fun _ _ => True, fun h => absurd h hij⟩
    obtain ⟨R, hR⟩ := h₁ n (by omega) (a i) (a j) N (ha i).1 (ha i).2 (ha j).1 (ha j).2
      (hN i j hij).1 (hN i j hij).2 (δ i) (δ j) (hδ i) (hδ j)
      (fun x y => G₀.Adj ⟨i, x⟩ ⟨j, y⟩)
      (fun x => by rw [degL_eq]; exact hdeg i j hij x)
      (fun y => by
        rw [degR_eq]
        simp only [G₀.adj_comm _ ⟨j, y⟩]
        exact hdeg j i hij.symm y)
      (fun u v huv => by
        rw [degR_eq]
        simp only [G₀.adj_comm _ ⟨j, _⟩]
        exact hcodeg i j hij u v huv)
    exact ⟨R, fun _ => hR⟩
  choose R hR using hpair
  let e := Fintype.equivFin V
  obtain ⟨G, hGadj⟩ : ∃ G : SimpleGraph (Σ i, Fin (a i)), ∀ u v, G.Adj u v ↔
      J.Adj u.1 v.1 ∧ if e u.1 < e v.1 then R u.1 v.1 u.2 v.2 else R v.1 u.1 v.2 u.2 := by
    refine ⟨⟨_, ⟨fun u v h => ⟨h.1.symm, ?_⟩⟩, ⟨fun u h => J.loopless.irrefl _ h.1⟩⟩,
      fun _ _ => Iff.rfl⟩
    have hne : e u.1 ≠ e v.1 := fun h' => h.1.ne (e.injective h')
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · simpa [hlt, hlt.not_gt] using h.2
    · simpa [hlt, hlt.not_gt] using h.2
  have hG : ∀ i j, J.Adj i j → ∀ x,
      (univ.filter fun y : Fin (a j) => G.Adj ⟨i, x⟩ ⟨j, y⟩).card = δ i x ∧
      ((univ.filter fun y : Fin (a j) =>
        ¬(G₀.Adj ⟨i, x⟩ ⟨j, y⟩ ↔ G.Adj ⟨i, x⟩ ⟨j, y⟩)).card : ℝ) ≤ κ * n := by
    intro i j hij x
    have hne : e i ≠ e j := fun h' => hij.ne (e.injective h')
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hadj : ∀ y, G.Adj ⟨i, x⟩ ⟨j, y⟩ ↔ R i j x y := fun y => by simp [hGadj, hij, hlt]
      simp only [hadj]
      exact ⟨(hR i j hij).1 x, (hR i j hij).2.2.1 x⟩
    · have hadj : ∀ y, G.Adj ⟨i, x⟩ ⟨j, y⟩ ↔ R j i y x := fun y => by
        simp [hGadj, hij, hlt.not_gt]
      simp only [hadj, G₀.adj_comm ⟨i, x⟩]
      exact ⟨(hR j i hij.symm).2.1 x, (hR j i hij.symm).2.2.2 x⟩
  refine ⟨G, fun u v h => ((hGadj u v).1 h).1, fun i j hij x => (hG i j hij x).1, fun T hT i => ?_⟩
  change |_ - (a i : ℝ) * ∏ v ∈ T, D v.1 i| ≤ η * (a i * ∏ v ∈ T, D v.1 i)
  by_cases hTi : ∀ v ∈ T, J.Adj v.1 i
  swap
  · push Not at hTi
    obtain ⟨v, hv, hvi⟩ := hTi
    rw [prod_eq_zero hv (by simp [D, hvi]), filter_eq_empty_iff.2 fun y _ h => hvi ((hGadj _ _).1 (h v hv)).1]
    simp
  have h0 := hc T (hT.trans (le_max_left _ _)) i hTi
  have hε2 : ε * n ≤ β / 2 * n := mul_le_mul_of_nonneg_right (min_le_right _ _) hn0.le
  set A := univ.filter fun y : Fin (a i) => ∀ v ∈ T, G.Adj v ⟨i, y⟩ with hA
  set A₀ := univ.filter fun y : Fin (a i) => ∀ v ∈ T, G₀.Adj v ⟨i, y⟩ with hA₀
  let Ch : (Σ i, Fin (a i)) → Finset (Fin (a i)) := fun v =>
    univ.filter fun y => ¬(G₀.Adj v ⟨i, y⟩ ↔ G.Adj v ⟨i, y⟩)
  have hChc : ((T.biUnion Ch).card : ℝ) ≤ s * (κ * n) := by
    calc ((T.biUnion Ch).card : ℝ) ≤ ∑ v ∈ T, ((Ch v).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ _v ∈ T, κ * n := sum_le_sum fun v hv => (hG v.1 i (hTi v hv) v.2).2
      _ = T.card * (κ * n) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ s * (κ * n) := mul_le_mul_of_nonneg_right (by exact_mod_cast hT) (by positivity)
  have hAA : A ⊆ A₀ ∪ T.biUnion Ch := by
    intro y hy
    simp only [hA, hA₀, Ch, mem_union, mem_filter, mem_univ, true_and, mem_biUnion] at hy ⊢
    by_contra hno
    push Not at hno
    obtain ⟨⟨v, hv, hv'⟩, h⟩ := hno
    exact hv' ((h v hv).2 (hy v hv))
  have hAA' : A₀ ⊆ A ∪ T.biUnion Ch := by
    intro y hy
    simp only [hA, hA₀, Ch, mem_union, mem_filter, mem_univ, true_and, mem_biUnion] at hy ⊢
    by_contra hno
    push Not at hno
    obtain ⟨⟨v, hv, hv'⟩, h⟩ := hno
    exact hv' ((h v hv).1 (hy v hv))
  have c1 : (A.card : ℝ) ≤ A₀.card + (T.biUnion Ch).card := by
    exact_mod_cast (card_le_card hAA).trans (card_union_le _ _)
  have c2 : (A₀.card : ℝ) ≤ A.card + (T.biUnion Ch).card := by
    exact_mod_cast (card_le_card hAA').trans (card_union_le _ _)
  have hsκ : s * (κ * n) ≤ β / 2 * n := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hn0.le
    rw [hκ, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have htarget : β * n ≤ η * (a i * ∏ v ∈ T, D v.1 i) := by
    have h1 : d ^ s ≤ ∏ v ∈ T, D v.1 i :=
      calc d ^ s ≤ d ^ T.card := pow_le_pow_of_le_one hd.le hd1 hT
        _ = ∏ _v ∈ T, d := by rw [prod_const]
        _ ≤ _ := prod_le_prod₀ (fun _ _ => hd.le) fun v hv => (hDd (hTi v hv)).1
    have h2 : d * n * d ^ s ≤ a i * ∏ v ∈ T, D v.1 i :=
      mul_le_mul (ha i).1 h1 (by positivity) (ha0 i).le
    have h3 : β * n = η * (d * n * d ^ s) := by rw [hβ]; ring
    rw [h3]
    exact mul_le_mul_of_nonneg_left h2 hη.le
  rw [abs_le] at h0 ⊢
  constructor <;> linarith [h0.1, h0.2]

end RamaniPortCost

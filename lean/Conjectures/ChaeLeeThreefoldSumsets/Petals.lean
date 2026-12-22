import Conjectures.ChaeLeeThreefoldSumsets.Count

/-!
Weighted count of the pairs of equations that can live on one petal.
-/

namespace ChaeLeeThreefoldSumsets

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The petals attached to a core `K` and a family `L` of label pairs. -/
def petals (D K : Finset G) (r U J P : ℕ) (L : Finset (G × G)) : Finset (Finset G) :=
  univ.filter fun V => ∃ cw ∈ L, ∃ (E : Finset G) (m : G → ℕ),
    E ∈ edges D r cw.1 ∧ Disjoint E K ∧ (∀ v, m v ≤ r) ∧ supp m ⊆ D ∧ (supp m).card ≤ J ∧
    (∀ v ∈ supp m, ker G (m v) ≤ U) ∧ ∑ v, m v • v = cw.2 ∧ (supp m \ K).Nonempty ∧
    1 ≤ (E \ supp m).card ∧ (E \ supp m).card ≤ P ∧ V = (E ∪ supp m) \ K

/-- The desired equation determines one more vertex. -/
lemma petal_leaf (D S : Finset G) {r P j : ℕ} (c : G) {θ X : ℝ} (h0 : 0 ≤ θ)
    (hX : D.card * θ ≤ X) (hX1 : 1 ≤ X) (hr : S.card = j) (hjr : j ≤ r) (Q : Finset (Finset G))
    (hQ : ∀ V ∈ Q, ∃ A₂ ⊆ S, ∃ A₁ : Finset G, A₁ ⊆ D ∧ A₁.card + A₂.card = r ∧ 1 ≤ A₁.card ∧
      A₁.card ≤ P ∧ ∑ x ∈ A₁, x = c - ∑ x ∈ A₂, x ∧ Disjoint A₁ S ∧ V = A₁ ∪ S) :
    ∑ V ∈ Q, θ ^ V.card ≤ 2 ^ r * (θ * X ^ (P - 1) * θ ^ j) := by
  have hn : 0 ≤ θ * X ^ (P - 1) * θ ^ j :=
    mul_nonneg (mul_nonneg h0 (pow_nonneg (by linarith) _)) (pow_nonneg h0 _)
  refine (sum_cover Q S.powerset (fun A₂ V => ∃ A₁ : Finset G, A₁ ⊆ D ∧ A₁.card + A₂.card = r ∧
    1 ≤ A₁.card ∧ A₁.card ≤ P ∧ ∑ x ∈ A₁, x = c - ∑ x ∈ A₂, x ∧ Disjoint A₁ S ∧ V = A₁ ∪ S)
    _ (fun _ => pow_nonneg h0 _) (θ * X ^ (P - 1) * θ ^ j) ?_ ?_).trans ?_
  · intro V hV
    obtain ⟨A₂, h, h'⟩ := hQ V hV
    exact ⟨A₂, Finset.mem_powerset.2 h, h'⟩
  · intro A₂ _ T _ hT
    by_cases hp : 1 ≤ r - A₂.card ∧ r - A₂.card ≤ P
    · have h1 : ∑ V ∈ T, θ ^ V.card = T.card * θ ^ (r - A₂.card + j) := by
        rw [Finset.sum_congr rfl (g := fun _ => θ ^ (r - A₂.card + j))]
        · simp
        · intro V hV
          obtain ⟨A₁, _, h2, _, _, _, h6, rfl⟩ := hT V hV
          rw [Finset.card_union_of_disjoint h6, hr]; congr 2; omega
      have h2 : T.card ≤ (edges D (r - A₂.card) (c - ∑ x ∈ A₂, x)).card := by
        have key : ∀ V ∈ T, V \ S ∈ edges D (r - A₂.card) (c - ∑ x ∈ A₂, x) ∧ V = (V \ S) ∪ S := by
          intro V hV
          obtain ⟨A₁, h1, h2, _, _, h5, h6, rfl⟩ := hT V hV
          have e : (A₁ ∪ S) \ S = A₁ := by
            rw [Finset.union_sdiff_right]; exact Finset.sdiff_eq_self_of_disjoint h6
          rw [e]; exact ⟨mem_edges.2 ⟨⟨h1, by omega⟩, h5⟩, rfl⟩
        refine Finset.card_le_card_of_injOn (fun V => V \ S) (fun V hV => (key V hV).1) ?_
        intro V₁ h₁ V₂ h₂ h
        rw [(key V₁ h₁).2, (key V₂ h₂).2]; dsimp only at h; rw [h]
      have h3 : (T.card : ℝ) ≤ (D.card : ℝ) ^ (r - A₂.card - 1) := by
        exact_mod_cast h2.trans (edges_card D hp.1 _)
      rw [h1, pow_add, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg h0 _)
      refine (mul_le_mul_of_nonneg_right h3 (pow_nonneg h0 _)).trans ?_
      exact theta_pow_le (Nat.cast_nonneg _) h0 hX hX1 hp.1 hp.2
    · have : T = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro V hV
        obtain ⟨A₁, _, h2, h3, h4, _⟩ := hT V hV
        exact hp ⟨by omega, by omega⟩
      rw [this]; simpa using hn
  · refine mul_le_mul_of_nonneg_right ?_ hn
    rw [Finset.card_powerset, hr]; push_cast
    exact pow_le_pow_right₀ (by norm_num) hjr

lemma Kfun_card (K : Finset G) (r a : ℕ) (hK : K.card ≤ a) :
    (Fintype.piFinset fun v => if v ∈ K then Finset.range (r + 1) else {0}).card ≤ (r + 1) ^ a := by
  rw [Fintype.card_piFinset]
  have : ∀ v : G, (if v ∈ K then Finset.range (r + 1) else {0}).card
      = if v ∈ K then r + 1 else 1 := by intro v; split_ifs <;> simp
  simp_rw [this]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  exact Nat.pow_le_pow_right (by omega) hK

lemma petals_weight (D K : Finset G) {r U J P : ℕ} (L : Finset (G × G)) {θ X : ℝ} (h0 : 0 ≤ θ)
    (hX : D.card * θ ≤ X) (hX1 : 1 ≤ X) (hJ : J ≤ r) (hK : K.card ≤ 2 * r) :
    ∑ V ∈ petals D K r U J P L, θ ^ V.card ≤
      L.card * ((r + 1) ^ (2 * r) * r) * (r ^ r * U * 2 ^ r) *
        (θ * X ^ (J - 1) * (θ * X ^ (P - 1))) := by
  have hXn : 0 ≤ X := by linarith
  have hn : 0 ≤ (r ^ r * U * 2 ^ r) * (θ * X ^ (J - 1) * (θ * X ^ (P - 1))) := by positivity
  set KF := Fintype.piFinset fun v => if v ∈ K then Finset.range (r + 1) else {0} with hKF
  refine (sum_cover _ (L ×ˢ KF ×ˢ Finset.Icc 1 J)
    (fun i V => ∃ (E : Finset G) (m : G → ℕ),
      E ∈ edges D r i.1.1 ∧ Disjoint E K ∧ (∀ v, m v ≤ r) ∧ supp m ⊆ D ∧ (supp m).card ≤ J ∧
      (∀ v ∈ supp m, ker G (m v) ≤ U) ∧ ∑ v, m v • v = i.1.2 ∧
      1 ≤ (E \ supp m).card ∧ (E \ supp m).card ≤ P ∧ V = (E ∪ supp m) \ K ∧
      i.2.1 = (fun v => if v ∈ K then m v else 0) ∧ (supp m \ K).card = i.2.2)
    _ (fun _ => pow_nonneg h0 _)
    ((r ^ r * U * 2 ^ r) * (θ * X ^ (J - 1) * (θ * X ^ (P - 1)))) ?_ ?_).trans ?_
  · intro V hV
    obtain ⟨cw, hcw, E, m, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
      (Finset.mem_filter.1 hV).2
    refine ⟨(cw, fun v => if v ∈ K then m v else 0, (supp m \ K).card), ?_,
      E, m, h1, h2, h3, h4, h5, h6, h7, h9, h10, h11, rfl, rfl⟩
    simp only [Finset.mem_product, Finset.mem_Icc]
    refine ⟨hcw, ?_, Finset.card_pos.2 h8, (Finset.card_le_card Finset.sdiff_subset).trans h5⟩
    rw [hKF, Fintype.mem_piFinset]; intro v
    split_ifs
    · exact Finset.mem_range.2 (Nat.lt_succ_of_le (h3 v))
    · simp
  · rintro ⟨⟨c, w⟩, κ, j⟩ hi T _ hT
    simp only [Finset.mem_product, Finset.mem_Icc] at hi
    obtain ⟨_, _, hj1, hj2⟩ := hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    set M := (coefs D r (j + 1)).filter fun m => (∀ v ∈ supp m, ker G (m v) ≤ U) ∧
      ∑ v, m v • v = w - ∑ v, κ v • v with hM
    have hMc : (M.card : ℝ) ≤ (D.card * r) ^ j * r * U := by
      exact_mod_cast coefs_eq_card D r U j _
    have hn2 : 0 ≤ (2:ℝ) ^ r * (θ * X ^ (P - 1) * θ ^ (j + 1)) := by positivity
    refine (sum_cover T M (fun m' V => ∃ A₂ ⊆ supp m', ∃ A₁ : Finset G, A₁ ⊆ D ∧
      A₁.card + A₂.card = r ∧ 1 ≤ A₁.card ∧
      A₁.card ≤ P ∧ ∑ x ∈ A₁, x = c - ∑ x ∈ A₂, x ∧ Disjoint A₁ (supp m') ∧ V = A₁ ∪ supp m')
      _ (fun _ => pow_nonneg h0 _) (2 ^ r * (θ * X ^ (P - 1) * θ ^ (j + 1))) ?_ ?_).trans ?_
    · intro V hV
      obtain ⟨E, m, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hT V hV
      dsimp only at h1 h7 h11 h12
      obtain ⟨⟨e1, e2⟩, e3⟩ := mem_edges.1 h1
      have hs : supp (fun v => if v ∈ K then 0 else m v) = supp m \ K := by
        ext v; simp only [mem_supp, Finset.mem_sdiff]; split_ifs <;> simp_all
      refine ⟨fun v => if v ∈ K then 0 else m v, ?_, ?_⟩
      · refine Finset.mem_filter.2 ⟨mem_coefs.2 ⟨fun v => ?_, ?_, ?_⟩, ?_, ?_⟩
        · split_ifs
          · omega
          · exact h3 v
        · rw [hs]; exact Finset.sdiff_subset.trans h4
        · rw [hs, h12]
        · intro v hv
          rw [hs, Finset.mem_sdiff] at hv
          simp only [hv.2, ite_false]; exact h6 v hv.1
        · rw [← h7, h11, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hv : v ∈ K <;> simp [hv]
      · rw [hs]
        refine ⟨E ∩ supp m, ?_, E \ supp m, Finset.sdiff_subset.trans e1, ?_, h8, h9, ?_, ?_, ?_⟩
        · intro v hv
          rw [Finset.mem_inter] at hv
          exact Finset.mem_sdiff.2 ⟨hv.2, Finset.disjoint_left.1 h2 hv.1⟩
        · rw [Finset.card_sdiff_add_card_inter, e2]
        · rw [← e3, ← Finset.sum_inter_add_sum_sdiff E (supp m)]; abel
        · exact Finset.disjoint_of_subset_right Finset.sdiff_subset Finset.sdiff_disjoint
        · rw [h10]; ext v
          have : v ∈ E → v ∉ K := fun h => Finset.disjoint_left.1 h2 h
          simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
    · intro m' hm' S _ hS
      have hc := (mem_coefs.1 (Finset.mem_filter.1 hm').1).2.2
      exact petal_leaf D (supp m') c h0 hX hX1 hc (hj2.trans hJ) S hS
    · refine (mul_le_mul_of_nonneg_right hMc hn2).trans ?_
      have h1 := theta_pow_le (Nat.cast_nonneg D.card) h0 hX hX1 hj1 hj2
      rw [Nat.add_sub_cancel] at h1
      have h2 : (r:ℝ) ^ j * r ≤ r ^ r := by
        rw [← pow_succ]
        rcases Nat.eq_zero_or_pos r with rfl | hr
        · omega
        · exact pow_le_pow_right₀ (by exact_mod_cast hr) (hj2.trans hJ)
      calc ((D.card:ℝ) * r) ^ j * r * U * (2 ^ r * (θ * X ^ (P - 1) * θ ^ (j + 1)))
          = ((r:ℝ) ^ j * r) * (U * 2 ^ r) * (((D.card:ℝ) ^ j * θ ^ (j + 1)) * (θ * X ^ (P - 1))) := by
            rw [mul_pow]; ring
        _ ≤ (r:ℝ) ^ r * (U * 2 ^ r) * ((θ * X ^ (J - 1)) * (θ * X ^ (P - 1))) := by gcongr
        _ = _ := by ring
  · rw [mul_assoc (L.card * _ : ℝ)]
    refine mul_le_mul_of_nonneg_right ?_ hn
    rw [Finset.card_product, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
    exact_mod_cast Nat.mul_le_mul_left _ (Nat.mul_le_mul (Kfun_card K r _ hK) hJ)

end

end ChaeLeeThreefoldSumsets

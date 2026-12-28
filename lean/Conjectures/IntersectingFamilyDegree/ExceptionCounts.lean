import Conjectures.IntersectingFamilyDegree.Shadow
import Conjectures.IntersectingFamilyDegree.Numeric

/-!
# Counting around the exceptions

`V` has `2k+m-1` points, `A ⊆ V` has `k+1` points, `𝒢` is a family of `k`-subsets of `V`, and `ℋ`
contains every `(k-1)`-subset of `V` that misses some member of `𝒢`. These are the exact
inequalities behind Sections 5 and 6 of the written proof.
-/

open Finset

namespace IntersectingFamilyDegree

variable {α : Type*} [DecidableEq α]

/-- The data of Section 4: `𝒢` are the members that avoid the centre and `ℋ` contains the star
members that they exclude, with the centre removed. -/
structure Exceptions (V A : Finset α) (𝒢 ℋ : Finset (Finset α)) (k m : ℕ) : Prop where
  two_le : 2 ≤ m
  three_le : 3 ≤ k
  card_V : #V = 2 * k + m - 1
  A_sub : A ⊆ V
  card_A : #A = k + 1
  sized : 𝒢 ⊆ powersetCard k V
  sizedH : ℋ ⊆ powersetCard (k - 1) V
  excluded : ∀ K ∈ 𝒢, ∀ L ⊆ V, #L = k - 1 → Disjoint L K → L ∈ ℋ
  degree_lt : ∀ j ∈ A, degree ℋ j < degree 𝒢 j

namespace Exceptions

variable {V A : Finset α} {𝒢 ℋ : Finset (Finset α)} {k m : ℕ}

lemma mem_prop (h : Exceptions V A 𝒢 ℋ k m) {K : Finset α} (hK : K ∈ 𝒢) : K ⊆ V ∧ #K = k :=
  mem_powersetCard.1 (h.sized hK)

/-- The total number of omissions of points of `A`. -/
lemma sum_omit (h : Exceptions V A 𝒢 ℋ k m) :
    ∑ K ∈ 𝒢, #(A \ K) + ∑ j ∈ A, degree 𝒢 j = (k + 1) * #𝒢 := by
  rw [sum_degree, ← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun K _ => ?_
  rw [← h.card_A, card_sdiff_add_card_inter]

lemma one_le_omit (h : Exceptions V A 𝒢 ℋ k m) {K : Finset α} (hK : K ∈ 𝒢) : 1 ≤ #(A \ K) := by
  have h1 := card_sdiff_add_card_inter A K
  have h2 := card_le_card (inter_subset_right : A ∩ K ⊆ K)
  rw [(h.mem_prop hK).2] at h2
  rw [h.card_A] at h1
  omega

/-- The link inequality of Section 5. -/
lemma link (h : Exceptions V A 𝒢 ℋ k m) {j : α} (hj : j ∈ A) {t : ℕ} (ht : 1 ≤ t) (htk : t ≤ k + 1)
    (hg : #𝒢 ≤ (k + m - 2 + t - 1).choose (k + m - 2)) :
    (#𝒢 - degree 𝒢 j) * (k + m - 2 + t - 1).choose (k - 2)
      ≤ degree ℋ j * (k + m - 2 + t - 1).choose (k + m - 2) := by
  have h2 := h.two_le
  have h3 := h.three_le
  have hjV := h.A_sub hj
  set 𝒜 := (𝒢.filter (fun K => j ∉ K)).image (fun K => (V.erase j) \ K) with h𝒜
  have hinj : Set.InjOn (fun K => (V.erase j) \ K) (𝒢.filter (fun K => j ∉ K) : Set (Finset α)) := by
    intro K hK K' hK' he
    rw [mem_coe, mem_filter] at hK hK'
    have e1 : ∀ K, K ∈ 𝒢 → j ∉ K → V.erase j \ (V.erase j \ K) = K := by
      intro K hK hjK
      rw [sdiff_sdiff_right_self]
      exact inter_eq_right.2 (subset_erase.2 ⟨(h.mem_prop hK).1, hjK⟩)
    rw [← e1 K hK.1 hK.2, ← e1 K' hK'.1 hK'.2]
    exact congrArg _ he
  have hcard : #𝒜 = #𝒢 - degree 𝒢 j := by
    rw [h𝒜, card_image_of_injOn hinj, card_filter_notMem]
  have hVe : #(V.erase j) = 2 * k + m - 2 := by
    rw [card_erase_of_mem hjV, h.card_V]; omega
  have hsub : 𝒜 ⊆ powersetCard (k + m - 2) (V.erase j) := by
    intro X hX
    obtain ⟨K, hK, rfl⟩ := mem_image.1 hX
    rw [mem_filter] at hK
    rw [mem_powersetCard]
    refine ⟨sdiff_subset, ?_⟩
    rw [card_sdiff_of_subset (subset_erase.2 ⟨(h.mem_prop hK.1).1, hK.2⟩), hVe,
      (h.mem_prop hK.1).2]
    omega
  have := shadow_ratio (ℬ := (ℋ.filter (fun L => j ∈ L)).image (fun L => L.erase j))
    (u := k - 2) (x := k + m - 2 + t - 1) hsub (by rw [hcard]; omega) (by omega)
    (by rw [hVe]; omega) (by omega) ?_
  · rw [hcard] at this
    exact this.trans (Nat.mul_le_mul_right _ card_image_le)
  · intro X hX B hB hBc
    obtain ⟨K, hK, rfl⟩ := mem_image.1 hX
    rw [mem_filter] at hK
    have hjB : j ∉ B := fun hh => notMem_erase j V (mem_sdiff.1 (hB hh)).1
    rw [mem_image]
    refine ⟨insert j B, ?_, erase_insert hjB⟩
    rw [mem_filter]
    refine ⟨h.excluded K hK.1 _ ?_ ?_ ?_, mem_insert_self _ _⟩
    · refine insert_subset hjV (hB.trans (sdiff_subset.trans (erase_subset _ _)))
    · rw [card_insert_of_notMem hjB, hBc]; omega
    · rw [disjoint_insert_left]
      exact ⟨hK.2, disjoint_of_subset_left hB sdiff_disjoint⟩

/-- The family of Section 6: the `(k+m-1)`-sets that contain a member of `𝒢`. -/
def larger (V : Finset α) (𝒢 : Finset (Finset α)) (k m : ℕ) : Finset (Finset α) :=
  (powersetCard (k + m - 1) V).filter (fun U => ∃ K ∈ 𝒢, K ⊆ U)

/-- Deleting a point of `X` from the complement of a member of the larger layer. -/
lemma sum_sdiff_le (h : Exceptions V A 𝒢 ℋ k m) {X : Finset α} (hX : X ⊆ V) :
    ∑ U ∈ larger V 𝒢 k m, #(X \ U) ≤ ∑ L ∈ ℋ, #(X \ L) := by
  have h2 := h.two_le
  have h3 := h.three_le
  rw [← card_sigma, ← card_sigma]
  refine card_le_card_of_injOn
    (fun p : (Σ _ : Finset α, α) => (⟨(V \ p.1).erase p.2, p.2⟩ : (Σ _ : Finset α, α))) ?_ ?_
  · rintro ⟨U, b⟩ hp
    simp only [mem_coe, mem_sigma, larger, mem_filter, mem_powersetCard, mem_sdiff] at hp ⊢
    obtain ⟨⟨⟨hUV, hUc⟩, K, hK, hKU⟩, hbX, hbU⟩ := hp
    refine ⟨h.excluded K hK _ ?_ ?_ ?_, hbX, notMem_erase _ _⟩
    · exact (erase_subset _ _).trans sdiff_subset
    · rw [card_erase_of_mem (mem_sdiff.2 ⟨hX hbX, hbU⟩), card_sdiff_of_subset hUV, hUc, h.card_V]
      omega
    · exact disjoint_of_subset_left (erase_subset _ _) (disjoint_of_subset_right hKU sdiff_disjoint)
  · rintro ⟨U, b⟩ hp ⟨U', b'⟩ hp' he
    simp only [mem_coe, mem_sigma, larger, mem_filter, mem_powersetCard, mem_sdiff] at hp hp'
    simp only [Sigma.mk.injEq, heq_eq_eq] at he
    obtain ⟨he, rfl⟩ := he
    have e1 : V \ U = V \ U' := by
      rw [← insert_erase (mem_sdiff.2 ⟨hX hp.2.1, hp.2.2⟩), he,
        insert_erase (mem_sdiff.2 ⟨hX hp'.2.1, hp'.2.2⟩)]
    have : U = U' := by
      have := congrArg (V \ ·) e1
      simpa [sdiff_sdiff_right_self, inter_eq_right.2 hp.1.1.1, inter_eq_right.2 hp'.1.1.1]
        using this
    rw [this]

/-- `k |𝒰| ≤ (k+m) |ℋ|`. -/
lemma card_larger (h : Exceptions V A 𝒢 ℋ k m) :
    k * #(larger V 𝒢 k m) ≤ (k + m) * #ℋ := by
  have h2 := h.two_le
  have h3 := h.three_le
  have := h.sum_sdiff_le (X := V) subset_rfl
  rw [sum_congr rfl (g := fun _ => k), sum_congr (s₁ := ℋ) rfl (g := fun _ => k + m)] at this
  · simpa [mul_comm] using this
  · intro L hL
    have := mem_powersetCard.1 (h.sizedH hL)
    rw [card_sdiff_of_subset this.1, this.2, h.card_V]; omega
  · intro U hU
    have := mem_powersetCard.1 (mem_filter.1 hU).1
    rw [card_sdiff_of_subset this.1, this.2, h.card_V]; omega

/-- The upper estimate in display (12). -/
lemma degree_larger_le (h : Exceptions V A 𝒢 ℋ k m) :
    ∑ j ∈ A, degree (larger V 𝒢 k m) j
      ≤ #(larger V 𝒢 k m) + ∑ j ∈ A, degree ℋ j + (m - 1) * #ℋ := by
  have h2 := h.two_le
  have h3 := h.three_le
  have h1 := h.sum_sdiff_le (X := V \ A) sdiff_subset
  have key : ∀ X ⊆ V, #((V \ A) \ X) + #X + (k + 1) = 2 * k + m - 1 + #(A ∩ X) := by
    intro X hX
    have e1 := card_sdiff_add_card_inter (V \ A) X
    have e2 := card_sdiff_add_card_inter X A
    have e3 : (V \ A) ∩ X = X \ A := by
      ext a; simp only [mem_inter, mem_sdiff]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hX h.1, h.2⟩, h.1⟩⟩
    have e4 := card_sdiff_of_subset h.A_sub
    rw [h.card_V, h.card_A] at e4
    rw [e3] at e1
    rw [inter_comm X A] at e2
    omega
  rw [sum_degree, sum_degree]
  have hU : ∑ U ∈ larger V 𝒢 k m, #(A ∩ U)
      = ∑ U ∈ larger V 𝒢 k m, #((V \ A) \ U) + #(larger V 𝒢 k m) := by
    rw [card_eq_sum_ones, ← sum_add_distrib]
    refine sum_congr rfl fun U hU => ?_
    have := mem_powersetCard.1 (mem_filter.1 hU).1
    have := key U this.1
    omega
  have hL : ∑ L ∈ ℋ, #((V \ A) \ L) = ∑ L ∈ ℋ, #(A ∩ L) + (m - 1) * #ℋ := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_congr rfl fun L hL => ?_
    have := mem_powersetCard.1 (h.sizedH hL)
    have := key L this.1
    omega
  omega

/-- The lower estimate for degrees in the larger layer. -/
lemma link_larger (h : Exceptions V A 𝒢 ℋ k m) {j : α} (hj : j ∈ A) {q : ℕ} (hq : q + 1 ≤ k)
    (hg : #𝒢 ≤ (2 * k + m - 2 - q).choose (k + m - 1)) :
    degree 𝒢 j * (2 * k + m - 2 - q).choose k
      ≤ degree (larger V 𝒢 k m) j * (2 * k + m - 2 - q).choose (k + m - 1) := by
  have h2 := h.two_le
  have h3 := h.three_le
  have hjV := h.A_sub hj
  set 𝒜 := (𝒢.filter (fun K => j ∈ K)).image (fun K => V \ K) with h𝒜
  have back : ∀ X ⊆ V, V \ (V \ X) = X := fun X hX => by
    rw [sdiff_sdiff_right_self]; exact inter_eq_right.2 hX
  have hcard : #𝒜 = degree 𝒢 j := by
    rw [h𝒜, card_image_of_injOn, degree]
    intro K hK K' hK' he
    rw [mem_coe, mem_filter] at hK hK'
    rw [← back K (h.mem_prop hK.1).1, ← back K' (h.mem_prop hK'.1).1]
    exact congrArg _ he
  have hVe : #(V.erase j) = 2 * k + m - 2 := by
    rw [card_erase_of_mem hjV, h.card_V]; omega
  have hsub : 𝒜 ⊆ powersetCard (k + m - 1) (V.erase j) := by
    intro X hX
    obtain ⟨K, hK, rfl⟩ := mem_image.1 hX
    rw [mem_filter] at hK
    rw [mem_powersetCard]
    refine ⟨subset_erase.2 ⟨sdiff_subset, fun hh => (mem_sdiff.1 hh).2 hK.2⟩, ?_⟩
    rw [card_sdiff_of_subset (h.mem_prop hK.1).1, h.card_V, (h.mem_prop hK.1).2]
    omega
  have := shadow_ratio (ℬ := ((larger V 𝒢 k m).filter (fun U => j ∈ U)).image (fun U => V \ U))
    (u := k) (x := 2 * k + m - 2 - q) hsub (by rw [hcard]; exact (degree_le_card _ _).trans hg)
    (by omega) (by rw [hVe]; omega) (by omega) ?_
  · rw [hcard] at this
    exact this.trans (Nat.mul_le_mul_right _ card_image_le)
  · intro X hX B hB hBc
    obtain ⟨K, hK, rfl⟩ := mem_image.1 hX
    rw [mem_filter] at hK
    have hBV : B ⊆ V := hB.trans sdiff_subset
    rw [mem_image]
    refine ⟨V \ B, ?_, back B hBV⟩
    rw [mem_filter, larger, mem_filter, mem_powersetCard]
    refine ⟨⟨⟨sdiff_subset, ?_⟩, K, hK.1, ?_⟩, ?_⟩
    · rw [card_sdiff_of_subset hBV, h.card_V, hBc]; omega
    · intro a ha
      exact mem_sdiff.2 ⟨(h.mem_prop hK.1).1 ha, fun hb => (mem_sdiff.1 (hB hb)).2 ha⟩
    · exact mem_sdiff.2 ⟨hjV, fun hb => (mem_sdiff.1 (hB hb)).2 hK.2⟩

end Exceptions

/-- A generating function bound: a family of subsets of `V`, weighted by `y` to the size of the
symmetric difference with a fixed subset `Y` of `V`, has weight at most `(1+y)^|V|`. -/
lemma sum_pow_symmDiff_le {V Y : Finset α} (hY : Y ⊆ V) {𝒮 : Finset (Finset α)}
    (h𝒮 : ∀ S ∈ 𝒮, S ⊆ V) {y : ℝ} (hy : 0 ≤ y) :
    ∑ S ∈ 𝒮, y ^ (#(Y \ S) + #(S \ Y)) ≤ (1 + y) ^ #V := by
  have h1 : (1 + y) ^ #V = ∑ T ∈ V.powerset, y ^ #T := by
    rw [add_comm, ← prod_const, prod_add_one]
    simp
  rw [h1]
  have hc : ∀ S, #(Y \ S) + #(S \ Y) = #(symmDiff Y S) := by
    intro S
    rw [symmDiff_def, sup_eq_union, card_union_of_disjoint]
    exact disjoint_of_subset_right sdiff_subset sdiff_disjoint
  simp_rw [hc]
  rw [← sum_image (f := fun T => y ^ #T) (g := fun S => symmDiff Y S)]
  · refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro T hT
    obtain ⟨S, hS, rfl⟩ := mem_image.1 hT
    rw [mem_powerset, symmDiff_def, sup_eq_union]
    exact union_subset (sdiff_subset.trans hY) (sdiff_subset.trans (h𝒮 S hS))
  · intro S _ S' _ he
    exact symmDiff_right_injective Y he

end IntersectingFamilyDegree

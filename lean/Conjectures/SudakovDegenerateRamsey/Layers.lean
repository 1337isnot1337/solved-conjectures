import Conjectures.SudakovDegenerateRamsey.Defs
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Layers of bounded degree and bounded edge span

The vertices of a `d`-degenerate graph receive ranks such that each vertex has at most `2^(2t)`
neighbours of the same or higher rank, fewer than `4d` of higher rank and none of rank more than
`K` above its own, while the number of vertices of rank at least `j` decreases like `2^(-jt)`.
-/

namespace SudakovDegenerateRamsey

open Finset SimpleGraph
open EvenPathPackings (DegenerateLE)

open scoped Classical

noncomputable section

variable {W : Type*} [Fintype W] {H : SimpleGraph W} {d : ℕ}

/-- The vertices of rank at least `j`. -/
def above (r : W → ℕ) (j : ℕ) : Finset W := {v | j ≤ r v}

@[simp] lemma mem_above {r : W → ℕ} {j : ℕ} {v : W} : v ∈ above r j ↔ j ≤ r v := by simp [above]

/-- The vertices with more than `q` neighbours in `S`. They need not lie in `S`. -/
def busy (H : SimpleGraph W) (q : ℕ) (S : Finset W) : Finset W := {v | q < #(nb H v S)}

lemma card_busy_le (hH : DegenerateLE H d) {q : ℕ} (hq : 4 * d ≤ q) (S : Finset W) :
    q * #(busy H q S) ≤ 4 * d * #S := by
  have h1 : #(busy H q S) * q ≤ degsum H (S ∪ busy H q S) := by
    rw [← smul_eq_mul, ← sum_const]
    calc _ ≤ ∑ v ∈ busy H q S, #(nb H v S) := sum_le_sum fun v hv => by
            simp only [busy, mem_filter] at hv; exact hv.2.le
      _ ≤ ∑ v ∈ busy H q S, #(nb H v (S ∪ busy H q S)) := sum_le_sum fun v _ =>
            card_le_card (nb_mono _ _ subset_union_left)
      _ ≤ _ := sum_le_sum_of_subset subset_union_right
  have h2 := degsum_le hH (S ∪ busy H q S)
  have h3 : 2 * d * #(S ∪ busy H q S) ≤ 2 * d * (#S + #(busy H q S)) :=
    Nat.mul_le_mul_left _ (card_union_le _ _)
  have h4 := Nat.mul_le_mul_right #(busy H q S) hq
  nlinarith

/-- The vertices that are required to have rank at least `j`. -/
def forced (H : SimpleGraph W) (q K : ℕ) (r : W → ℕ) (j : ℕ) : Finset W :=
  {v | q < #(nb H v (above r (j - 1))) ∨ ∃ w ∈ above r (j + K), H.Adj v w}

/-- All but the forced vertices of rank at least `j` were added with at least `4d` neighbours. -/
def Paid (H : SimpleGraph W) (d q K : ℕ) (r : W → ℕ) : Prop :=
  ∀ j, 1 ≤ j → 8 * d * #(above r j \ forced H q K r j) ≤ degsum H (above r j)

lemma above_mono_left {r r' : W → ℕ} (h : ∀ v, r v ≤ r' v) (j : ℕ) : above r j ⊆ above r' j :=
  fun v hv => by rw [mem_above] at hv ⊢; exact hv.trans (h v)

lemma forced_mono {q K : ℕ} {r r' : W → ℕ} (h : ∀ v, r v ≤ r' v) (j : ℕ) :
    forced H q K r j ⊆ forced H q K r' j := by
  intro v hv
  simp only [forced, mem_filter, mem_univ, true_and] at hv ⊢
  rcases hv with hv | ⟨w, hw, hvw⟩
  · exact .inl (hv.trans_le (card_le_card (nb_mono _ _ (above_mono_left h _))))
  · exact .inr ⟨w, above_mono_left h _ hw, hvw⟩

lemma card_above_le (hH : DegenerateLE H d) (hd : 1 ≤ d) {t K Δ : ℕ}
    (hΔ : ∀ v, #(nb H v univ) ≤ Δ) (ht : 32 * d ≤ 2 ^ t) (hK : 8 * Δ ≤ 2 ^ (K * t)) {r : W → ℕ}
    (hr : Paid H d (2 ^ (2 * t)) K r) {j : ℕ} (hj : 1 ≤ j) :
    4 * (2 ^ (j * t) * #(above r j)) ≤
      2 ^ ((j - 1) * t) * #(above r (j - 1)) + 2 ^ ((j + K) * t) * #(above r (j + K)) := by
  set q := 2 ^ (2 * t)
  have hq : q = 2 ^ t * 2 ^ t := by simp only [q]; rw [two_mul, pow_add]
  have h1 : #(above r j) ≤ 2 * #(above r j ∩ forced H q K r j) := by
    refine card_closure_le hH hd ?_
    have := hr j hj
    have h2 := card_sdiff_add_card_inter (above r j) (forced H q K r j)
    rw [← h2, mul_add]; omega
  have h2 : forced H q K r j ⊆ busy H q (above r (j - 1)) ∪
      (above r (j + K)).biUnion fun w => nb H w univ := by
    intro v hv
    simp only [forced, mem_filter, mem_univ, true_and] at hv
    rcases hv with hv | ⟨w, hw, hvw⟩
    · exact mem_union_left _ (by simpa [busy] using hv)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨w, hw, mem_nb.mpr ⟨mem_univ _, hvw.symm⟩⟩)
  have h3 : #(forced H q K r j) ≤ #(busy H q (above r (j - 1))) + #(above r (j + K)) * Δ :=
    (card_le_card h2).trans ((card_union_le _ _).trans (Nat.add_le_add_left
      (card_biUnion_le_card_mul _ _ _ fun w _ => hΔ w) _))
  have hpos : 0 < 2 ^ t := by positivity
  have h4 : 8 * 2 ^ t * #(busy H q (above r (j - 1))) ≤ #(above r (j - 1)) := by
    have h5 := card_busy_le hH (q := q) (by rw [hq]; nlinarith) (above r (j - 1))
    rw [hq] at h5
    have h6 : 2 ^ t * (8 * 2 ^ t * #(busy H q (above r (j - 1)))) ≤
        2 ^ t * #(above r (j - 1)) := by
      have := Nat.mul_le_mul_right #(above r (j - 1)) ht
      calc _ = 8 * (2 ^ t * 2 ^ t * #(busy H q (above r (j - 1)))) := by ring
        _ ≤ 8 * (4 * d * #(above r (j - 1))) := Nat.mul_le_mul_left _ (by rw [← hq] at h5 ⊢; exact h5)
        _ ≤ _ := by nlinarith
    exact Nat.le_of_mul_le_mul_left h6 hpos
  have h7 : 8 * (#(above r (j + K)) * Δ) ≤ 2 ^ (K * t) * #(above r (j + K)) := by
    have := Nat.mul_le_mul_right #(above r (j + K)) hK; nlinarith
  have h8 : #(above r j) ≤ 2 * (#(busy H q (above r (j - 1))) + #(above r (j + K)) * Δ) :=
    h1.trans (Nat.mul_le_mul_left _ ((card_le_card inter_subset_right).trans h3))
  have e1 : 2 ^ (j * t) = 2 ^ ((j - 1) * t) * 2 ^ t := by
    rw [← pow_add]; congr 1
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simp; ring
  have e2 : 2 ^ ((j + K) * t) = 2 ^ (j * t) * 2 ^ (K * t) := by rw [← pow_add]; congr 1; ring
  calc _ ≤ 4 * (2 ^ (j * t) * (2 * (#(busy H q (above r (j - 1))) + #(above r (j + K)) * Δ))) := by
        gcongr
    _ = 2 ^ ((j - 1) * t) * (8 * 2 ^ t * #(busy H q (above r (j - 1)))) +
        2 ^ (j * t) * (8 * (#(above r (j + K)) * Δ)) := by rw [e1]; ring
    _ ≤ 2 ^ ((j - 1) * t) * #(above r (j - 1)) +
        2 ^ (j * t) * (2 ^ (K * t) * #(above r (j + K))) := by gcongr
    _ = _ := by rw [e2]; ring

lemma weighted_above_le (hH : DegenerateLE H d) (hd : 1 ≤ d) {t K Δ : ℕ}
    (hΔ : ∀ v, #(nb H v univ) ≤ Δ) (ht : 32 * d ≤ 2 ^ t) (hK : 8 * Δ ≤ 2 ^ (K * t)) {r : W → ℕ}
    (hr : Paid H d (2 ^ (2 * t)) K r) (j : ℕ) :
    2 ^ (j * t) * #(above r j) ≤ 2 * Fintype.card W := by
  set g : ℕ → ℕ := fun j => 2 ^ (j * t) * #(above r j)
  set R := univ.sup r + j
  have h0 : ∀ i, R < i → g i = 0 := by
    intro i hi
    have : above r i = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro v hv
      rw [mem_above] at hv
      have := le_sup (f := r) (mem_univ v); omega
    simp [g, this]
  set Q := ∑ i ∈ range (R + 1), g i
  have h1 : ∑ i ∈ range R, 4 * g (i + 1) ≤ ∑ i ∈ range R, (g i + g (i + 1 + K)) :=
    sum_le_sum fun i _ => by
      have := card_above_le hH hd hΔ ht hK hr (j := i + 1) (by omega)
      simpa using this
  have h2 : ∑ i ∈ range R, g i ≤ Q := sum_le_sum_of_subset (range_mono (by omega))
  have h3 : ∑ i ∈ range R, g (i + 1 + K) ≤ Q := by
    have h4 : ∑ i ∈ range R, g (i + 1 + K) = ∑ i ∈ (range R).image (fun i => i + 1 + K), g i :=
      (sum_image fun a _ b _ h => by simpa using h).symm
    have h5 : ∑ i ∈ (range R).image (fun i => i + 1 + K) with i < R + 1, g i =
        ∑ i ∈ (range R).image (fun i => i + 1 + K), g i :=
      sum_subset (filter_subset _ _) fun i hi hi' => h0 i (by
        by_contra h; exact hi' (mem_filter.mpr ⟨hi, by omega⟩))
    rw [h4, ← h5]
    exact sum_le_sum_of_subset fun i hi => mem_range.mpr (mem_filter.mp hi).2
  have h4 : Q = ∑ i ∈ range R, g (i + 1) + g 0 := sum_range_succ' _ _
  have h5 : g 0 = Fintype.card W := by
    have : above r 0 = univ := by ext; simp
    simp [g, this, card_univ]
  rw [← mul_sum, sum_add_distrib] at h1
  have h6 : g j ≤ Q := single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  change g j ≤ _
  omega

/-- **Layers with bounded edge span.** -/
theorem exists_layers (hH : DegenerateLE H d) (hd : 1 ≤ d) {t K Δ : ℕ}
    (hΔ : ∀ v, #(nb H v univ) ≤ Δ) (ht : 32 * d ≤ 2 ^ t) (hK : 8 * Δ ≤ 2 ^ (K * t)) :
    ∃ r : W → ℕ, (∀ v, #{w | H.Adj v w ∧ r v ≤ r w} ≤ 2 ^ (2 * t)) ∧
      (∀ v, #{w | H.Adj v w ∧ r v < r w} < 4 * d) ∧
      (∀ v w, H.Adj v w → r w ≤ r v + K) ∧
      ∀ j, 2 ^ (j * t) * #{v | j ≤ r v} ≤ 2 * Fintype.card W := by
  set q := 2 ^ (2 * t)
  set n := Fintype.card W
  have hbound : ∀ r : W → ℕ, Paid H d q K r → ∀ v, r v ≤ 2 * n := by
    intro r hr v
    have h1 := weighted_above_le hH hd hΔ ht hK hr (r v)
    have h2 : 1 ≤ #(above r (r v)) := card_pos.mpr ⟨v, by simp⟩
    have ht1 : 1 ≤ t := by
      by_contra h
      have : t = 0 := by omega
      subst this; simp at ht; omega
    have h3 : r v < 2 ^ (r v) := Nat.lt_two_pow_self
    have h4 : 2 ^ (r v) ≤ 2 ^ (r v * t) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    nlinarith
  have key : ∀ m, ∀ r : W → ℕ, Paid H d q K r → n * (2 * n) - ∑ v, r v = m →
      ∃ r : W → ℕ, Paid H d q K r ∧ ∀ v, v ∉ forced H q K r (r v + 1) ∧
        #(nb H v (above r (r v + 1))) < 4 * d := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro r hr hm
      by_cases hst : ∀ v, v ∉ forced H q K r (r v + 1) ∧ #(nb H v (above r (r v + 1))) < 4 * d
      · exact ⟨r, hr, hst⟩
      push Not at hst
      obtain ⟨v, hv⟩ := hst
      set r' := Function.update r v (r v + 1)
      have hle : ∀ w, r w ≤ r' w := fun w => by
        by_cases hw : w = v
        · subst hw; simp [r']
        · simp [r', hw]
      have habove : ∀ j, j ≠ r v + 1 → above r' j = above r j := by
        intro j hj
        ext w
        by_cases hw : w = v
        · subst hw; simp only [mem_above, r', Function.update_self]; omega
        · simp [r', hw]
      have hins : above r' (r v + 1) = insert v (above r (r v + 1)) := by
        ext w
        by_cases hw : w = v
        · subst hw; simp [r']
        · simp [r', hw]
      have hr' : Paid H d q K r' := by
        intro j hj
        by_cases hjv : j = r v + 1
        · subst hjv
          have h1 := hr (r v + 1) hj
          have hvn : v ∉ above r (r v + 1) := by simp
          by_cases hf : v ∈ forced H q K r (r v + 1)
          · have h2 : above r' (r v + 1) \ forced H q K r' (r v + 1) ⊆
                above r (r v + 1) \ forced H q K r (r v + 1) := by
              intro w hw
              rw [mem_sdiff, hins, mem_insert] at hw
              have hwf : w ∉ forced H q K r (r v + 1) := fun h => hw.2 (forced_mono hle _ h)
              rcases hw.1 with rfl | h
              · exact absurd hf hwf
              · exact mem_sdiff.mpr ⟨h, hwf⟩
            have h3 : degsum H (above r (r v + 1)) ≤ degsum H (above r' (r v + 1)) := by
              rw [hins, degsum_insert H hvn]; omega
            exact (Nat.mul_le_mul_left _ (card_le_card h2)).trans (h1.trans h3)
          · have h4 := hv hf
            have h2 : above r' (r v + 1) \ forced H q K r' (r v + 1) ⊆
                insert v (above r (r v + 1) \ forced H q K r (r v + 1)) := by
              intro w hw
              rw [mem_sdiff, hins, mem_insert] at hw
              have hwf : w ∉ forced H q K r (r v + 1) := fun h => hw.2 (forced_mono hle _ h)
              rcases hw.1 with rfl | h
              · exact mem_insert_self _ _
              · exact mem_insert_of_mem (mem_sdiff.mpr ⟨h, hwf⟩)
            have h3 := (card_le_card h2).trans (card_insert_le _ _)
            have h5 := Nat.mul_le_mul_left (8 * d) h3
            rw [hins, degsum_insert H hvn] at *
            nlinarith
        · rw [habove j hjv]
          exact (Nat.mul_le_mul_left _ (card_le_card (sdiff_subset_sdiff Subset.rfl
            (forced_mono hle j)))).trans (hr j hj)
      have hsum : ∑ w, r' w = ∑ w, r w + 1 := by
        rw [← add_sum_erase _ _ (mem_univ v), ← add_sum_erase _ r (mem_univ v)]
        have : ∑ x ∈ univ.erase v, r' x = ∑ x ∈ univ.erase v, r x :=
          sum_congr rfl fun x hx => by simp [r', (mem_erase.mp hx).1]
        rw [this]; simp [r']; ring
      have hsb : ∑ w, r' w ≤ n * (2 * n) := by
        have := sum_le_card_nsmul univ r' (2 * n) fun w _ => hbound r' hr' w
        simpa [card_univ] using this
      exact ih (n * (2 * n) - ∑ w, r' w) (by omega) r' hr' rfl
  obtain ⟨r, hr, hst⟩ := key _ (fun _ => 0) (fun j hj => by
    have : above (fun _ : W => 0) j = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro v hv; rw [mem_above] at hv; omega
    simp [this]) rfl
  refine ⟨r, fun v => ?_, fun v => ?_, fun v w hvw => ?_, fun j => ?_⟩
  · have h1 := (hst v).1
    simp only [forced, mem_filter, mem_univ, true_and, not_or, not_lt, add_tsub_cancel_right] at h1
    refine le_trans (card_le_card fun w hw => ?_) h1.1
    simpa [and_comm] using hw
  · refine lt_of_le_of_lt (card_le_card fun w hw => ?_) (hst v).2
    simp only [mem_filter, mem_univ, true_and] at hw
    rw [mem_nb, mem_above]; exact ⟨hw.2, hw.1⟩
  · have h1 := (hst v).1
    simp only [forced, mem_filter, mem_univ, true_and, not_or, not_exists, not_and] at h1
    by_contra h
    exact h1.2 w (by rw [mem_above]; omega) hvw
  · exact weighted_above_le hH hd hΔ ht hK hr j

end

end SudakovDegenerateRamsey

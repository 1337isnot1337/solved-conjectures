import Conjectures.HallTenenbaumMinimum.Poisson
import Conjectures.Erdos301Density.Bonferroni

/-!
# Hall–Tenenbaum minimum: summing over local records

A record assigns to each prime of a finite set `Q` one of finitely many local states. Some states
are marked by an index `i`. `exists_records` bounds the weighted number of records in which index
`i` is marked `m i` times by a product times `∏ μ ^ (m i) / (m i)!`, where `μ` is the total
weight of the marked states of one index. This replaces the ordering argument in Section 4 of
`SIEVE.md`.
-/

namespace HallTenenbaumMinimum

open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

/-- `∏ μ ^ (m i) / (m i)!`. -/
noncomputable def ew (μ : ℝ) (m : ι → ℕ) : ℝ := ∏ i, μ ^ m i / (m i).factorial

/-- The same product after one mark of the index `i` is removed, or zero. -/
noncomputable def ewDrop (μ : ℝ) (m : ι → ℕ) (i : ι) : ℝ :=
  if m i = 0 then 0 else ew μ (Function.update m i (m i - 1))

theorem ew_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (m : ι → ℕ) : 0 ≤ ew μ m :=
  prod_nonneg fun i _ => by positivity

theorem prod_add_sum_le {α : Type*} (s : Finset α) (t d : α → ℝ) (ht : ∀ i ∈ s, 0 ≤ t i)
    (hd : ∀ i ∈ s, 0 ≤ d i) :
    ∏ i ∈ s, t i + ∑ i ∈ s, d i * ∏ j ∈ s.erase i, t j ≤ ∏ i ∈ s, (t i + d i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ht' : ∀ i ∈ s, 0 ≤ t i := fun i hi => ht i (mem_insert_of_mem hi)
    have hd' : ∀ i ∈ s, 0 ≤ d i := fun i hi => hd i (mem_insert_of_mem hi)
    have ih' := ih ht' hd'
    have hta := ht a (mem_insert_self _ _)
    have hda := hd a (mem_insert_self _ _)
    rw [prod_insert ha, prod_insert ha, sum_insert ha, erase_insert ha]
    have e : ∑ i ∈ s, d i * ∏ j ∈ (insert a s).erase i, t j =
        t a * ∑ i ∈ s, d i * ∏ j ∈ s.erase i, t j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      have hja : a ≠ j := fun h => ha (h ▸ hj)
      rw [erase_insert_of_ne hja, prod_insert (fun h => ha (mem_of_mem_erase h))]
      ring
    rw [e]
    have hS : 0 ≤ ∑ i ∈ s, d i * ∏ j ∈ s.erase i, t j := sum_nonneg fun i hi =>
      mul_nonneg (hd' i hi) (prod_nonneg fun j hj => ht' j (mem_of_mem_erase hj))
    nlinarith [mul_le_mul_of_nonneg_left ih' hta, mul_le_mul_of_nonneg_left ih' hda,
      mul_nonneg hda hS]

/-- The first-order Taylor bound for `ew`. -/
theorem ew_add_ge {μ α : ℝ} (hμ : 0 ≤ μ) (hα : 0 ≤ α) (m : ι → ℕ) :
    ew μ m + α * ∑ i, ewDrop μ m i ≤ ew (μ + α) m := by
  set d : ι → ℝ := fun i => if m i = 0 then 0 else α * (μ ^ (m i - 1) / (m i - 1).factorial)
  have hd : ∀ i, 0 ≤ d i := fun i => by simp only [d]; split_ifs <;> positivity
  have h1 := prod_add_sum_le univ (fun i => μ ^ m i / (m i).factorial) d
    (fun i _ => by positivity) (fun i _ => hd i)
  have h2 : α * ∑ i, ewDrop μ m i =
      ∑ i, d i * ∏ j ∈ univ.erase i, μ ^ m j / (m j).factorial := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [ewDrop, d]
    split_ifs with h0
    · simp
    · unfold ew
      rw [← mul_prod_erase univ _ (mem_univ i), Function.update_self, mul_assoc]
      congr 2
      apply prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [h2]
  refine h1.trans ?_
  apply prod_le_prod₀ (fun i _ => add_nonneg (by positivity) (hd i))
  intro i _
  simp only [d]
  split_ifs with h0
  · simp [h0]
  · obtain ⟨n, hn⟩ : ∃ n, m i = n + 1 := ⟨m i - 1, by omega⟩
    rw [hn, Nat.add_sub_cancel, Nat.factorial_succ]
    have h3 := Erdos301Density.pow_add_ge hμ hα n
    push_cast
    have e : μ ^ (n + 1) / (((n : ℝ) + 1) * n.factorial) + α * (μ ^ n / n.factorial) =
        (μ ^ (n + 1) + (n + 1) * α * μ ^ n) / (((n : ℝ) + 1) * n.factorial) := by
      field_simp
    rw [e]
    gcongr

theorem sum_image_le_sum {α β : Type*} (A : Finset α) (φ : α → β) {w : β → ℝ}
    (hw : ∀ g, 0 ≤ w g) : ∑ g ∈ A.image φ, w g ≤ ∑ a ∈ A, w (φ a) := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [image_insert, sum_insert ha]
    by_cases h : φ a ∈ s.image φ
    · rw [insert_eq_of_mem h]; linarith [hw (φ a)]
    · rw [sum_insert h]; linarith

variable {τ : Type*}

/-- How often the index `i` is marked by the record `r` on `Q`. -/
noncomputable def marks (mark : ℕ → τ → Option ι) (Q : Finset ℕ) (r : ℕ → τ) (i : ι) : ℕ :=
  (Q.filter (fun p => mark p (r p) = some i)).card

omit [Fintype ι] in
theorem marks_insert (mark : ℕ → τ → Option ι) {Q : Finset ℕ} {a : ℕ} (ha : a ∉ Q) (r : ℕ → τ)
    (t : τ) (i : ι) : marks mark (insert a Q) (Function.update r a t) i =
      marks mark Q r i + if mark a t = some i then 1 else 0 := by
  unfold marks
  have e : Q.filter (fun p => mark p (Function.update r a t p) = some i) =
      Q.filter (fun p => mark p (r p) = some i) := by
    apply filter_congr
    intro p hp
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hp ha)]
  rw [filter_insert, Function.update_self, e]
  split_ifs
  · rw [card_insert_of_notMem (fun h => ha (mem_filter.1 h).1)]
  · rfl

/-- **Summation over records.** `o` is the default state outside `Q`, `T` the finite set of
allowed states, `c p` the weight of the unmarked states beyond one, and `α p` the weight of the
states marked by one index. -/
theorem exists_records (o : τ) (T : Finset τ) (mark : ℕ → τ → Option ι) (g : ℕ → τ → ℝ)
    (hg : ∀ p t, 0 ≤ g p t) (c α : ℕ → ℝ) (hα : ∀ p, 0 ≤ α p) (Q : Finset ℕ)
    (hc : ∀ p ∈ Q, ∑ t ∈ T.filter (fun t => mark p t = none), g p t ≤ 1 + c p)
    (hc0 : ∀ p, 0 ≤ c p)
    (hm : ∀ p ∈ Q, ∀ i, ∑ t ∈ T.filter (fun t => mark p t = some i), g p t ≤ α p) :
    ∃ R : Finset (ℕ → τ), (∀ r : ℕ → τ, (∀ p ∈ Q, r p ∈ T) → (∀ p ∉ Q, r p = o) → r ∈ R) ∧
      ∀ m : ι → ℕ, ∑ r ∈ R.filter (fun r => marks mark Q r = m), ∏ p ∈ Q, g p (r p) ≤
        (∏ p ∈ Q, (1 + c p)) * ew (∑ p ∈ Q, α p) m := by
  induction Q using Finset.induction_on with
  | empty =>
    refine ⟨{fun _ => o}, fun r _ h => ?_, fun m => ?_⟩
    · rw [mem_singleton]; funext p; exact h p (by simp)
    · simp only [prod_empty, sum_empty, one_mul]
      by_cases h0 : m = 0
      · subst h0
        calc _ ≤ ∑ r ∈ ({fun _ => o} : Finset (ℕ → τ)), (1 : ℝ) :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => zero_le_one)
          _ = _ := by simp [ew]
      · rw [filter_eq_empty_iff.2]
        · simpa using ew_nonneg le_rfl m
        · intro r _ h; apply h0; rw [← h]; funext i; simp [marks]
  | insert a Q ha ih =>
    obtain ⟨R, hR1, hR2⟩ := ih (fun p hp => hc p (mem_insert_of_mem hp))
      (fun p hp => hm p (mem_insert_of_mem hp))
    set φ : (ℕ → τ) × τ → (ℕ → τ) := fun q => Function.update q.1 a q.2 with hφ
    refine ⟨(R ×ˢ T).image φ, fun r h1 h2 => ?_, fun m => ?_⟩
    · refine mem_image.2 ⟨(Function.update r a o, r a), mem_product.2 ⟨?_, h1 a (mem_insert_self _ _)⟩, ?_⟩
      · apply hR1
        · intro p hp
          dsimp only
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hp ha)]
          exact h1 p (mem_insert_of_mem hp)
        · intro p hp
          dsimp only
          by_cases hpa : p = a
          · rw [hpa, Function.update_self]
          · rw [Function.update_of_ne hpa]
            exact h2 p (fun h => (mem_insert.1 h).elim hpa hp)
      · simp [hφ]
    · set μ := ∑ p ∈ Q, α p
      have hμ : 0 ≤ μ := sum_nonneg fun p _ => hα p
      set Kp := ∏ p ∈ Q, (1 + c p)
      have hKp : 0 ≤ Kp := prod_nonneg fun p _ => by linarith [hc0 p]
      have hw : ∀ r : ℕ → τ, 0 ≤ ∏ p ∈ insert a Q, g p (r p) := fun r =>
        prod_nonneg fun p _ => hg p _
      have hwφ : ∀ q : (ℕ → τ) × τ, ∏ p ∈ insert a Q, g p (φ q p) =
          g a q.2 * ∏ p ∈ Q, g p (q.1 p) := by
        intro q
        rw [prod_insert ha]
        simp only [hφ, Function.update_self]
        congr 1
        apply prod_congr rfl
        intro p hp
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hp ha)]
      -- the inner sum depends on the mark of the new state only
      set V : Option ι → ℝ := fun z => match z with
        | none => ew μ m
        | some i => ewDrop μ m i
      have hinner : ∀ t : τ, ∑ r ∈ R.filter (fun r => marks mark (insert a Q) (φ (r, t)) = m),
          ∏ p ∈ Q, g p (r p) ≤ Kp * V (mark a t) := by
        intro t
        rcases hz : mark a t with _ | i
        · have e : R.filter (fun r => marks mark (insert a Q) (φ (r, t)) = m) =
              R.filter (fun r => marks mark Q r = m) := by
            apply filter_congr
            intro r _
            have : marks mark (insert a Q) (φ (r, t)) = marks mark Q r := by
              funext j
              simp only [hφ]
              rw [marks_insert mark ha, hz]; simp
            rw [this]
          rw [e]; exact hR2 m
        · by_cases h0 : m i = 0
          · rw [filter_eq_empty_iff.2]
            · simp [V, ewDrop, h0]
            · intro r _ h
              have h1 := congrFun h i
              simp only [hφ] at h1
              rw [marks_insert mark ha, hz] at h1
              simp at h1; omega
          · have e : R.filter (fun r => marks mark (insert a Q) (φ (r, t)) = m) =
                R.filter (fun r => marks mark Q r = Function.update m i (m i - 1)) := by
              apply filter_congr
              intro r _
              have h1 : ∀ j, marks mark (insert a Q) (φ (r, t)) j =
                  marks mark Q r j + if i = j then 1 else 0 := by
                intro j
                simp only [hφ]
                rw [marks_insert mark ha, hz]
                simp
              constructor
              · intro h
                funext j
                have h2 := congrFun h j
                rw [h1] at h2
                by_cases hj : i = j
                · subst hj; rw [Function.update_self]; simp at h2; omega
                · rw [Function.update_of_ne (Ne.symm hj)]; simpa [hj] using h2
              · intro h
                funext j
                rw [h1, h]
                by_cases hj : i = j
                · subst hj; rw [Function.update_self]; simp; omega
                · rw [Function.update_of_ne (Ne.symm hj)]; simp [hj]
            rw [e]
            simp only [V, ewDrop, h0, ite_false]
            exact hR2 _
      have hV0 : ∀ z, 0 ≤ V z := by
        intro z
        rcases z with _ | i
        · exact ew_nonneg hμ m
        · simp only [V, ewDrop]; split_ifs
          · exact le_rfl
          · exact ew_nonneg hμ _
      calc _ = ∑ r ∈ ((R ×ˢ T).filter (fun q => marks mark (insert a Q) (φ q) = m)).image φ,
              ∏ p ∈ insert a Q, g p (r p) := by rw [filter_image]
        _ ≤ ∑ q ∈ (R ×ˢ T).filter (fun q => marks mark (insert a Q) (φ q) = m),
              ∏ p ∈ insert a Q, g p (φ q p) := sum_image_le_sum _ _ hw
        _ = ∑ t ∈ T, g a t * ∑ r ∈ R.filter (fun r => marks mark (insert a Q) (φ (r, t)) = m),
              ∏ p ∈ Q, g p (r p) := by
            rw [sum_filter, sum_product_right]
            apply sum_congr rfl
            intro t _
            rw [sum_filter, mul_sum]
            apply sum_congr rfl
            intro r _
            rw [hwφ]
            split_ifs <;> simp
        _ ≤ ∑ t ∈ T, g a t * (Kp * V (mark a t)) :=
            sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hinner t) (hg a t)
        _ = Kp * ∑ z : Option ι, (∑ t ∈ T.filter (fun t => mark a t = z), g a t) * V z := by
            rw [← sum_fiberwise T (fun t => mark a t) (fun t => g a t * (Kp * V (mark a t))),
              mul_sum]
            apply sum_congr rfl
            intro z _
            rw [sum_mul, mul_sum]
            apply sum_congr rfl
            intro t ht
            rw [(mem_filter.1 ht).2]; ring
        _ ≤ Kp * ((1 + c a) * ew μ m + ∑ i, α a * ewDrop μ m i) := by
            rw [Fintype.sum_option]
            apply mul_le_mul_of_nonneg_left _ hKp
            apply add_le_add
            · exact mul_le_mul_of_nonneg_right (hc a (mem_insert_self _ _)) (hV0 none)
            · exact sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_right (hm a (mem_insert_self _ _) i) (hV0 (some i))
        _ ≤ Kp * ((1 + c a) * (ew μ m + α a * ∑ i, ewDrop μ m i)) := by
            apply mul_le_mul_of_nonneg_left _ hKp
            rw [← mul_sum, mul_add]
            have h1 : 0 ≤ α a * ∑ i, ewDrop μ m i :=
              mul_nonneg (hα a) (sum_nonneg fun i _ => hV0 (some i))
            nlinarith [mul_nonneg (hc0 a) h1]
        _ ≤ Kp * ((1 + c a) * ew (μ + α a) m) := by
            have h1 := ew_add_ge hμ (hα a) m
            have h2 := hc0 a
            gcongr
        _ = _ := by
            rw [prod_insert ha, sum_insert ha, add_comm (α a)]; ring

/-- Summing a nonnegative function of the marks over all records. -/
theorem sum_records_le {mark : ℕ → τ → Option ι} {g : ℕ → τ → ℝ} {Q : Finset ℕ}
    {R : Finset (ℕ → τ)} {K μ : ℝ} (hK : 0 ≤ K) (hμ : 0 ≤ μ)
    (hR : ∀ m : ι → ℕ, ∑ r ∈ R.filter (fun r => marks mark Q r = m), ∏ p ∈ Q, g p (r p) ≤
      K * ew μ m) {G : (ι → ℕ) → ℝ} {A C : ℝ} (hG : Growth G A C) :
    ∑ r ∈ R, G (marks mark Q r) * ∏ p ∈ Q, g p (r p) ≤
      K * ∑' m : ι → ℕ, (∏ i, μ ^ m i / (m i).factorial) * G m := by
  have hs := hG.summable hμ
  calc _ = ∑ m ∈ R.image (marks mark Q), ∑ r ∈ R.filter (fun r => marks mark Q r = m),
        G (marks mark Q r) * ∏ p ∈ Q, g p (r p) :=
        (sum_fiberwise_of_maps_to (fun r hr => mem_image_of_mem _ hr) _).symm
    _ = ∑ m ∈ R.image (marks mark Q), G m * ∑ r ∈ R.filter (fun r => marks mark Q r = m),
        ∏ p ∈ Q, g p (r p) := by
        apply sum_congr rfl
        intro m _
        rw [mul_sum]
        exact sum_congr rfl fun r hr => by rw [(mem_filter.1 hr).2]
    _ ≤ ∑ m ∈ R.image (marks mark Q), G m * (K * ew μ m) :=
        sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hR m) (hG.nonneg m)
    _ = K * ∑ m ∈ R.image (marks mark Q), (∏ i, μ ^ m i / (m i).factorial) * G m := by
        rw [mul_sum]; exact sum_congr rfl fun m _ => by unfold ew; ring
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hK
        exact hs.sum_le_tsum _ (fun m _ => mul_nonneg (by positivity) (hG.nonneg m))

end HallTenenbaumMinimum

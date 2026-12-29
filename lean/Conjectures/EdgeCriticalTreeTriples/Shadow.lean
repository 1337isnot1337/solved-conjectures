import Conjectures.EdgeCriticalTreeTriples.Allowance

/-!
# The shadow bound and its near equality
-/

namespace EdgeCriticalTreeTriples

open Finset

universe u

variable {α : Type*} [Fintype α] [DecidableEq α] {T : SimpleGraph α} [DecidableRel T.Adj] {t : ℕ}

section exceptional
variable {V : Type*} [Fintype V] [DecidableEq V] (H : Finset (Finset V)) (M : ℕ) (U X : Finset V)
  (r t : ℕ)

/-- The list at `(x, y)` is longer than the allowance left by its labels. -/
def TooLong (q : V × V) : Prop :=
  r ≤ #(twoHv H M X q.1 q.2) ∧ #(twoHv H M X q.1 q.2) ≤ t ∧
    t + 1 - #(twoHv H M X q.1 q.2) ≤ #(oneHv H M U q.1 q.2)

instance : DecidablePred (TooLong H M U X r t) := fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The exceptional light pairs. -/
def exceptional : Finset (V × V) :=
  {q ∈ lightPairs H M U | t < #(twoHv H M X q.1 q.2) ∨
    ((oneHv H M U q.1 q.2).Nonempty ∧ (oneHv H M U q.2 q.1).Nonempty) ∨
    TooLong H M U X r t q ∨ TooLong H M U X r t q.swap}

/-- The pairs that remain. -/
def retained : Finset (V × V) := lightPairs H M U \ exceptional H M U X r t

variable {H M U X r t}

lemma exceptional_symm {x y : V} (h : (x, y) ∈ exceptional H M U X r t) :
    (y, x) ∈ exceptional H M U X r t := by
  rw [exceptional, mem_filter] at h ⊢
  refine ⟨lightPairs_symm h.1, ?_⟩
  simp only [Prod.swap_prod_mk] at h ⊢
  rw [twoHv_comm y x]; tauto

lemma retained_symm {x y : V} (h : (x, y) ∈ retained H M U X r t) :
    (y, x) ∈ retained H M U X r t := by
  rw [retained, mem_sdiff] at h ⊢
  exact ⟨lightPairs_symm h.1, fun h' => h.2 (exceptional_symm h')⟩

lemma card_oneHv_le (x y : V) : #(oneHv H M U x y) ≤ M := by
  rcases (oneHv H M U x y).eq_empty_or_nonempty with h | h
  · simp [h]
  · exact (card_oneHv_lt h).le

/-- Erasing the exceptional pairs costs a bounded number of triples for each of them. -/
lemma sum_light_le :
    ∑ p ∈ lightPairs H M U, (#(twoHv H M X p.1 p.2) + #(oneHv H M U p.1 p.2)) ≤
      ∑ q ∈ retained H M U X r t,
        (#(twoHv H M X q.1 q.2) + #(lst H M U (retained H M U X r t) q.1 q.2)) +
      (#X + 2 * M) * #(exceptional H M U X r t) := by
  set E := exceptional H M U X r t
  set R := retained H M U X r t
  have hE : E ⊆ lightPairs H M U := filter_subset _ _
  have e1 : ∑ p ∈ E, (#(twoHv H M X p.1 p.2) + #(oneHv H M U p.1 p.2)) ≤ (#X + M) * #E := by
    rw [mul_comm, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun q _ =>
      Nat.add_le_add (card_le_card (filter_subset _ _)) (card_oneHv_le _ _)
  have e2 : ∑ q ∈ R, #(oneHv H M U q.1 q.2 \ ret R q.2) ≤ M * #E := by
    calc ∑ q ∈ R, #(oneHv H M U q.1 q.2 \ ret R q.2)
        ≤ ∑ q ∈ E, #(oneHv H M U q.1 q.2) := by
          rw [← card_sigma, ← card_sigma]
          refine card_le_card_of_injOn (fun p => ⟨(p.2, p.1.2), p.1.1⟩) ?_ ?_
          · rintro ⟨⟨x, y⟩, z⟩ h
            simp only [mem_coe, mem_sigma, mem_sdiff] at h ⊢
            obtain ⟨hR, hz, hzr⟩ := h
            have hl := (mem_sdiff.1 hR).1
            have hz' := mem_oneHv.1 hz
            refine ⟨by_contra fun hzE => hzr ?_, oneHv_symm hz⟩
            simp only [ret, mem_filter, mem_univ, true_and]
            refine mem_sdiff.2 ⟨mem_lightPairs.2 ⟨(mem_hnbr.1 hz'.1).2.1,
              (mem_lightPairs.1 hl).2.1, mem_oShadow.2 ⟨x, ?_⟩, hz'.2.2.2⟩, hzE⟩
            have := hz'.2.1
            rwa [Finset.insert_comm, Finset.pair_comm] at this
          · rintro ⟨⟨x, y⟩, z⟩ _ ⟨⟨x', y'⟩, z'⟩ _ h
            simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at h ⊢; tauto
      _ ≤ M * #E := by
          rw [mul_comm, ← smul_eq_mul]
          exact sum_le_card_nsmul _ _ _ fun q _ => card_oneHv_le _ _
  have e3 : ∑ q ∈ R, #(oneHv H M U q.1 q.2) =
      ∑ q ∈ R, #(lst H M U R q.1 q.2) + ∑ q ∈ R, #(oneHv H M U q.1 q.2 \ ret R q.2) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun q _ => (card_inter_add_card_sdiff _ _).symm
  rw [← sum_sdiff hE, sum_add_distrib (s := R)]
  change ∑ q ∈ R, _ + _ ≤ _
  rw [sum_add_distrib (s := R), e3]
  have : (#X + 2 * M) * #E = (#X + M) * #E + M * #E := by ring
  omega

end exceptional

set_option maxHeartbeats 1000000 in
/-- The structure of the count: after erasing `o(n²)` pairs of the shadow, twice the number of
triples is at most `t` per ordered pair, with a fixed proportion saved at every pair that does not
have `t` labels. -/
theorem TreeData.main_count (D : TreeData T t) (hT : T.IsTree) {M : ℕ} (hM : Big α M)
    (θ : ℝ) (hθ : 0 < θ) :
    ∃ X₀ n₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
      ∀ H : Finset (Finset V), ExpansionFree T H →
      ∃ (U X : Finset V) (R : Finset (V × V)), Disjoint U X ∧ #X ≤ X₀ ∧
        R ⊆ lightPairs H M U ∧ (∀ x y, (x, y) ∈ R → (y, x) ∈ R) ∧
        (#(oShadow H \ R) : ℝ) ≤ θ * (Fintype.card V : ℝ) ^ 2 ∧
        (2 * #H : ℝ) + #{q ∈ R | #(twoHv H M X q.1 q.2) ≠ t} / (2 * (M + 1)) ≤
          t * #R + θ * (Fintype.card V : ℝ) ^ 2 := by
  classical
  set k := Fintype.card α
  -- constants
  let c₁ : ℕ := 2 * (k + 1)
  have hc₁ : (0 : ℝ) < c₁ := by simp only [c₁]; positivity
  let ε : ℝ := θ / (16 * c₁)
  have hε : 0 < ε := by positivity
  obtain ⟨K, hK⟩ := exists_nat_ge (32 * (M + 1) * c₁ / θ)
  let X₀ : ℕ := ⌈c₁ / ε⌉₊
  let B : ℕ := 2 * M + X₀ + 1
  have hB : (0 : ℝ) < B := by simp only [B]; positivity
  let δ₃ : ℝ := θ / (32 * 2 ^ X₀ * B)
  have hδ₃ : 0 < δ₃ := by positivity
  obtain ⟨n₁, hn₁⟩ := card_longLists_le.{u} D hM K δ₃ hδ₃
  obtain ⟨n₂, hn₂⟩ := D.sum_excess_small.{u} hM K (θ / 16) (by positivity)
  let Lc : ℕ := 6 * (k * k) + 6 * (2 * k * M) + c₁ +
    B * (2 ^ X₀ * (2 * (4 * k + 1)) + 2 * (k * farBound K + 1))
  obtain ⟨n₃, hn₃⟩ := exists_nat_ge (16 * Lc / θ)
  obtain ⟨n₄, hn₄⟩ := exists_nat_ge ((K + 1) / ε)
  refine ⟨X₀, n₁ + n₂ + n₃ + n₄ + 1, fun V _ _ hn H hfree => ?_⟩
  set n := Fintype.card V
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlin : (Lc : ℝ) * n ≤ θ / 16 * (n : ℝ) ^ 2 := by
    have h1 : (n₃ : ℝ) ≤ n := by exact_mod_cast (by omega : n₃ ≤ n)
    have h2 := (div_le_iff₀ hθ).1 (hn₃.trans h1)
    nlinarith
  have hKn : (K : ℝ) < ε * n := by
    have h1 : (n₄ : ℝ) ≤ n := by exact_mod_cast (by omega : n₄ ≤ n)
    have h2 := (div_le_iff₀ hε).1 (hn₄.trans h1)
    linarith
  have : Nonempty α := hT.connected.nonempty
  let U : Finset V := {x | hdeg H M x ≤ K}
  let X : Finset V := {x | ε * n ≤ (hdeg H M x : ℝ)}
  have hU : BddHv H M K U := fun x hx => (mem_filter.1 hx).2
  have hUX : Disjoint U X := by
    rw [disjoint_left]
    intro x hx hx'
    have h1 := (mem_filter.1 hx).2
    have h2 := (mem_filter.1 hx').2
    have : (hdeg H M x : ℝ) ≤ K := by exact_mod_cast h1
    linarith
  -- degrees of heavy pairs
  have hdegsum : ∑ x, hdeg H M x ≤ c₁ * n := by
    have := card_heavy_le hT hfree hM
    rwa [card_filter_prod fun x y => Hv H M x y] at this
  have hdegsum' : (∑ x, (hdeg H M x : ℝ)) ≤ c₁ * n := by exact_mod_cast hdegsum
  have hUc : (K + 1 : ℝ) * #Uᶜ ≤ c₁ * n := by
    have h1 : #Uᶜ * (K + 1) ≤ ∑ x ∈ Uᶜ, hdeg H M x := by
      rw [← smul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun x hx => ?_
      simp only [U, mem_compl, mem_filter, mem_univ, true_and] at hx; omega
    have h2 := h1.trans ((sum_le_sum_of_subset (subset_univ _)).trans hdegsum)
    have : (#Uᶜ : ℝ) * (K + 1) ≤ c₁ * n := by exact_mod_cast h2
    linarith
  have hXc : #X ≤ X₀ := by
    have h1 : (#X : ℝ) * (ε * n) ≤ ∑ x ∈ X, (hdeg H M x : ℝ) := by
      rw [← nsmul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun x hx => (mem_filter.1 hx).2
    have h2 := h1.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun _ _ _ => by positivity).trans hdegsum')
    have h3 : (#X : ℝ) * ε ≤ c₁ := by
      refine le_of_mul_le_mul_right ?_ hnpos
      linarith
    have h4 : (#X : ℝ) ≤ c₁ / ε := (le_div_iff₀ hε).2 h3
    exact_mod_cast h4.trans (Nat.le_ceil _)
  -- the exceptional pairs
  let E := exceptional H M U X D.r t
  let R := retained H M U X D.r t
  have hE : (#E : ℝ) ≤ (2 ^ X₀ * (2 * (4 * k + 1)) + 2 * (k * farBound K + 1) : ℕ) * n +
      2 * (2 ^ X₀ * (δ₃ * (n : ℝ) ^ 2)) := by
    let E₁ := X.powerset.biUnion fun A => if t + 1 ≤ #A then
      ({p : V × V | p.1 ∈ U ∧ p.2 ∈ U ∧ A ⊆ twoHv H M X p.1 p.2} : Finset _) else ∅
    let E₂ : Finset (V × V) :=
      {p | (oneHv H M U p.1 p.2).Nonempty ∧ (oneHv H M U p.2 p.1).Nonempty}
    let E₃ := X.powerset.biUnion fun A => if D.r ≤ #A ∧ #A ≤ t then
      ({q : V × V | q.1 ∈ U ∧ q.2 ∈ U ∧ A ⊆ twoHv H M X q.1 q.2 ∧
        t + 1 - #A ≤ #(oneHv H M U q.1 q.2)} : Finset _) else ∅
    have hsub : E ⊆ (E₁ ∪ E₂) ∪ (E₃ ∪ E₃.image Prod.swap) := by
      rintro ⟨x, y⟩ hq
      obtain ⟨hl, hq⟩ := mem_filter.1 hq
      have hl' := mem_lightPairs.1 hl
      have long : ∀ a b, a ∈ U → b ∈ U → TooLong H M U X D.r t (a, b) → (a, b) ∈ E₃ := by
        intro a b ha hb h
        refine mem_biUnion.2 ⟨twoHv H M X a b, mem_powerset.2 (filter_subset _ _), ?_⟩
        rw [ite_eq_left ⟨h.1, h.2.1⟩]
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨ha, hb, subset_rfl, h.2.2⟩
      simp only [mem_union]
      rcases hq with h | h | h | h
      · refine .inl (.inl (mem_biUnion.2 ⟨twoHv H M X x y,
          mem_powerset.2 (filter_subset _ _), ?_⟩))
        rw [ite_eq_left (Nat.succ_le_of_lt h)]
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨hl'.1, hl'.2.1, subset_rfl⟩
      · refine .inl (.inr ?_); simpa [E₂] using h
      · exact .inr (.inl (long x y hl'.1 hl'.2.1 h))
      · exact .inr (.inr (mem_image.2 ⟨(y, x), long y x hl'.2.1 hl'.1 h, rfl⟩))
    have hpow : #X.powerset ≤ 2 ^ X₀ := by
      rw [card_powerset]; exact Nat.pow_le_pow_right (by norm_num) hXc
    have b1 : #E₁ ≤ 2 ^ X₀ * (2 * (4 * k + 1) * n) := by
      refine (card_biUnion_le_card_mul _ _ (2 * (4 * k + 1) * n) fun A hA => ?_).trans
        (Nat.mul_le_mul_right _ hpow)
      split_ifs with h
      · exact card_label_le D hfree hM hUX h (mem_powerset.1 hA)
      · simp
    have b2 : #E₂ ≤ 2 * (k * farBound K + 1) * n := card_bothDirections_le hT hfree hM.pos hU
    have b3 : (#E₃ : ℝ) ≤ 2 ^ X₀ * (δ₃ * (n : ℝ) ^ 2) := by
      have h1 : (#E₃ : ℝ) ≤ ∑ A ∈ X.powerset, δ₃ * (n : ℝ) ^ 2 := by
        refine (Nat.cast_le.2 card_biUnion_le).trans ?_
        rw [Nat.cast_sum]
        refine sum_le_sum fun A hA => ?_
        split_ifs with h
        · exact hn₁ V (by omega) H U X A (t + 1 - #A) hfree hU hUX (mem_powerset.1 hA)
            (by omega) (by omega) h.1
        · simp only [card_empty, Nat.cast_zero]; positivity
      rw [sum_const, nsmul_eq_mul] at h1
      refine h1.trans ?_
      gcongr
      exact_mod_cast hpow
    have b4 : #(E₃.image Prod.swap) ≤ #E₃ := card_image_le
    have b5 := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le E₁ E₂) (card_union_le E₃ (E₃.image Prod.swap))))
    have b6 : (#E : ℝ) ≤ #E₁ + #E₂ + (#E₃ + #E₃) := by exact_mod_cast b5.trans (by omega)
    have b1' : (#E₁ : ℝ) ≤ 2 ^ X₀ * (2 * (4 * k + 1) * n) := by exact_mod_cast b1
    have b2' : (#E₂ : ℝ) ≤ 2 * (k * farBound K + 1) * n := by exact_mod_cast b2
    push_cast
    linarith
  have hE' : (B : ℝ) * #E ≤
      ((B * (2 ^ X₀ * (2 * (4 * k + 1)) + 2 * (k * farBound K + 1)) : ℕ) : ℝ) * n +
        θ / 16 * (n : ℝ) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left hE hB.le).trans (le_of_eq ?_)
    rw [Nat.cast_mul]
    simp only [δ₃]
    field_simp
    ring
  -- vertices of large heavy degree
  have hUc2 : (2 * (M + 1) : ℝ) * (#Uᶜ * n) ≤ θ / 16 * (n : ℝ) ^ 2 := by
    have h1 := (div_le_iff₀ hθ).1 hK
    have h2 : (2 * (M + 1) : ℝ) * #Uᶜ ≤ θ / 16 * n := by
      have hK1 : (0 : ℝ) < K + 1 := by positivity
      refine le_of_mul_le_mul_left ?_ hK1
      calc (K + 1 : ℝ) * (2 * (M + 1) * #Uᶜ) = 2 * (M + 1) * ((K + 1) * #Uᶜ) := by ring
        _ ≤ 2 * (M + 1) * (c₁ * n) := by gcongr
        _ = (32 * (M + 1) * c₁) * (n / 16) := by ring
        _ ≤ (K * θ) * (n / 16) := by gcongr
        _ ≤ (K + 1) * (θ / 16 * n) := by nlinarith [mul_pos hθ hnpos]
    nlinarith
  have hsq : (∑ w ∈ Xᶜ, hdeg H M w * hdeg H M w : ℕ) ≤ θ / 16 * (n : ℝ) ^ 2 := by
    have h1 : ((∑ w ∈ Xᶜ, hdeg H M w * hdeg H M w : ℕ) : ℝ) ≤
        ∑ w ∈ Xᶜ, (ε * n) * (hdeg H M w : ℝ) := by
      push_cast
      refine sum_le_sum fun w hw => ?_
      simp only [X, mem_compl, mem_filter, mem_univ, true_and, not_le] at hw
      gcongr
    rw [← mul_sum] at h1
    refine h1.trans ?_
    calc ε * n * ∑ w ∈ Xᶜ, (hdeg H M w : ℝ) ≤ ε * n * (c₁ * n) := by
          gcongr
          exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity).trans
            hdegsum'
      _ = θ / 16 * (n : ℝ) ^ 2 := by simp only [ε]; field_simp
  -- the linear terms
  have hLc : (Lc : ℝ) * n = 6 * (k * k * n) + 6 * (2 * k * M * n) + c₁ * n +
      ((B * (2 ^ X₀ * (2 * (4 * k + 1)) + 2 * (k * farBound K + 1)) : ℕ) : ℝ) * n := by
    simp only [Lc, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hE0 : (#E : ℝ) ≤ B * #E := by
    have : (1 : ℝ) ≤ B := by exact_mod_cast (by simp only [B]; omega : 1 ≤ B)
    nlinarith [(Nat.cast_nonneg #E : (0 : ℝ) ≤ #E)]
  refine ⟨U, X, R, hUX, hXc, sdiff_subset, fun x y => retained_symm, ?_, ?_⟩
  · -- few shadow pairs are erased
    have hsub : oShadow H \ R ⊆ (({p : V × V | Hv H M p.1 p.2} : Finset _) ∪
        (Uᶜ ×ˢ (univ : Finset V) ∪ (univ : Finset V) ×ˢ Uᶜ)) ∪ E := by
      rintro ⟨x, y⟩ h
      obtain ⟨h1, h2⟩ := mem_sdiff.1 h
      simp only [mem_union, mem_filter, mem_univ, true_and, mem_product, mem_compl, and_true]
      by_contra! hcon
      refine h2 (mem_sdiff.2 ⟨mem_lightPairs.2 ⟨?_, ?_, h1, ?_⟩, hcon.2⟩)
      · exact hcon.1.2.1
      · exact hcon.1.2.2
      · exact not_le.2 hcon.1.1
    have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add (card_heavy_le hT hfree hM)
        (card_union_le _ _))) _))
    rw [card_product, card_product, card_univ] at h1
    have h2 : (#(oShadow H \ R) : ℝ) ≤ c₁ * n + (#Uᶜ * n + n * #Uᶜ) + #E := by
      exact_mod_cast h1
    have h3 : (0 : ℝ) ≤ M * (#Uᶜ * n) := by positivity
    have h4 : (0 : ℝ) ≤ 6 * (k * k * n) + 6 * (2 * k * M * n) := by positivity
    have h5 : 0 ≤ θ * (n : ℝ) ^ 2 := by positivity
    linarith
  · -- the budget inequality
    have hb := D.budget (H := H) (M := M) (U := U) (X := X) (R := R) (fun x y => retained_symm)
      (fun x y h => by
        have := mem_sdiff.1 h
        by_contra h'
        exact this.2 (mem_filter.2 ⟨this.1, .inl (not_le.1 h')⟩))
      (fun x y h h' => (mem_sdiff.1 h).2 (mem_filter.2 ⟨(mem_sdiff.1 h).1, .inr (.inl h')⟩))
      (fun x y h hr hpos => by
        have := mem_sdiff.1 h
        by_contra h'
        by_cases ht : #(twoHv H M X x y) ≤ t
        · exact this.2 (mem_filter.2 ⟨this.1, .inr (.inr (.inl ⟨hr, ht, by
            change t + 1 - #(twoHv H M X x y) ≤ #(oneHv H M U x y); omega⟩))⟩)
        · exact this.2 (mem_filter.2 ⟨this.1, .inl (not_le.1 ht)⟩))
    set bad := #{q ∈ R | #(twoHv H M X q.1 q.2) ≠ t}
    set S := ∑ q ∈ R, (#(twoHv H M X q.1 q.2) + #(lst H M U R q.1 q.2))
    set exc := ∑ y, D.excess H M U (low H M U X R D.r) y
    have hexc : (exc : ℝ) ≤ θ / 16 * (n : ℝ) ^ 2 := hn₂ V (by omega) H U hfree hU _
    have hb' : (bad : ℝ) + 2 * (M + 1) * S ≤ 2 * (M + 1) * (t * #R + exc) := by exact_mod_cast hb
    have hb'' : (bad : ℝ) / (2 * (M + 1)) + S ≤ t * #R + exc := by
      have hM1 : (0 : ℝ) < 2 * (M + 1) := by positivity
      rw [div_add' _ _ _ hM1.ne', div_le_iff₀ hM1]; linarith
    have h1 := two_mul_card_le H hfree.1 M U X
    have h2 := sum_light_le (H := H) (M := M) (U := U) (X := X) (r := D.r) (t := t)
    have h3 := card_heavyTriples_le hT hfree hM
    have h4 := card_lightTriples_le (M := M) hT hfree
    set sq := ∑ w ∈ Xᶜ, hdeg H M w * hdeg H M w
    have h5 : 2 * #H ≤ S + (X₀ + 2 * M) * #E + (6 * (k * k * n) + 6 * (2 * k * M * n) +
        2 * (#Uᶜ * n * M) + sq) := by
      have : (#X + 2 * M) * #E ≤ (X₀ + 2 * M) * #E :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right hXc _)
      refine h1.trans ?_
      refine Nat.add_le_add (h2.trans (Nat.add_le_add_left this _)) ?_
      gcongr
    have h5' : (2 * #H : ℝ) ≤ S + (X₀ + 2 * M) * #E + (6 * (k * k * n) + 6 * (2 * k * M * n) +
        2 * (#Uᶜ * n * M) + sq) := by exact_mod_cast h5
    have h6 : ((X₀ + 2 * M : ℕ) : ℝ) * #E ≤ B * #E := by
      gcongr; simp only [B]; omega
    push_cast at h6
    have h7 : (0 : ℝ) ≤ #Uᶜ * n := by positivity
    have h8 : (0 : ℝ) ≤ c₁ * n := by positivity
    have h9 : 0 ≤ θ * (n : ℝ) ^ 2 := by positivity
    linarith

/-- The pairs of the shadow whose ends carry the same label of size `t`, all members of which
complete the pair to a triple. -/
def Labelled {V : Type*} (H : Finset (Finset V)) [DecidableEq V] (t : ℕ) (Λ : V → Finset V)
    (q : V × V) : Prop :=
  Λ q.1 = Λ q.2 ∧ #(Λ q.1) = t ∧ ∀ w ∈ Λ q.1, {q.1, q.2, w} ∈ H

open scoped Classical in
/-- **The shadow bound.** Twice the number of triples is at most `t` times the number of ordered
shadow pairs up to `o(n²)`.  Under near equality almost all shadow pairs are labelled by `t`-sets,
and every vertex carries only one label. -/
theorem TreeData.shadow_structure (D : TreeData T t) (hT : T.IsTree) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
      ∀ H : Finset (Finset V), ExpansionFree T H →
      (2 * #H : ℝ) ≤ t * #(oShadow H) + η * (Fintype.card V : ℝ) ^ 2 ∧
      (t * #(oShadow H) - δ * (Fintype.card V : ℝ) ^ 2 ≤ 2 * #H → ∃ Λ : V → Finset V,
        (#{q ∈ oShadow H | ¬ Labelled H t Λ q} : ℝ) ≤ η * (Fintype.card V : ℝ) ^ 2) := by
  set k := Fintype.card α
  let M : ℕ := k + k * k
  have hM : Big α M := le_rfl
  let θ : ℝ := η / (16 * (M + 1))
  have hM1 : (1 : ℝ) ≤ M + 1 := by
    have : (0 : ℝ) ≤ M := by positivity
    linarith
  have hθ : 0 < θ := by positivity
  have hθη : θ * (16 * (M + 1)) = η := by simp only [θ]; field_simp
  have hθη' : 16 * θ ≤ η := by nlinarith
  obtain ⟨X₀, n₁, hn₁⟩ := D.main_count.{u} hT hM θ hθ
  let Lc : ℕ := 2 ^ X₀ * (2 * (4 * k + 1))
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge (4 * Lc / η)
  refine ⟨θ, hθ, n₁ + n₂ + 1, fun V _ _ hn H hfree => ?_⟩
  set n := Fintype.card V
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlin : (Lc : ℝ) * n ≤ η / 4 * (n : ℝ) ^ 2 := by
    have h1 : (n₂ : ℝ) ≤ n := by exact_mod_cast (by omega : n₂ ≤ n)
    have h2 := (div_le_iff₀ hη).1 (hn₂.trans h1)
    nlinarith
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  obtain ⟨U, X, R, hUX, hX, hRl, hRs, hRc, hmain⟩ := hn₁ V (by omega) H hfree
  have hRo : R ⊆ oShadow H := fun q hq => (mem_filter.1 (hRl hq)).2.2.2.1
  have hRo' : (#R : ℝ) ≤ #(oShadow H) := by exact_mod_cast card_le_card hRo
  have hRt : (t * #R : ℝ) ≤ t * #(oShadow H) := by gcongr
  set bad := {q ∈ R | #(twoHv H M X q.1 q.2) ≠ t}
  have hbad0 : (0 : ℝ) ≤ #bad / (2 * (M + 1)) := by positivity
  refine ⟨by nlinarith, fun hnear => ?_⟩
  have hbad : (#bad : ℝ) ≤ η / 4 * (n : ℝ) ^ 2 := by
    have h1 : (#bad : ℝ) / (2 * (M + 1)) ≤ 2 * θ * (n : ℝ) ^ 2 := by linarith
    rw [div_le_iff₀ (by positivity)] at h1
    calc (#bad : ℝ) ≤ 2 * θ * (n : ℝ) ^ 2 * (2 * (M + 1)) := h1
      _ = (θ * (16 * (M + 1))) / 4 * (n : ℝ) ^ 2 := by ring
      _ = _ := by rw [hθη]
  -- the graph of each label, pruned to large minimum degree
  let Γ : Finset V → Finset (V × V) := fun A => {q ∈ R | twoHv H M X q.1 q.2 = A}
  have hΓs : ∀ A x y, (x, y) ∈ Γ A → (y, x) ∈ Γ A := by
    intro A x y h
    simp only [Γ, mem_filter] at h ⊢
    exact ⟨hRs _ _ h.1, by rw [twoHv_comm]; exact h.2⟩
  choose S hS1 hS2 using fun A => exists_prune (Γ A) (hΓs A) (4 * k + 1)
  have hSU : ∀ A, S A ⊆ U := by
    intro A x hx
    obtain ⟨y, hy⟩ := card_pos.1 (lt_of_lt_of_le (Nat.succ_pos _) (hS1 A x hx))
    exact (mem_lightPairs.1 (hRl (mem_filter.1 (mem_filter.1 hy).2).1)).1
  have hΓL : ∀ A, Labels H M (Γ A) A := by
    intro A x y h w hw
    have h' := (mem_filter.1 h).2
    simp only at h'
    rw [← h'] at hw
    exact (mem_twoHv.1 hw).2
  let 𝒜 := X.powerset.filter fun A => #A = t
  have hdisj : ∀ A ∈ 𝒜, ∀ A' ∈ 𝒜, ∀ x, x ∈ S A → x ∈ S A' → A = A' := by
    intro A hA A' hA' x hx hx'
    obtain ⟨hAX, hAt⟩ := mem_filter.1 hA
    obtain ⟨hAX', hAt'⟩ := mem_filter.1 hA'
    by_contra hne
    obtain ⟨w, hw, hw'⟩ : ∃ w ∈ A', w ∉ A := by
      by_contra! hcon
      exact hne (eq_of_subset_of_card_le hcon (by omega)).symm
    refine hfree.2 (D.of_common_vertex hM hAt.ge (hΓL A) (hΓL A') (hS1 A) (hS1 A') ?_ hx hx' hw hw')
    exact hUX.symm.mono (union_subset (mem_powerset.1 hAX) (mem_powerset.1 hAX'))
      (union_subset (hSU _) (hSU _))
  let Λ : V → Finset V := fun x => if h : ∃ A ∈ 𝒜, x ∈ S A then h.choose else ∅
  have hΛ : ∀ A ∈ 𝒜, ∀ x ∈ S A, Λ x = A := by
    intro A hA x hx
    have h : ∃ A ∈ 𝒜, x ∈ S A := ⟨A, hA, hx⟩
    have e : Λ x = h.choose := dite_eq_left h
    rw [e]
    exact hdisj _ h.choose_spec.1 _ hA x h.choose_spec.2 hx
  refine ⟨Λ, ?_⟩
  have hsub : {q ∈ oShadow H | ¬ Labelled H t Λ q} ⊆ (oShadow H \ R ∪ bad) ∪
      𝒜.biUnion fun A => {q ∈ Γ A | ¬ (q.1 ∈ S A ∧ q.2 ∈ S A)} := by
    rintro ⟨x, y⟩ h
    obtain ⟨h1, h2⟩ := mem_filter.1 h
    by_contra hcon
    simp only [mem_union, not_or] at hcon
    have hR : (x, y) ∈ R := by
      by_contra h'; exact hcon.1.1 (mem_sdiff.2 ⟨h1, h'⟩)
    have ht : #(twoHv H M X x y) = t := by
      by_contra h'; exact hcon.1.2 (mem_filter.2 ⟨hR, h'⟩)
    set A := twoHv H M X x y with hA
    have hA𝒜 : A ∈ 𝒜 := mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), ht⟩
    have hxy : (x, y) ∈ Γ A := mem_filter.2 ⟨hR, rfl⟩
    have hSA : x ∈ S A ∧ y ∈ S A := by
      by_contra h'
      exact hcon.2 (mem_biUnion.2 ⟨A, hA𝒜, mem_filter.2 ⟨hxy, h'⟩⟩)
    refine h2 ⟨(hΛ A hA𝒜 x hSA.1).trans (hΛ A hA𝒜 y hSA.2).symm, ?_, ?_⟩
    · rw [show Λ (x, y).1 = A from hΛ A hA𝒜 x hSA.1]; exact ht
    · rw [show Λ (x, y).1 = A from hΛ A hA𝒜 x hSA.1]
      exact fun w hw => (hΓL A x y hxy w hw).1
  have h𝒜 : #𝒜 ≤ 2 ^ X₀ := (card_filter_le _ _).trans (by
    rw [card_powerset]; exact Nat.pow_le_pow_right (by norm_num) hX)
  have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _)
      ((card_biUnion_le_card_mul _ _ (2 * (4 * k + 1) * n) fun A _ => hS2 A).trans
        (Nat.mul_le_mul_right _ h𝒜))))
  have h2 : (#{q ∈ oShadow H | ¬ Labelled H t Λ q} : ℝ) ≤
      #(oShadow H \ R) + #bad + (Lc : ℝ) * n := by
    simp only [Lc]
    refine (Nat.cast_le.2 h1).trans (le_of_eq ?_)
    push_cast; ring
  nlinarith

end EdgeCriticalTreeTriples

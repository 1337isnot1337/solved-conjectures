import Conjectures.RandomMonomialLefschetz.LevelConstant

/-!
# Random level algebras in the range `p ≍ D^(-(n-1))`

Theorem 4, part 2. The regions of Section 4.2 are replaced by boxes with side length `w = ⌊D / M⌋`
for a constant `M` that depends only on `n`.
-/

namespace RandomMonomialLefschetz

universe u

open Finset Filter Topology

/-- The monomials of degree `D` whose exponents after the first one lie in the intervals
`[s i, s i + w)`. -/
noncomputable def region {m : ℕ} (s : Fin m → ℕ) (w D : ℕ) : Finset (Fin (m + 1) →₀ ℕ) :=
  (mons (m + 1) D).filter fun b => ∀ i : Fin m, s i ≤ b i.succ ∧ b i.succ < s i + w

theorem mem_region {m : ℕ} {s : Fin m → ℕ} {w D : ℕ} {b : Fin (m + 1) →₀ ℕ} :
    b ∈ region s w D ↔ b.degree = D ∧ ∀ i : Fin m, s i ≤ b i.succ ∧ b i.succ < s i + w := by
  rw [region, mem_filter, mem_mons]

theorem card_region_ge {m : ℕ} {s : Fin m → ℕ} {w D : ℕ} (h : ∑ i, (s i + w) ≤ D) :
    w ^ m ≤ #(region s w D) := by
  classical
  have h1 : #(Fintype.piFinset fun _ : Fin m => range w) = w ^ m := by
    rw [Fintype.card_piFinset, prod_const, card_range, card_univ, Fintype.card_fin]
  rw [← h1]
  refine card_le_card_of_injOn (fun f => Finsupp.equivFunOnFinite.symm
    (Fin.cons (D - ∑ i, (s i + f i)) fun i => s i + f i : Fin (m + 1) → ℕ)) (fun f hf => ?_)
    fun f _ g _ hfg => ?_
  · have hf : ∀ i, f i < w := fun i => mem_range.mp (Fintype.mem_piFinset.mp hf i)
    have h2 : ∑ i, (s i + f i) ≤ ∑ i, (s i + w) :=
      sum_le_sum fun i _ => Nat.add_le_add_left (hf i).le _
    refine mem_coe.mpr (mem_region.mpr ⟨?_, fun i => ?_⟩)
    · rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ]
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Fin.cons_zero, Fin.cons_succ]
      omega
    · simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Fin.cons_succ]
      have := hf i
      omega
  · funext i
    have h2 := DFunLike.congr_fun hfg i.succ
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Fin.cons_succ] at h2
    omega

/-- The number of long boxes, minus one. -/
def boxes (k : ℕ) : ℕ := (k + 3) * (k + 7)

/-- The box for the set `V_r`. -/
noncomputable def longBox (k D w r : ℕ) : Finset (Fin (k + 3) →₀ ℕ) :=
  region (Fin.cons (r * w) fun _ : Fin (k + 1) => 0) w D

/-- The box for the set `U`. -/
noncomputable def centralBox (k D w : ℕ) : Finset (Fin (k + 3) →₀ ℕ) :=
  region (fun _ : Fin (k + 2) => (k + 6) * w) w D

theorem degree_split {k : ℕ} (b : Fin (k + 3) →₀ ℕ) :
    b.degree = b 0 + b 1 + ∑ i : Fin (k + 1), b i.succ.succ := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ, Fin.sum_univ_succ]
  exact (add_assoc _ _ _).symm

theorem mem_longBox {k D w r : ℕ} {b : Fin (k + 3) →₀ ℕ} : b ∈ longBox k D w r ↔
    b.degree = D ∧ (r * w ≤ b 1 ∧ b 1 < r * w + w) ∧ ∀ i : Fin (k + 1), b i.succ.succ < w := by
  rw [longBox, mem_region, Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, zero_add, zero_le, true_and]
  rfl

theorem mem_centralBox {k D w : ℕ} {b : Fin (k + 3) →₀ ℕ} : b ∈ centralBox k D w ↔
    b.degree = D ∧ ((k + 6) * w ≤ b 1 ∧ b 1 < (k + 6) * w + w) ∧
      ∀ i : Fin (k + 1), (k + 6) * w ≤ b i.succ.succ ∧ b i.succ.succ < (k + 6) * w + w := by
  rw [centralBox, mem_region, Fin.forall_fin_succ]
  rfl

theorem card_longBox_ge {k D w r : ℕ} (hr : r ≤ boxes k) (hD : (boxes k + k + 2) * w ≤ D) :
    w ^ (k + 2) ≤ #(longBox k D w r) := by
  refine card_region_ge ?_
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, zero_add, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul]
  have := Nat.mul_le_mul_right w hr
  nlinarith

theorem card_centralBox_ge {k D w : ℕ} (hD : (boxes k + k + 2) * w ≤ D) :
    w ^ (k + 2) ≤ #(centralBox k D w) := by
  refine card_region_ge ?_
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  refine le_trans ?_ hD
  rw [show (k + 2) * ((k + 6) * w + w) = ((k + 2) * (k + 7)) * w by ring]
  refine Nat.mul_le_mul_right w ?_
  rw [boxes]; nlinarith

theorem disjoint_centralBox_longBox {k D w r : ℕ} (hw : 0 < w) :
    Disjoint (centralBox k D w) (longBox k D w r) := by
  refine disjoint_left.mpr fun b h1 h2 => ?_
  have h3 := ((mem_centralBox.mp h1).2.2 0).1
  have h4 := (mem_longBox.mp h2).2.2 0
  nlinarith

/-- The divisors of degree `e` of the elements of `T`. -/
noncomputable def divs {n : ℕ} (T : Finset (Fin n →₀ ℕ)) (e : ℕ) : Finset (Fin n →₀ ℕ) := by
  classical
  exact (mons n e).filter fun u => ∃ b ∈ T, u ≤ b

theorem mem_divs {n : ℕ} {T : Finset (Fin n →₀ ℕ)} {e : ℕ} {u : Fin n →₀ ℕ} :
    u ∈ divs T e ↔ u.degree = e ∧ ∃ b ∈ T, u ≤ b := by
  classical
  rw [divs, mem_filter, mem_mons]

theorem cnt_eq_card_divs {n : ℕ} (B : Finset (Fin n →₀ ℕ)) (e : ℕ) :
    cnt (nonDivisors (B : Set (Fin n →₀ ℕ))) e = #(divs B e) := by
  rw [cnt, ← Set.ncard_coe_finset, up_nonDivisors]
  congr 1
  ext u
  rw [mem_coe, mem_divs, Set.mem_ofPred_eq, and_comm]
  simp [nonDivisors]

/-- The number of monomials that divide an element of a long box grows by at most `w^(k+1)` in one
step. -/
theorem card_divs_long_le {k D w e : ℕ} {T : Finset (Fin (k + 3) →₀ ℕ)}
    (hT : ∀ b ∈ T, ∃ r, b ∈ longBox k D w r) :
    #(divs T (e + 1)) ≤ #(divs T e) + w ^ (k + 1) := by
  classical
  rw [← card_filter_add_card_filter_not (s := divs T (e + 1)) (fun u => u 1 ≠ 0)]
  refine add_le_add ?_ ?_
  · refine card_le_card_of_injOn (fun u => u - Finsupp.single 1 1) (fun u hu => ?_)
      fun u hu v hv huv => ?_
    · obtain ⟨h1, h2⟩ := mem_filter.mp hu
      obtain ⟨h3, b, hb, hub⟩ := mem_divs.mp h1
      have h4 := congrArg Finsupp.degree (tsub_add_cancel_of_le
        (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h2)))
      rw [map_add, Finsupp.degree_single, h3] at h4
      exact mem_coe.mpr (mem_divs.mpr ⟨Nat.succ_injective h4, b, hb, tsub_le_self.trans hub⟩)
    · have h1 := tsub_add_cancel_of_le
        (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hu).2))
      have h2 := tsub_add_cancel_of_le
        (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hv).2))
      rw [← h1, ← h2]
      exact congrArg (· + Finsupp.single 1 1) huv
  · have h1 : #(Fintype.piFinset fun _ : Fin (k + 1) => range w) = w ^ (k + 1) := by
      rw [Fintype.card_piFinset, prod_const, card_range, card_univ, Fintype.card_fin]
    rw [← h1]
    refine card_le_card_of_injOn (fun u i => u i.succ.succ) (fun u hu => ?_)
      fun u hu v hv huv => ?_
    · obtain ⟨-, b, hb, hub⟩ := mem_divs.mp (mem_filter.mp hu).1
      obtain ⟨r, hr⟩ := hT b hb
      refine mem_coe.mpr (Fintype.mem_piFinset.mpr fun i => mem_range.mpr ?_)
      exact (hub _).trans_lt ((mem_longBox.mp hr).2.2 i)
    · obtain ⟨h2, h3⟩ := mem_filter.mp hu
      obtain ⟨h4, h5⟩ := mem_filter.mp hv
      have h2 := (mem_divs.mp h2).1
      have h4 := (mem_divs.mp h4).1
      rw [degree_split] at h2 h4
      push Not at h3 h5
      have h6 : ∀ i : Fin (k + 1), u i.succ.succ = v i.succ.succ := fun i => congrFun huv i
      rw [sum_congr rfl fun i _ => h6 i] at h2
      ext i
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => h6 i) i) i
      · omega
      · exact h3.trans h5.symm

/-- The configuration of Section 4.2: `b` is the only element of `B` outside the long boxes, it lies
in the central box, and every long box contains an element of `B`. Then the level algebra does not
have the weak Lefschetz property. -/
theorem configuration {k D w : ℕ} (hw : 0 < w) (hD : (boxes k + k + 2) * w ≤ D)
    (hD' : D < (boxes k + k + 3) * w) {B : Finset (Fin (k + 3) →₀ ℕ)} {b : Fin (k + 3) →₀ ℕ}
    (hb : b ∈ centralBox k D w) (hbB : b ∈ B)
    (hB : ∀ c ∈ B, c ≠ b → ∃ r, c ∈ longBox k D w r)
    (hlong : ∀ r ≤ boxes k, ∃ c ∈ B, c ∈ longBox k D w r) {d : ℕ}
    (hd : d + 1 + (k + 3) * w = D) :
    (∀ i ∈ range (d + 1 + 1), ¬ IsZero B (edge 0 1 i (d + 1 - i))) ∧
      cnt (nonDivisors (B : Set (Fin (k + 3) →₀ ℕ))) (d + 1) <
        cnt (nonDivisors (B : Set (Fin (k + 3) →₀ ℕ))) d := by
  classical
  constructor
  · intro i hi hz
    have hi := mem_range.mp hi
    set t := d + 1 - i with ht
    obtain ⟨r, hr1, hr2⟩ : ∃ r, t ≤ r * w ∧ r * w < t + w := by
      refine ⟨(t + w - 1) / w, ?_, ?_⟩
      · have h1 := Nat.div_add_mod (t + w - 1) w
        have h2 := Nat.mod_lt (t + w - 1) hw
        rw [mul_comm] at h1
        omega
      · have h1 := Nat.div_mul_le_self (t + w - 1) w
        omega
    have hr : r ≤ boxes k := by
      by_contra h
      have h1 := Nat.mul_le_mul_right w (Nat.succ_le_of_lt (not_le.mp h))
      have h2 : (boxes k).succ * w = boxes k * w + w := Nat.succ_mul _ _
      have h3 : (boxes k + k + 3) * w = boxes k * w + (k + 3) * w := by ring
      omega
    obtain ⟨c, hcB, hc⟩ := hlong r hr
    obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := mem_longBox.mp hc
    refine hz c hcB ?_
    have h5 : ∑ i : Fin (k + 1), c i.succ.succ ≤ (k + 1) * w := by
      calc _ ≤ ∑ _i : Fin (k + 1), w := sum_le_sum fun i _ => (h4 i).le
        _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    rw [degree_split] at h1
    have h7 : (k + 3) * w = (k + 1) * w + 2 * w := by ring
    have h6 : i ≤ c 0 := by omega
    intro x
    rw [edge, Finsupp.add_apply]
    refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x
    · simpa using h6
    · have : t ≤ c 1 := hr1.trans h2
      simpa using this
    · rw [Finsupp.single_eq_of_ne (Fin.succ_ne_zero _),
        Finsupp.single_eq_of_ne (show x.succ.succ ≠ 1 from
          (Fin.succ_injective _).ne (Fin.succ_ne_zero x)), add_zero]
      exact Nat.zero_le _
  · rw [cnt_eq_card_divs, cnt_eq_card_divs]
    obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := mem_centralBox.mp hb
    have hT : ∀ c ∈ B.erase b, ∃ r, c ∈ longBox k D w r := fun c hc =>
      hB c (mem_of_mem_erase hc) (ne_of_mem_erase hc)
    have hsplit : ∀ e, divs B e = divs {b} e ∪ divs (B.erase b) e := fun e => by
      ext u
      rw [mem_union, mem_divs, mem_divs, mem_divs]
      constructor
      · rintro ⟨h5, c, hc, huc⟩
        by_cases hcb : c = b
        · exact .inl ⟨h5, b, mem_singleton_self b, hcb ▸ huc⟩
        · exact .inr ⟨h5, c, mem_erase.mpr ⟨hcb, hc⟩, huc⟩
      · rintro (⟨h5, c, hc, huc⟩ | ⟨h5, c, hc, huc⟩)
        · exact ⟨h5, c, mem_singleton.mp hc ▸ hbB, huc⟩
        · exact ⟨h5, c, mem_of_mem_erase hc, huc⟩
    have htail : (k + 1) * ((k + 6) * w) ≤ ∑ i : Fin (k + 1), b i.succ.succ := by
      calc _ = ∑ _i : Fin (k + 1), (k + 6) * w := by
            rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ _ := sum_le_sum fun i _ => (h4 i).1
    have htail' : ∑ i : Fin (k + 1), b i.succ.succ ≤ (k + 1) * ((k + 6) * w + w) := by
      calc _ ≤ ∑ _i : Fin (k + 1), ((k + 6) * w + w) := sum_le_sum fun i _ => (h4 i).2.le
        _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have h1' := h1
    rw [degree_split] at h1'
    have hdisj : Disjoint (divs {b} d) (divs (B.erase b) d) := by
      refine disjoint_left.mpr fun u hu hu' => ?_
      obtain ⟨h5, c, hc, huc⟩ := mem_divs.mp hu
      rw [mem_singleton.mp hc] at huc
      obtain ⟨-, c', hc', huc'⟩ := mem_divs.mp hu'
      obtain ⟨r, hr⟩ := hT c' hc'
      have h6 : ∑ i : Fin (k + 1), u i.succ.succ ≤ (k + 1) * w := by
        calc _ ≤ ∑ _i : Fin (k + 1), w :=
              sum_le_sum fun i _ => (huc' _).trans ((mem_longBox.mp hr).2.2 i).le
          _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      rw [degree_split] at h5
      have h7 := huc 0
      have h8 := huc 1
      have h9 : d + (k + 1) * ((k + 6) * w) ≤ D + (k + 1) * w := by omega
      nlinarith [Nat.zero_le (k * k * w), Nat.zero_le (k * w)]
    have hC : #(divs {b} (d + 1)) ≤ #(mons (k + 3) ((k + 3) * w)) := by
      have h5 := card_divisors_le (e := d + 1) h1
      rw [show D - (d + 1) = (k + 3) * w by omega] at h5
      refine le_trans (card_le_card fun u hu => ?_) h5
      obtain ⟨h6, c, hc, huc⟩ := mem_divs.mp hu
      exact mem_filter.mpr ⟨mem_mons.mpr h6, mem_singleton.mp hc ▸ huc⟩
    have hbig : ∀ i, (k + 3) * w + 1 ≤ b i := by
      have hw1 : (k + 6) * w = (k + 3) * w + 3 * w := by ring
      intro i
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
      · have h5 : (boxes k + k + 2) * w =
            (k + 1) * ((k + 6) * w + w) + ((k + 6) * w + w) + ((k + 3) * w + (k + 6) * w) := by
          rw [boxes]; ring
        omega
      · have : (k + 6) * w ≤ b 1 := h2
        exact (by omega : (k + 3) * w + 1 ≤ b 1)
      · have := (h4 i).1
        omega
    have hC' : #(mons (k + 3) ((k + 3) * w + 1)) ≤ #(divs {b} d) := by
      refine card_le_card_of_injOn (fun u => b - u) (fun u hu => ?_) fun u hu v hv huv => ?_
      · have h5 := mem_mons.mp (mem_coe.mp hu)
        have hub : u ≤ b := fun i => (Finsupp.le_degree i u).trans (h5.trans_le (hbig i))
        have h6 := congrArg Finsupp.degree (tsub_add_cancel_of_le hub)
        rw [map_add, h5, h1] at h6
        have h7 : (b - u).degree = d := by omega
        exact mem_coe.mpr (mem_divs.mpr ⟨h7, b, mem_singleton_self b, tsub_le_self⟩)
      · have hub : ∀ u ∈ mons (k + 3) ((k + 3) * w + 1), u ≤ b := fun u hu i =>
          (Finsupp.le_degree i u).trans ((mem_mons.mp hu).trans_le (hbig i))
        rw [← tsub_tsub_cancel_of_le (hub u hu), ← tsub_tsub_cancel_of_le (hub v hv)]
        exact congrArg (b - ·) huv
    have hE := card_divs_long_le (e := d) hT
    have hgrow : w ^ (k + 1) < ((k + 3) * w + k + 2).choose (k + 1) := by
      have h5 := Nat.pow_sub_le_descFactorial ((k + 3) * w + k + 2) (k + 1)
      rw [Nat.descFactorial_eq_factorial_mul_choose,
        show (k + 3) * w + k + 2 + 1 - (k + 1) = (k + 3) * w + 2 by omega] at h5
      have h6 : (k + 1).factorial ≤ (k + 1) ^ (k + 1) := Nat.factorial_le_pow _
      have h7 : ((k + 1) * w) ^ (k + 1) < ((k + 3) * w + 2) ^ (k + 1) :=
        Nat.pow_lt_pow_left (by nlinarith) (Nat.succ_ne_zero k)
      rw [mul_pow] at h7
      refine lt_of_mul_lt_mul_left ?_ (Nat.zero_le (k + 1).factorial)
      exact (Nat.mul_le_mul_right _ h6).trans_lt (h7.trans_le h5)
    rw [card_mons_succ] at hC'
    rw [hsplit, hsplit, card_union_of_disjoint hdisj]
    have := card_union_le (divs {b} (d + 1)) (divs (B.erase b) (d + 1))
    omega

/-! ### The probability of the configuration -/

/-- The event that `B` contains exactly one element of `Q`, and that it lies in `S`. -/
theorem Pr_exactly_one {α : Type*} [DecidableEq α] {U S Q : Finset α} (hS : S ⊆ Q) (hQ : Q ⊆ U)
    (p : ℝ) : Pr U p (fun B => ∃ x ∈ S, x ∈ B ∧ ∀ y ∈ Q, y ≠ x → y ∉ B) =
      #S * (p * (1 - p) ^ (#Q - 1)) := by
  classical
  have h1 : Pr U p (fun B => ∃ x ∈ S, x ∈ B ∧ ∀ y ∈ Q, y ≠ x → y ∉ B) =
      ∑ x ∈ S, Pr U p (fun B => {x} ⊆ B ∧ ∀ y ∈ Q.erase x, y ∉ B) := by
    simp only [Pr]
    rw [← Ex_sum]
    refine Ex_congr fun B _ => ?_
    by_cases h : ∃ x ∈ S, x ∈ B ∧ ∀ y ∈ Q, y ≠ x → y ∉ B
    · rw [ite_eq_left h]
      obtain ⟨x, hx, hxB, hy⟩ := h
      rw [sum_eq_single x]
      · rw [ite_eq_left ⟨singleton_subset_iff.mpr hxB, fun y h =>
          hy y (mem_of_mem_erase h) (ne_of_mem_erase h)⟩]
      · intro y hyS hyx
        rw [ite_eq_right]
        exact fun h => hy y (hS hyS) hyx (singleton_subset_iff.mp h.1)
      · exact fun h => absurd hx h
    · rw [ite_eq_right h, sum_eq_zero]
      intro x hx
      rw [ite_eq_right]
      exact fun h' => h ⟨x, hx, singleton_subset_iff.mp h'.1, fun y hy hyx =>
        h'.2 y (mem_erase.mpr ⟨hyx, hy⟩)⟩
  rw [h1, sum_congr rfl (g := fun _ => p * (1 - p) ^ (#Q - 1)), sum_const, nsmul_eq_mul]
  intro x hx
  rw [Pr_pattern (singleton_subset_iff.mpr (hQ (hS hx))) _
    (disjoint_singleton_left.mpr (notMem_erase x Q)), card_singleton, pow_one,
    inter_eq_left.mpr ((erase_subset x Q).trans hQ), card_erase_of_mem (hS hx)]

/-- The probability of the configuration is bounded below when `c ≤ p w^(n-1)` and
`p N ≤ C`, where `N` is the number of monomials of degree `D`. -/
theorem Pr_configuration_ge {k D w d : ℕ} (hw : 0 < w) (hD : (boxes k + k + 2) * w ≤ D)
    (hD' : D < (boxes k + k + 3) * w) (hd : d + 1 + (k + 3) * w = D) {p c C : ℝ} (h0 : 0 ≤ p)
    (h2 : p ≤ 1 / 2) (hc0 : 0 < c) (hc : c ≤ p * (w : ℝ) ^ (k + 2))
    (hC : p * #(mons (k + 3) D) ≤ C) :
    c * Real.exp (-(2 * C)) * (1 - Real.exp (-c)) ^ (boxes k + 1) ≤
      Pr (mons (k + 3) D) p (fun B =>
        (∀ i ∈ range (d + 1 + 1), ¬ IsZero B (edge 0 1 i (d + 1 - i))) ∧
          cnt (nonDivisors (B : Set (Fin (k + 3) →₀ ℕ))) (d + 1) <
            cnt (nonDivisors (B : Set (Fin (k + 3) →₀ ℕ))) d) := by
  classical
  have h1 : p ≤ 1 := by linarith
  set U := mons (k + 3) D with hU
  let V : Finset (Fin (k + 3) →₀ ℕ) := U.filter fun b => ∃ r, b ∈ longBox k D w r
  have hlongU : ∀ r, longBox k D w r ⊆ V := fun r b hb =>
    mem_filter.mpr ⟨mem_mons.mpr (mem_longBox.mp hb).1, r, hb⟩
  have hcent : centralBox k D w ⊆ U \ V := fun b hb => by
    refine mem_sdiff.mpr ⟨mem_mons.mpr (mem_centralBox.mp hb).1, fun h => ?_⟩
    obtain ⟨r, hr⟩ := (mem_filter.mp h).2
    exact disjoint_left.mp (disjoint_centralBox_longBox hw) hb hr
  let E : Finset (Fin (k + 3) →₀ ℕ) → Prop := fun B =>
    ∃ x ∈ centralBox k D w, x ∈ B ∧ ∀ y ∈ U \ V, y ≠ x → y ∉ B
  let F : Finset (Fin (k + 3) →₀ ℕ) → Prop := fun B =>
    ∀ r ∈ range (boxes k + 1), ∃ y ∈ longBox k D w r, y ∈ B
  have hE : DependsOnlyOn E ((U \ V : Finset _) : Set (Fin (k + 3) →₀ ℕ)) := fun A B hAB => by
    refine propext (exists_congr fun x => and_congr_right fun hx => and_congr (hAB x (hcent hx)) ?_)
    exact forall₂_congr fun y hy => imp_congr_right fun _ => not_congr (hAB y hy)
  have hF : DependsOnlyOn F (V : Set (Fin (k + 3) →₀ ℕ)) := fun A B hAB =>
    propext (forall₂_congr fun r _ => exists_congr fun y => and_congr_right fun hy =>
      hAB y (hlongU r hy))
  have hEF := Pr_and_of_disjoint (U := U) (p := p) hE hF (disjoint_coe.mpr sdiff_disjoint)
  have hPE : c * Real.exp (-(2 * C)) ≤ Pr U p E := by
    rw [Pr_exactly_one hcent sdiff_subset]
    have h3 : Real.exp (-(2 * C)) ≤ (1 - p) ^ (#(U \ V) - 1) := by
      have h4 := Pr_avoid_ge_exp h0 h2 U (Q := U) hC
      rw [Pr_avoid, inter_self] at h4
      exact h4.trans (pow_le_pow_of_le_one (by linarith) (by linarith)
        ((Nat.sub_le _ _).trans (card_le_card sdiff_subset)))
    have h5 : (w : ℝ) ^ (k + 2) ≤ #(centralBox k D w) := by exact_mod_cast card_centralBox_ge hD
    calc c * Real.exp (-(2 * C)) ≤ p * #(centralBox k D w) * (1 - p) ^ (#(U \ V) - 1) :=
          mul_le_mul (hc.trans (mul_le_mul_of_nonneg_left h5 h0)) h3 (Real.exp_pos _).le
            (by positivity)
      _ = _ := by ring
  have hc1 : 0 ≤ 1 - Real.exp (-c) := by
    have : Real.exp (-c) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hPF : (1 - Real.exp (-c)) ^ (boxes k + 1) ≤ Pr U p F := by
    refine le_trans ?_ (Pr_harris_forall h0 h1 (range (boxes k + 1)) _ fun r _ B B' hB h => ?_)
    · rw [← card_range (boxes k + 1), ← prod_const]
      rw [card_range]
      refine prod_le_prod₀ (fun _ _ => hc1) fun r hr => ?_
      have hr := Nat.lt_succ_iff.mp (mem_range.mp hr)
      have h5 : (w : ℝ) ^ (k + 2) ≤ #(longBox k D w r) := by exact_mod_cast card_longBox_ge hr hD
      have h6 := Pr_avoid_le_exp h1 ((hlongU r).trans (filter_subset _ _))
        (hc.trans (mul_le_mul_of_nonneg_left h5 h0))
      have h7 : Pr U p (fun B => ∃ y ∈ longBox k D w r, y ∈ B) =
          1 - Pr U p (fun B => ∀ y ∈ longBox k D w r, y ∉ B) := by
        rw [← Pr_not]
        exact Pr_congr fun B _ => by push Not; rfl
      rw [h7]
      linarith
    · obtain ⟨y, hy, hyB⟩ := h
      exact ⟨y, hy, hB hyB⟩
  calc _ ≤ Pr U p E * Pr U p F := mul_le_mul hPE hPF (pow_nonneg hc1 _) (Pr_nonneg h0 h1)
    _ = _ := hEF.symm
    _ ≤ _ := Pr_mono h0 h1 fun B hBU ⟨⟨b, hb, hbB, hy⟩, hlong⟩ => by
      refine configuration hw hD hD' hb hbB (fun c hcB hcb => ?_)
        (fun r hr => ?_) hd
      · by_contra h
        exact hy c (mem_sdiff.mpr ⟨hBU hcB, fun hcV => h (mem_filter.mp hcV).2⟩) hcb hcB
      · obtain ⟨y, h3, h4⟩ := hlong r (mem_range.mpr (Nat.lt_succ_of_le hr))
        exact ⟨y, h4, h3⟩

/-- **Theorem 4, part 2**, with a bound that does not depend on the field. -/
theorem theorem_4_part_2_uniform {n : ℕ} (hn : 3 ≤ n) {l : Filter ℕ} (hl : l ≤ atTop)
    {p : ℕ → unitInterval} {t : ℝ} (ht : 0 < t)
    (hp : Tendsto (fun D => (p D : ℝ) * (D : ℝ) ^ (n - 1)) l (𝓝 t)) :
    ∃ c < (1 : ℝ), ∀ᶠ D in l, ∀ (K : Type u) [Field K],
      prob₂ n D (p D) (fun B => HasWLP (levelIdeal K B)) ≤ c := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [show k + 3 - 1 = k + 2 by omega] at hp
  set m : ℕ := boxes k + k + 2 with hm
  set c : ℝ := t / 2 / (2 * m) ^ (k + 2) with hc
  set C : ℝ := (((k + 3 : ℕ) : ℝ)) ^ (k + 2) * (2 * t) with hC
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hc0 : 0 < c := by positivity
  refine ⟨1 - c * Real.exp (-(2 * C)) * (1 - Real.exp (-c)) ^ (boxes k + 1), ?_, ?_⟩
  · have : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h1 : 0 < c * Real.exp (-(2 * C)) * (1 - Real.exp (-c)) ^ (boxes k + 1) :=
      mul_pos (mul_pos hc0 (Real.exp_pos _)) (pow_pos (by linarith) _)
    linarith
  have hsmall : ∀ᶠ D : ℕ in l, 4 * t ≤ (D : ℝ) :=
    hl ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (4 * t))
  filter_upwards [hp.eventually (lt_mem_nhds (by linarith : t / 2 < t)),
    hp.eventually (gt_mem_nhds (by linarith : t < 2 * t)), hsmall,
    hl (eventually_ge_atTop (m * m))] with D h1 h2 h3 h4 K _
  have hDpos : (0 : ℝ) < D := by linarith
  have hD1 : (1 : ℝ) ≤ D := by
    have : 1 ≤ m * m := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this.trans h4
  have hp0 : 0 < (p D : ℝ) := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (pow_nonneg hDpos.le (k + 2))
    linarith
  have hphalf : (p D : ℝ) ≤ 1 / 2 := by
    have h5 : (p D : ℝ) * D ≤ p D * (D : ℝ) ^ (k + 2) :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ hD1 (by omega)) hp0.le
    nlinarith
  set w := D / m with hw
  have hmpos : 0 < m := by omega
  have hmw : m ≤ w := (Nat.le_div_iff_mul_le hmpos).mpr h4
  have hw0 : 0 < w := hmpos.trans_le hmw
  have hwD : m * w ≤ D := Nat.mul_div_le D m
  have hwD1 : D < m * w + m := Nat.lt_mul_div_succ D hmpos
  have hwD' : D < (boxes k + k + 3) * w := by
    have : (boxes k + k + 3) * w = m * w + w := by rw [hm]; ring
    omega
  obtain ⟨d, hd⟩ : ∃ d, d + 1 + (k + 3) * w = D := by
    have h5 : m * w = (k + 3) * w + (boxes k - 1) * w := by
      rw [← add_mul]; congr 1
      have : 1 ≤ boxes k := Nat.mul_pos (by omega) (by omega)
      omega
    have h6 : 1 ≤ (boxes k - 1) * w := Nat.mul_pos (by
      have : 3 * 7 ≤ boxes k := Nat.mul_le_mul (by omega) (by omega)
      omega) hw0
    exact ⟨D - (k + 3) * w - 1, by omega⟩
  have hc' : c ≤ p D * (w : ℝ) ^ (k + 2) := by
    have h5 : (D : ℝ) ≤ 2 * m * w := by
      have : D ≤ 2 * m * w := by nlinarith
      exact_mod_cast this
    rw [hc, div_le_iff₀ (by positivity)]
    calc t / 2 ≤ p D * (D : ℝ) ^ (k + 2) := h1.le
      _ ≤ p D * (2 * m * w) ^ (k + 2) := by gcongr
      _ = _ := by rw [mul_pow]; ring
  have hC' : (p D : ℝ) * #(mons (k + 3) D) ≤ C := by
    have h5 := card_mons_le (n := k + 3) (by omega) (D := D) (by exact_mod_cast hDpos)
    rw [show k + 3 - 1 = k + 2 by omega] at h5
    calc (p D : ℝ) * #(mons (k + 3) D)
        ≤ p D * (((k + 3 : ℕ) : ℝ) ^ (k + 2) * (D : ℝ) ^ (k + 2)) := by gcongr
      _ = ((k + 3 : ℕ) : ℝ) ^ (k + 2) * (p D * (D : ℝ) ^ (k + 2)) := by ring
      _ ≤ _ := by rw [hC]; gcongr
  exact prob₂_hasWLP_le K (by omega) hp0 (by simp)
    (Pr_configuration_ge hw0 hwD hwD' hd hp0.le hphalf hc0 hc' hC')

/-- **Theorem 4, part 2.** If `p D^(n-1)` tends to a positive real number, then the limit superior
of the probability of the weak Lefschetz property is less than `1`, over every field. -/
theorem theorem_4_part_2 {n : ℕ} (K : Type u) [Field K] (hn : 3 ≤ n) {l : Filter ℕ} [l.NeBot]
    (hl : l ≤ atTop) {p : ℕ → unitInterval} {t : ℝ} (ht : 0 < t)
    (hp : Tendsto (fun D => (p D : ℝ) * (D : ℝ) ^ (n - 1)) l (𝓝 t)) :
    limsup (fun D => prob₂ n D (p D) fun B => HasWLP (levelIdeal K B)) l < 1 := by
  obtain ⟨c, hc, h⟩ := theorem_4_part_2_uniform hn hl ht hp
  exact (limsup_le_of_tendsto (fun _ => prob₂_nonneg _ _ _ _) (h.mono fun D hD => hD K)
    tendsto_const_nhds).trans_lt hc

/-- The remark on Corollary 5.6 (ii) of the paper: for `p = (n-1)! D^(-(n-1))` the probability of the
weak Lefschetz property does not tend to `1`. -/
theorem corollary_5_6_remark {n : ℕ} (K : Type u) [Field K] (hn : 3 ≤ n) {p : ℕ → unitInterval}
    (hp : ∀ᶠ D : ℕ in atTop, (p D : ℝ) = (n - 1).factorial / (D : ℝ) ^ (n - 1)) :
    ¬ Tendsto (fun D => prob₂ n D (p D) fun B => HasWLP (levelIdeal K B)) atTop (𝓝 1) := by
  intro h
  have h1 := theorem_4_part_2 K hn le_rfl (t := (n - 1).factorial)
    (by exact_mod_cast Nat.factorial_pos _) (p := p) (by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hp, eventually_gt_atTop 0] with D hD hD0
      have : (D : ℝ) ≠ 0 := by exact_mod_cast hD0.ne'
      rw [hD]; field_simp)
  exact absurd h.limsup_eq h1.ne

end RandomMonomialLefschetz

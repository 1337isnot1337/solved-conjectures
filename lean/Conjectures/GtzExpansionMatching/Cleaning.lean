/-
Lemmas 6 and 7: the exceptional vertices and the cleaned blow-up structure.
-/
import Conjectures.GtzExpansionMatching.Stability
import Mathlib.Combinatorics.Pigeonhole

namespace GtzExpansionMatching

open Finset
open Filter (atTop eventually_ge_atTop)

variable {r k s : ℕ} {W : Type} [Fintype W] [DecidableEq W]
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype W] in
/-- There are at most `C(|D| - 1, j - 1)` sets of size `j` through `v`. -/
lemma card_containing_le (D : Finset W) (j : ℕ) (v : W) (hv : v ∈ D) :
    ((D.powersetCard j).filter fun e => v ∈ e).card ≤ (D.card - 1).choose (j - 1) := by
  have h1 : ((D.powersetCard j).filter fun e => v ∈ e).card
      ≤ ((D.erase v).powersetCard (j - 1)).card := by
    refine card_le_card_of_injOn (fun e => e.erase v) (fun e he => ?_) fun e he f hf h => ?_
    · rw [mem_coe, mem_filter, mem_powersetCard] at he
      rw [mem_coe, mem_powersetCard, card_erase_of_mem he.2, he.1.2]
      exact ⟨erase_subset_erase _ he.1.1, rfl⟩
    · rw [mem_coe, mem_filter] at he hf
      rw [← insert_erase he.2, ← insert_erase hf.2]
      exact congrArg _ h
  rwa [card_powersetCard, card_erase_of_mem hv] at h1

/-- The weighted degree is split according to membership in `E₂*`. -/
lemma wd_le {L : Fin s → Finset (Finset W)} (K : ℕ) (v : W) :
    wd r L v ≤ s * ((E2 r L K).filter fun e => v ∈ e).card
      + K * (Fintype.card W - 1).choose (r - 2) := by
  have h0 := card_containing_le (univ : Finset W) (r - 1) v (mem_univ _)
  rw [card_univ, show r - 1 - 1 = r - 2 by omega] at h0
  set F := (univ.powersetCard (r - 1)).filter fun e : Finset W => v ∈ e with hF
  have h1 : (E2 r L K).filter (fun e => v ∈ e) = F.filter fun e => K ≤ dg L e := by
    rw [E2, hF, filter_comm]
  rw [wd, ← hF, h1, ← sum_filter_add_sum_filter_not F fun e => K ≤ dg L e]
  refine Nat.add_le_add ?_ ?_
  · rw [mul_comm, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun e _ => ?_
    simpa [dg] using card_filter_le (univ : Finset (Fin s)) fun a => e ∈ L a
  · refine (sum_le_card_nsmul _ _ K fun e he => ?_).trans ?_
    · have := (mem_filter.1 he).2
      omega
    · rw [smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left _ ((card_filter_le _ _).trans h0)

/-- A vertex with large degree in `L a` belongs to the active support. -/
lemma mem_supp_of_lt_dv {L : Fin s → Finset (Finset W)} (hr : 3 ≤ r)
    (hL : ∀ a, ∀ e ∈ L a, e.card = r - 1) {M : ℕ} {a : Fin s} {v : W}
    (h : (r - 2) * M * Fintype.card W ^ (r - 3) < dv L a v) : v ∈ supp r L M a := by
  by_contra hn
  exact (not_le.2 h) (dv_le_of_notMem_supp hr hL hn)

/-- The exceptional set `B`. -/
noncomputable def Bset (r : ℕ) (L : Fin s → Finset (Finset W)) (M K : ℕ) (τ : ℝ) : Finset W :=
  univ.filter fun v => τ * (Fintype.card W - 1).choose (r - 2)
    ≤ (((E2 r L K \ E2' r L M K).filter fun e => v ∈ e).card : ℝ)

open scoped Classical in
/-- The part of index `j` of `f` inside the `Γ`-neighbourhood of `v`. -/
noncomputable def nb {q : ℕ} (H : SimpleGraph W) (f : W → Fin q) (v : W) (j : Fin q) : Finset W :=
  univ.filter fun x => f x = j ∧ H.Adj v x

/-- The part of index `j` of `f`. -/
def part {q : ℕ} (f : W → Fin q) (j : Fin q) : Finset W := univ.filter fun x => f x = j

omit [DecidableEq W] in
lemma nb_subset {q : ℕ} (H : SimpleGraph W) (f : W → Fin q) (v : W) (j : Fin q) :
    nb H f v j ⊆ part f j := by
  classical
  intro x hx
  exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.1⟩

/-- The exceptional set `Z`. -/
noncomputable def Zset {q : ℕ} (r : ℕ) (L : Fin s → Finset (Finset W)) (M K : ℕ) (τ c3 : ℝ)
    (f : W → Fin q) : Finset W :=
  univ.filter fun v => v ∉ Bset r L M K τ ∧
    ∀ j, c3 * (part f j).card ≤ (nb (Γ r L M K) f v j).card

/-- `M₆ = ⌈4v/c₃^q⌉`, the number of vertices of `Z` with a common index set used in Lemma 6
(the written proof has `⌈2v/c₃^q⌉`). -/
noncomputable def m6 (v q : ℕ) (c3 : ℝ) : ℕ := ⌈4 * (v : ℝ) / c3 ^ q⌉₊

/-- The constant used for `c_univ` in Lemma 6, `c₃^q / (2 C(M₆, v))`
(the written proof has `(c₃^q/2)^v`). -/
noncomputable def cuniv (v q : ℕ) (c3 : ℝ) : ℝ := c3 ^ q / (2 * (m6 v q c3).choose v)

lemma v_le_m6 {v q : ℕ} {c3 : ℝ} (hc : 0 < c3) (hc1 : c3 ≤ 1) : v ≤ m6 v q c3 := by
  have h1 : (v : ℝ) ≤ 4 * v / c3 ^ q := by
    rw [le_div_iff₀ (by positivity)]
    have := pow_le_one₀ (n := q) hc.le hc1
    have h2 : (0 : ℝ) ≤ v := by positivity
    have := mul_le_mul_of_nonneg_left this h2
    linarith
  unfold m6
  exact_mod_cast h1.trans (Nat.le_ceil _)

lemma cuniv_pos {v q : ℕ} {c3 : ℝ} (hc : 0 < c3) (hc1 : c3 ≤ 1) : 0 < cuniv v q c3 := by
  have : (0 : ℝ) < (m6 v q c3).choose v := by
    exact_mod_cast Nat.choose_pos (v_le_m6 hc hc1)
  unfold cuniv
  positivity

lemma cuniv_le_one {v q : ℕ} {c3 : ℝ} (hc : 0 < c3) (hc1 : c3 ≤ 1) : cuniv v q c3 ≤ 1 := by
  have h1 : (1 : ℝ) ≤ (m6 v q c3).choose v := by
    exact_mod_cast Nat.choose_pos (v_le_m6 hc hc1)
  have h2 := pow_le_one₀ (n := q) hc.le hc1
  unfold cuniv
  rw [div_le_one (by positivity)]
  linarith

omit [DecidableEq W] in
/-- Parts of an almost balanced partition are large. -/
lemma card_part_ge {q N : ℕ} (hq : 1 ≤ q) {f : W → Fin q} {τ : ℝ} (hτ : τ ≤ 1 / (2 * q))
    (hbal : ∀ i, |((part f i).card : ℝ) - N / q| ≤ τ * N) (i : Fin q) :
    (N : ℝ) / (2 * q) ≤ (part f i).card := by
  have h1 := (abs_le.1 (hbal i)).1
  have h2 := mul_le_mul_of_nonneg_right hτ (show (0 : ℝ) ≤ N by positivity)
  have h3 : (N : ℝ) / q = N / (2 * q) + 1 / (2 * q) * N := by
    have : (q : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  linarith

omit [DecidableEq W] in
open scoped Classical in
/-- Large subsets of distinct parts of an almost multipartite graph span many transversal
cliques. -/
lemma many_tuples {q N : ℕ} {τ b : ℝ} (H : SimpleGraph W) (f : W → Fin q)
    (hsd : (pr univ univ (fun x y => ¬(H.Adj x y ↔ f x ≠ f y)) : ℝ) ≤ 2 * τ * (N : ℝ) ^ 2)
    (hτ : 0 ≤ τ) (hb0 : 0 < b) (Dg : Fin q → Finset W) (hD : ∀ j, Dg j ⊆ part f j)
    (hDgc : ∀ j, b * N ≤ (Dg j).card) (h4 : (q : ℝ) ^ 2 * (2 * τ / b ^ 2) ≤ 1 / 2) :
    b ^ q / 2 * (N : ℝ) ^ q ≤ ((tup H Dg).card : ℝ) := by
  classical
  set T := Fintype.piFinset Dg with hT
  set P : ℝ := ∏ j : Fin q, ((Dg j).card : ℝ) with hP
  have hTc : (T.card : ℝ) = P := by rw [hT, Fintype.card_piFinset, Nat.cast_prod]
  have hPl : (b * N) ^ q ≤ P := by
    have h1 : ∏ _j : Fin q, b * (N : ℝ) = (b * N) ^ q := by
      rw [prod_const, card_univ, Fintype.card_fin]
    rw [← h1, hP]
    exact prod_le_prod₀ (fun _ _ => mul_nonneg hb0.le (Nat.cast_nonneg _)) fun j _ => hDgc j
  have hP0 : 0 ≤ P := prod_nonneg fun _ _ => Nat.cast_nonneg _
  set bad : Fin q × Fin q → Finset (Fin q → W) := fun p =>
    T.filter fun w => p.1 ≠ p.2 ∧ ¬H.Adj (w p.1) (w p.2) with hbadd
  have h1 : T ⊆ tup H Dg ∪ univ.biUnion bad := by
    intro w hw
    by_cases h : ∀ i j, i ≠ j → H.Adj (w i) (w j)
    · exact mem_union_left _ (mem_tup.2 ⟨Fintype.mem_piFinset.1 hw, h⟩)
    · push Not at h
      obtain ⟨i, j, hij, hn⟩ := h
      exact mem_union_right _ (mem_biUnion.2 ⟨(i, j), mem_univ _,
        mem_filter.2 ⟨hw, hij, hn⟩⟩)
  have h2 : ∀ p, ((bad p).card : ℝ) ≤ 2 * τ / b ^ 2 * P := by
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · have : bad (i, j) = ∅ := by
        rw [hbadd]; exact filter_eq_empty_iff.2 fun w _ h => h.1 hij
      rw [this, card_empty, Nat.cast_zero]
      exact mul_nonneg (div_nonneg (mul_nonneg zero_le_two hτ) (sq_nonneg b)) hP0
    set bp := (univ ×ˢ univ : Finset (W × W)).filter
      fun p => ¬(H.Adj p.1 p.2 ↔ f p.1 ≠ f p.2) with hbp
    have hbpc : (bp.card : ℝ) ≤ 2 * τ * (N : ℝ) ^ 2 := by
      refine le_trans (le_of_eq ?_) hsd
      rw [hbp, card_filter, sum_product, pr]
    set R := ∏ l ∈ (univ.erase i).erase j, ((Dg l).card : ℝ) with hR
    have h3 : ((bad (i, j)).card : ℝ) ≤ bp.card * R := by
      have h4 : bad (i, j) ⊆ bp.biUnion fun p =>
          Fintype.piFinset (Function.update (Function.update Dg i {p.1}) j {p.2}) := by
        intro w hw
        obtain ⟨hwT, -, hn⟩ := mem_filter.1 hw
        have hwD := Fintype.mem_piFinset.1 hwT
        have hf : f (w i) ≠ f (w j) := by
          have hi := hD i (hwD i)
          have hj := hD j (hwD j)
          rw [(mem_filter.1 hi).2, (mem_filter.1 hj).2]
          exact hij
        refine mem_biUnion.2 ⟨(w i, w j), mem_filter.2 ⟨mem_product.2
          ⟨mem_univ _, mem_univ _⟩, fun h => hn (h.2 hf)⟩, Fintype.mem_piFinset.2 fun l => ?_⟩
        by_cases h1 : l = j
        · subst h1; simp
        rw [Function.update_of_ne h1]
        by_cases h2 : l = i
        · subst h2; simp
        rw [Function.update_of_ne h2]; exact hwD l
      have h5 : ∀ p ∈ bp,
          ((Fintype.piFinset (Function.update (Function.update Dg i {p.1}) j {p.2})).card : ℝ)
            = R := by
        intro p _
        rw [Fintype.card_piFinset, Nat.cast_prod, ← mul_prod_erase univ _ (mem_univ i),
          ← mul_prod_erase (univ.erase i) _ (mem_erase.2 ⟨Ne.symm hij, mem_univ j⟩)]
        rw [Function.update_of_ne hij, Function.update_self, Function.update_self,
          card_singleton, card_singleton, Nat.cast_one, one_mul, one_mul, hR]
        refine prod_congr rfl fun l hl => ?_
        rw [mem_erase, mem_erase] at hl
        rw [Function.update_of_ne hl.1, Function.update_of_ne hl.2.1]
      have h6 := (Nat.cast_le (α := ℝ)).2 ((card_le_card h4).trans card_biUnion_le)
      rw [Nat.cast_sum, sum_congr rfl h5, sum_const, nsmul_eq_mul] at h6
      exact h6
    have hPR : P = (Dg i).card * ((Dg j).card * R) := by
      rw [hP, ← mul_prod_erase univ _ (mem_univ i),
        ← mul_prod_erase (univ.erase i) _ (mem_erase.2 ⟨Ne.symm hij, mem_univ j⟩)]
    have hR0 : 0 ≤ R := prod_nonneg fun _ _ => Nat.cast_nonneg _
    have h7 : (b * N) ^ 2 ≤ ((Dg i).card : ℝ) * (Dg j).card := by
      rw [sq]
      exact mul_le_mul (hDgc i) (hDgc j) (by positivity) (by positivity)
    refine h3.trans ((mul_le_mul_of_nonneg_right hbpc hR0).trans ?_)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), hPR]
    have h8 := mul_le_mul_of_nonneg_right h7 (mul_nonneg hR0 (mul_nonneg zero_le_two hτ))
    rw [mul_pow] at h8
    linarith only [h8]
  have h3 : (T.card : ℝ) ≤ (tup H Dg).card + q ^ 2 * (2 * τ / b ^ 2 * P) := by
    have h4 := (Nat.cast_le (α := ℝ)).2 ((card_le_card h1).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)))
    rw [Nat.cast_add, Nat.cast_sum] at h4
    have h5 := sum_le_card_nsmul univ (fun p => ((bad p).card : ℝ)) _ fun p _ => h2 p
    rw [nsmul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
      ← sq] at h5
    linarith only [h4, h5]
  have h5 := mul_le_mul_of_nonneg_right h4 hP0
  have h6 : b ^ q * (N : ℝ) ^ q ≤ P := by rwa [← mul_pow]
  linarith only [h3, h5, h6, hTc]

open scoped Classical in
/-- `v` vertices among `M₆` with large neighbourhoods in every part have a large common
neighbourhood in every part. -/
lemma common_nbhd {q v : ℕ} {c3 : ℝ} (H : SimpleGraph W) (f : W → Fin q) (hv1 : 1 ≤ v)
    (hc3 : 0 < c3) (hc31 : c3 ≤ 1) (hpart0 : ∀ j : Fin q, (0 : ℝ) < (part f j).card)
    (Z1 : Finset W) (hZ1c : Z1.card = m6 v q c3)
    (hnb : ∀ z ∈ Z1, ∀ j, c3 * (part f j).card ≤ (nb H f z j).card) :
    ∃ Z2 ⊆ Z1, Z2.card = v ∧ cuniv v q c3 * ∏ j : Fin q, ((part f j).card : ℝ)
      ≤ ∏ j : Fin q, (((part f j).filter fun x => ∀ z ∈ Z2, H.Adj z x).card : ℝ) := by
  classical
  set c := cuniv v q c3 with hc
  set T := Fintype.piFinset fun j : Fin q => part f j with hT
  set P : ℝ := ∏ j : Fin q, ((part f j).card : ℝ) with hP
  have hTc : (T.card : ℝ) = P := by
    rw [hT, Fintype.card_piFinset, Nat.cast_prod]
  have hP0 : 0 < P := prod_pos fun j _ => hpart0 j
  set dw : (Fin q → W) → Finset W := fun w => Z1.filter fun z => ∀ j, H.Adj z (w j) with hdw
  have hsum : (m6 v q c3 : ℝ) * (c3 ^ q * P) ≤ ∑ w ∈ T, ((dw w).card : ℝ) := by
    have h1 : ∑ w ∈ T, (dw w).card = ∑ z ∈ Z1, (T.filter fun w => ∀ j, H.Adj z (w j)).card := by
      simp only [hdw, card_filter]
      exact sum_comm
    have h2 : ∀ z ∈ Z1, c3 ^ q * P ≤ ((T.filter fun w => ∀ j, H.Adj z (w j)).card : ℝ) := by
      intro z hz
      have h3 : T.filter (fun w => ∀ j, H.Adj z (w j))
          = Fintype.piFinset fun j => nb H f z j := by
        ext w
        simp only [hT, mem_filter, Fintype.mem_piFinset, nb, part, mem_univ, true_and]
        exact ⟨fun h j => ⟨h.1 j, h.2 j⟩, fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩⟩
      rw [h3, Fintype.card_piFinset, Nat.cast_prod, hP]
      have h4 := hnb z hz
      calc c3 ^ q * ∏ j : Fin q, ((part f j).card : ℝ)
          = ∏ j : Fin q, c3 * ((part f j).card : ℝ) := by
            rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
        _ ≤ _ := prod_le_prod₀ (fun j _ => by positivity) fun j _ => h4 j
    have h5 := card_nsmul_le_sum Z1 _ _ h2
    rw [nsmul_eq_mul, hZ1c, ← Nat.cast_sum, ← h1, Nat.cast_sum] at h5
    exact h5
  set Y := T.filter fun w => c3 ^ q * m6 v q c3 / 2 ≤ ((dw w).card : ℝ) with hY
  have hM6 : (0 : ℝ) < m6 v q c3 := by
    exact_mod_cast lt_of_lt_of_le hv1 (v_le_m6 hc3 hc31)
  have hYc : c3 ^ q / 2 * P ≤ (Y.card : ℝ) := by
    have h1 : ∑ w ∈ T, ((dw w).card : ℝ)
        ≤ Y.card * m6 v q c3 + P * (c3 ^ q * m6 v q c3 / 2) := by
      rw [← sum_filter_add_sum_filter_not T
        (fun w => c3 ^ q * m6 v q c3 / 2 ≤ ((dw w).card : ℝ)), ← hY]
      refine add_le_add ?_ ?_
      · rw [← nsmul_eq_mul]
        refine sum_le_card_nsmul _ _ _ fun w _ => ?_
        exact_mod_cast (card_filter_le _ _).trans hZ1c.le
      · refine (sum_le_card_nsmul _ _ (c3 ^ q * m6 v q c3 / 2) fun w hw =>
          (not_le.1 (mem_filter.1 hw).2).le).trans ?_
        rw [nsmul_eq_mul, ← hTc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _)
          (by positivity)
    refine le_of_mul_le_mul_right ?_ hM6
    linarith only [h1, hsum]
  have hYv : ∀ w ∈ Y, v ≤ (dw w).card := by
    intro w hw
    have h1 := (mem_filter.1 hw).2
    have h2 : 4 * (v : ℝ) / c3 ^ q ≤ m6 v q c3 := Nat.le_ceil _
    rw [div_le_iff₀ (by positivity)] at h2
    have h3 : (v : ℝ) ≤ (dw w).card := by
      have : (0 : ℝ) ≤ v := by positivity
      linarith only [h1, h2, this]
    exact_mod_cast h3
  have hch : ∀ w ∈ Y, ∃ S ∈ Z1.powersetCard v, S ⊆ dw w := by
    intro w hw
    obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq (hYv w hw)
    exact ⟨S, mem_powersetCard.2 ⟨hS.trans (filter_subset _ _), hSc⟩, hS⟩
  have hMv : (0 : ℝ) < (m6 v q c3).choose v := by
    exact_mod_cast Nat.choose_pos (v_le_m6 hc3 hc31)
  obtain ⟨Z2, hZ2, hZ2Y⟩ : ∃ Z2 ∈ Z1.powersetCard v,
      c * P ≤ ((Y.filter fun w => Z2 ⊆ dw w).card : ℝ) := by
    have h1 : Y ⊆ (Z1.powersetCard v).biUnion fun S => Y.filter fun w => S ⊆ dw w := by
      intro w hw
      obtain ⟨S, hS, hSw⟩ := hch w hw
      exact mem_biUnion.2 ⟨S, hS, mem_filter.2 ⟨hw, hSw⟩⟩
    have h2 := (Nat.cast_le (α := ℝ)).2 ((card_le_card h1).trans card_biUnion_le)
    rw [Nat.cast_sum] at h2
    have hne : (Z1.powersetCard v).Nonempty :=
      powersetCard_nonempty.2 (hZ1c ▸ v_le_m6 hc3 hc31)
    refine exists_le_of_sum_le hne (le_trans ?_ h2)
    rw [sum_const, card_powersetCard, hZ1c, nsmul_eq_mul]
    refine le_trans (le_of_eq ?_) hYc
    rw [hc, cuniv]
    field_simp
  rw [mem_powersetCard] at hZ2
  refine ⟨Z2, hZ2.1, hZ2.2, hZ2Y.trans ?_⟩
  have h1 : (Y.filter fun w => Z2 ⊆ dw w)
      ⊆ Fintype.piFinset fun j => (part f j).filter fun x => ∀ z ∈ Z2, H.Adj z x := by
    intro w hw
    obtain ⟨hwY, hwZ⟩ := mem_filter.1 hw
    have hwT := Fintype.mem_piFinset.1 (mem_filter.1 hwY).1
    exact Fintype.mem_piFinset.2 fun j => mem_filter.2
      ⟨hwT j, fun z hz => (mem_filter.1 (hwZ hz)).2 j⟩
  have h2 := (Nat.cast_le (α := ℝ)).2 (card_le_card h1)
  rwa [Fintype.card_piFinset, Nat.cast_prod] at h2

set_option maxHeartbeats 600000 in
-- a long counting argument
open scoped Classical in
/-- **Lemma 6** (exceptional vertices). -/
theorem lemma6 (hr : 3 ≤ r) (hk : r < k) {U : Finset V} (hU : G.IsIndepSet U) (hUne : U.Nonempty)
    (col : V → Fin (k - 1)) (hcol : ProperOff G U col) {K : ℕ}
    (hK : Fintype.card V + G.edgeFinset.card ≤ K) {τ c3 : ℝ} (hτ : 0 < τ)
    (hc3 : 0 < c3) (hc31 : c3 ≤ 1) (hτ1 : τ ≤ 1 / (2 * (k - 2 : ℕ)))
    (hτc : τ ≤ cuniv (Fintype.card V) (k - 2) c3 ^ 2 / (64 * ((k - 2 : ℕ) : ℝ) ^ 4))
    (hs : 2 * (U.card : ℝ) ≤ bet r k * s) (hsK : 6 * (K : ℝ) ≤ bet r k * s)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (W : Type) [Fintype W] [DecidableEq W],
      Fintype.card W = N → ∀ L : Fin s → Finset (Finset W), Clean G r k L →
      ∀ f : W → Fin (k - 2),
        (∀ i, |((part f i).card : ℝ) - N / (k - 2 : ℕ)| ≤ τ * N) →
        (pr univ univ (fun x y => ¬((Γ r L (vexp G r) K).Adj x y ↔ f x ≠ f y)) : ℝ)
          ≤ 2 * τ * (N : ℝ) ^ 2 →
        ((univ.filter fun a => bet r k * cuniv (Fintype.card V) (k - 2) c3
              / (12 * U.card * (k - 2 : ℕ)) * (N.choose (r - 1) : ℝ)
            < ((E2 r L K \ L a).card : ℝ)).card : ℝ) ≤ bet r k / 25 * s →
        ((Bset r L (vexp G r) K τ).card : ℝ)
            ≤ 2 * (r - 1).factorial * (s * ((r - 3 : ℕ) * vexp G r)) / τ ∧
          (Zset r L (vexp G r) K τ c3 f).card
            < s.choose U.card * m6 (Fintype.card V) (k - 2) c3 ∧
          ((Bset r L (vexp G r) K τ ∪ Zset r L (vexp G r) K τ c3 f).card : ℝ) ≤ ε * N := by
  have hβ := bet_pos hr hk
  have hβ1 := bet_le_one hr hk
  set β := bet r k with hβd
  obtain ⟨q, hq⟩ : ∃ q, q = k - 2 := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by omega
  have hkq : k - 1 = q + 1 := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq1
  rw [← hq] at hτ1 hτc ⊢
  set u := U.card with hu
  have hu1 : 1 ≤ u := hUne.card_pos
  have huR : (0 : ℝ) < u := by exact_mod_cast hu1
  set v := Fintype.card V with hv
  have hv1 : 1 ≤ v := by
    obtain ⟨x, -⟩ := hUne
    exact Fintype.card_pos_iff.2 ⟨x⟩
  set c := cuniv v q c3 with hc
  have hc0 : 0 < c := cuniv_pos hc3 hc31
  have hc1 : c ≤ 1 := cuniv_le_one hc3 hc31
  set ε1 : ℝ := β * c / (12 * u * q) with hε1
  have hε10 : 0 < ε1 := by positivity
  set M := vexp G r with hM
  have hηbox : 0 < (c / (4 * q)) ^ q / 2 := by positivity
  obtain ⟨N0, herd⟩ := erdos_box v q _ hηbox
  have hfac : (0 : ℝ) < (r - 2).factorial := by exact_mod_cast (r - 2).factorial_pos
  set Bnd : ℝ := 2 * (r - 1).factorial * (s * ((r - 3 : ℕ) * M)) / τ
    + s.choose u * m6 v q c3 with hBnd
  filter_upwards [eventually_ge_atTop N0, eventually_ge_atTop 1,
    eventually_le_choose_pred (r - 2) (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_mul_le_pow (12 * (r - 2).factorial * ((r - 2 : ℕ) * M + 1) / β) (r - 3),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (Bnd / ε),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (12 * q * v / c)]
    with N hNN0 hN1 hcho hsmall hbig hbig2
  intro W _ _ hW L hL f hbal hsd hbad
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN1
  set C' : ℝ := ((N - 1).choose (r - 2) : ℝ) with hC'
  set H := Γ r L M K with hH
  have hC'l : (N : ℝ) ^ (r - 2) ≤ 2 * (r - 2).factorial * C' := by
    rw [div_le_iff₀ hfac] at hcho
    linarith only [hcho]
  have hC'0 : 0 < C' := by
    have : (0 : ℝ) < (N : ℝ) ^ (r - 2) := by positivity
    exact pos_of_mul_pos_right (this.trans_le hC'l) (by positivity)
  have hsm : ((r - 2 : ℕ) * M * (N : ℝ) ^ (r - 3)) < β / 6 * C' := by
    rw [show r - 3 + 1 = r - 2 by omega] at hsmall
    have h1 := hsmall.trans hC'l
    rw [div_mul_eq_mul_div, div_le_iff₀ hβ] at h1
    have h2 : (0 : ℝ) < (N : ℝ) ^ (r - 3) := by positivity
    refine lt_of_mul_lt_mul_left ?_ (show (0 : ℝ) ≤ 12 * (r - 2).factorial by positivity)
    have h3 := mul_pos hfac h2
    linarith only [h1, h3]
  have hsupp : ∀ a z, β / 6 * C' ≤ (dv L a z : ℝ) → z ∈ supp r L M a := by
    intro a z h
    refine mem_supp_of_lt_dv hr hL.uniform ?_
    rw [hW]
    exact_mod_cast hsm.trans_le h
  -- the set `B`
  set B := Bset r L M K τ with hB
  have hBc : (B.card : ℝ) ≤ 2 * (r - 1).factorial * (s * ((r - 3 : ℕ) * M)) / τ := by
    set F := E2 r L K \ E2' r L M K with hF
    have h1 := sum_card_filter_mem B F (r - 1) fun e he =>
      (mem_powersetCard.1 (mem_filter.1 (mem_sdiff.1 he).1).1).2
    have h2 : (B.card : ℝ) * (τ * C') ≤ ((∑ x ∈ B, (F.filter fun e => x ∈ e).card : ℕ) : ℝ) := by
      rw [Nat.cast_sum, ← nsmul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun x hx => ?_
      have := (mem_filter.1 hx).2
      rwa [hW] at this
    have h3 := lemma3_shadow (r := r) (L := L) hr hL.uniform M K
    rw [hW, ← hF] at h3
    have h4 := (Nat.cast_le (α := ℝ)).2 (h1.trans (Nat.mul_le_mul_left _ h3))
    push_cast only [Nat.cast_mul] at h4
    rw [Nat.cast_pow] at h4
    have h5 : ((r - 1).factorial : ℝ) = (r - 1 : ℕ) * (r - 2).factorial := by
      rw [show r - 1 = r - 2 + 1 by omega, Nat.factorial_succ]
      push_cast; ring
    rw [le_div_iff₀ hτ, h5]
    refine le_of_mul_le_mul_right ?_ hC'0
    have h6 := h2.trans h4
    have h7 := mul_le_mul_of_nonneg_left hC'l
      (show (0 : ℝ) ≤ (r - 1 : ℕ) * (s * (r - 3 : ℕ) * M) by positivity)
    linarith only [h6, h7]
  -- the set `Z`
  set Z := Zset r L M K τ c3 f with hZ
  have hZc : Z.card < s.choose u * m6 v q c3 := by
    by_contra hcon
    rw [not_lt] at hcon
    -- each vertex of `Z` has many indices of large degree which miss few members of `E₂*`
    set Bad := univ.filter fun a => ε1 * (N.choose (r - 1) : ℝ) < ((E2 r L K \ L a).card : ℝ)
      with hBad
    have hA : ∀ z, ∃ A ∈ (univ : Finset (Fin s)).powersetCard u,
        ∀ a ∈ A, β / 4 * C' ≤ (dv L a z : ℝ) ∧ a ∉ Bad := by
      intro z
      set N1 := univ.filter fun a => β / 4 * C' ≤ (dv L a z : ℝ) with hN1d
      have h1 : 3 / 4 * β * s ≤ (N1.card : ℝ) := by
        have h2 := hL.degree z
        rw [hW, ← hC', wd_eq hL.uniform] at h2
        push_cast at h2
        rw [← sum_filter_add_sum_filter_not univ
          (fun a => β / 4 * C' ≤ (dv L a z : ℝ)), ← hN1d] at h2
        have h3 : ∑ a ∈ N1, (dv L a z : ℝ) ≤ N1.card * C' := by
          rw [← nsmul_eq_mul]
          refine sum_le_card_nsmul _ _ _ fun a _ => ?_
          have := dv_le hL.uniform a z
          rw [hW] at this
          rw [hC']; exact_mod_cast this
        have h4 : ∑ a ∈ univ.filter (fun a => ¬β / 4 * C' ≤ (dv L a z : ℝ)), (dv L a z : ℝ)
            ≤ s * (β / 4 * C') := by
          refine (sum_le_card_nsmul _ _ (β / 4 * C') fun a ha =>
            (not_le.1 (mem_filter.1 ha).2).le).trans ?_
          rw [nsmul_eq_mul]
          have h5 : (univ.filter fun a => ¬β / 4 * C' ≤ (dv L a z : ℝ)).card ≤ s :=
            (card_le_univ _).trans_eq (Fintype.card_fin s)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast h5) (by positivity)
        refine le_of_mul_le_mul_right ?_ hC'0
        linarith only [h2, h3, h4]
      have h5 : u ≤ (N1 \ Bad).card := by
        have h6 := card_le_card_sdiff_add_card (s := N1) (t := Bad)
        have h7 := (Nat.cast_le (α := ℝ)).2 h6
        push_cast at h7
        have h8 : (u : ℝ) ≤ ((N1 \ Bad).card : ℝ) := by
          have : (0 : ℝ) ≤ β * s := by positivity
          linarith only [h1, h7, hbad, hs, this]
        exact_mod_cast h8
      obtain ⟨A, hAs, hAc⟩ := exists_subset_card_eq h5
      refine ⟨A, mem_powersetCard.2 ⟨subset_univ _, hAc⟩, fun a ha => ?_⟩
      have := mem_sdiff.1 (hAs ha)
      exact ⟨(mem_filter.1 this.1).2, this.2⟩
    choose Af hAf hAfa using hA
    obtain ⟨AU, hAU, hfib⟩ : ∃ AU ∈ (univ : Finset (Fin s)).powersetCard u,
        m6 v q c3 ≤ (Z.filter fun z => Af z = AU).card := by
      have hne : ((univ : Finset (Fin s)).powersetCard u).Nonempty := by
        refine powersetCard_nonempty.2 ?_
        rw [card_univ, Fintype.card_fin]
        have h1 : (u : ℝ) ≤ s := by
          have h2 := mul_le_mul_of_nonneg_right hβ1 (show (0 : ℝ) ≤ s by positivity)
          linarith only [hs, h2, huR]
        exact_mod_cast h1
      refine exists_le_card_fiber_of_mul_le_card_of_maps_to (fun z _ => hAf z) hne ?_
      rwa [card_powersetCard, card_univ, Fintype.card_fin]
    obtain ⟨Z1, hZ1, hZ1c⟩ := exists_subset_card_eq hfib
    have hZ1Z : ∀ z ∈ Z1, z ∈ Z ∧ Af z = AU := fun z hz => mem_filter.1 (hZ1 hz)
    have hAUc : AU.card = u := (mem_powersetCard.1 hAU).2
    have hAUne : AU.Nonempty := card_pos.1 (by omega)
    have hpart : ∀ j : Fin q, (N : ℝ) / (2 * q) ≤ (part f j).card :=
      card_part_ge hq1 hτ1 hbal
    have hpart0 : ∀ j : Fin q, (0 : ℝ) < (part f j).card := fun j =>
      lt_of_lt_of_le (by positivity) (hpart j)
    -- a common set `Z''` of `v` vertices with large common neighbourhoods
    obtain ⟨Z2, hZ2, hZ2c, hD⟩ := common_nbhd H f hv1 hc3 hc31 hpart0 Z1 hZ1c
      fun z hz => (mem_filter.1 (hZ1Z z hz).1).2.2
    rw [← hc] at hD
    set D : Fin q → Finset W := fun j => (part f j).filter fun x => ∀ z ∈ Z2, H.Adj z x with hDd
    have hDc : ∀ j, c * ((part f j).card : ℝ) ≤ (D j).card := by
      intro j
      have h1 : ∏ i ∈ univ.erase j, ((D i).card : ℝ) ≤ ∏ i ∈ univ.erase j, ((part f i).card : ℝ) :=
        prod_le_prod₀ (fun _ _ => by positivity) fun i _ => by exact_mod_cast card_filter_le _ _
      have h2 : 0 < ∏ i ∈ univ.erase j, ((part f i).card : ℝ) := prod_pos fun i _ => hpart0 i
      rw [← mul_prod_erase univ _ (mem_univ j),
        ← mul_prod_erase univ (fun i => ((D i).card : ℝ)) (mem_univ j)] at hD
      have h3 := hD.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
      refine le_of_mul_le_mul_right ?_ h2
      linarith only [h3]
    -- the common active support
    set S := univ.filter fun x => ∀ a ∈ AU, x ∈ supp r L M a with hS
    have hnot : ((univ \ S).card : ℝ) ≤ 2 * u * ε1 * N / β := by
      have h1 : ∀ a ∈ AU, ((univ \ supp r L M a).card : ℝ) ≤ 2 * ε1 * N / β := by
        intro a ha
        have haB : ((E2 r L K \ L a).card : ℝ) ≤ ε1 * (N.choose (r - 1) : ℝ) := by
          obtain ⟨z, hz⟩ : Z2.Nonempty := card_pos.1 (by omega)
          have h := (hZ1Z z (hZ2 hz)).2
          have := (hAfa z a (h ▸ ha)).2
          rw [hBad, mem_filter, not_and, not_lt] at this
          exact this (mem_univ _)
        set Fa := E2 r L K \ L a with hFa
        have h2 := sum_card_filter_mem (univ \ supp r L M a) Fa (r - 1) fun e he =>
          (mem_powersetCard.1 (mem_filter.1 (mem_sdiff.1 he).1).1).2
        have h3 : ∀ x ∈ univ \ supp r L M a,
            β / 2 * C' ≤ ((Fa.filter fun e => x ∈ e).card : ℝ) := by
          intro x hx
          have hxs := (mem_sdiff.1 hx).2
          have h4 : (dv L a x : ℝ) ≤ β / 6 * C' := by
            have h5 := dv_le_of_notMem_supp hr hL.uniform hxs
            rw [hW] at h5
            have h6 := (Nat.cast_le (α := ℝ)).2 h5
            push_cast at h6
            exact h6.trans hsm.le
          have h7 := hL.degree x
          rw [hW, ← hC'] at h7
          have h8 := (Nat.cast_le (α := ℝ)).2 (wd_le (r := r) (L := L) K x)
          rw [hW] at h8
          push_cast at h8
          rw [← hC'] at h8
          have h9 : ((E2 r L K).filter fun e => x ∈ e).card
              ≤ (Fa.filter fun e => x ∈ e).card + dv L a x := by
            refine (card_le_card fun e he => ?_).trans (card_union_le _ _)
            rw [mem_filter] at he
            rw [mem_union, mem_filter, mem_filter, hFa, mem_sdiff]
            tauto
          have h10 := (Nat.cast_le (α := ℝ)).2 h9
          push_cast at h10
          have hsR : (0 : ℝ) < s := by
            have : (0 : ℝ) < β * s := lt_of_lt_of_le (by positivity) hs
            exact pos_of_mul_pos_right this hβ.le
          refine le_of_mul_le_mul_left ?_ hsR
          have h11 := mul_le_mul_of_nonneg_left h10 hsR.le
          have h12 := mul_le_mul_of_nonneg_left h4 hsR.le
          have h13 := mul_le_mul_of_nonneg_right hsK hC'0.le
          linarith only [h7, h8, h11, h12, h13]
        have h4 := card_nsmul_le_sum _ (fun x => ((Fa.filter fun e => x ∈ e).card : ℝ)) _ h3
        rw [nsmul_eq_mul, ← Nat.cast_sum] at h4
        have h5 := h4.trans ((Nat.cast_le (α := ℝ)).2 h2)
        push_cast only [Nat.cast_mul] at h5
        have h6 : ((r - 1 : ℕ) : ℝ) * (N.choose (r - 1) : ℝ) = N * C' := by
          have := Nat.add_one_mul_choose_eq (N - 1) (r - 2)
          rw [show N - 1 + 1 = N by omega, show r - 2 + 1 = r - 1 by omega] at this
          rw [hC', mul_comm]
          exact_mod_cast this.symm
        have h7 := mul_le_mul_of_nonneg_left haB (show (0 : ℝ) ≤ (r - 1 : ℕ) by positivity)
        rw [le_div_iff₀ hβ]
        refine le_of_mul_le_mul_right ?_ hC'0
        have h8 : ((r - 1 : ℕ) : ℝ) * (ε1 * (N.choose (r - 1) : ℝ)) = ε1 * (N * C') := by
          rw [← h6]; ring
        linarith only [h5, h7, h8]
      have h2 : univ \ S ⊆ AU.biUnion fun a => univ \ supp r L M a := by
        intro x hx
        rw [mem_sdiff, hS, mem_filter, not_and] at hx
        have := hx.2 hx.1
        push Not at this
        obtain ⟨a, ha, hn⟩ := this
        exact mem_biUnion.2 ⟨a, ha, mem_sdiff.2 ⟨mem_univ _, hn⟩⟩
      have h3 := (Nat.cast_le (α := ℝ)).2 ((card_le_card h2).trans card_biUnion_le)
      rw [Nat.cast_sum] at h3
      have h4 := sum_le_card_nsmul AU (fun a => ((univ \ supp r L M a).card : ℝ)) _ h1
      rw [nsmul_eq_mul, hAUc] at h4
      exact h3.trans (h4.trans (le_of_eq (by ring)))
    set Dg : Fin q → Finset W := fun j => (D j ∩ S) \ Z2 with hDg
    have hDgc : ∀ j, c / (4 * q) * N ≤ (Dg j).card := by
      intro j
      have h1 : (D j).card ≤ (Dg j).card + (univ \ S).card + Z2.card := by
        have : D j ⊆ Dg j ∪ (univ \ S) ∪ Z2 := by
          intro x hx
          simp only [hDg, mem_union, mem_sdiff, mem_inter, mem_univ, true_and]
          tauto
        exact (card_le_card this).trans ((card_union_le _ _).trans
          (Nat.add_le_add_right (card_union_le _ _) _))
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2
      have h3 : c / (2 * q) * N ≤ (D j).card := by
        refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (hpart j) hc0.le).trans (hDc j))
        ring
      have h4 : 2 * u * ε1 * N / β = c / (6 * q) * N := by
        rw [hε1]; field_simp; ring
      have h5 : (Z2.card : ℝ) ≤ c / (12 * q) * N := by
        rw [hZ2c, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        rw [div_le_iff₀ hc0] at hbig2
        linarith only [hbig2]
      have h6 : c / (2 * q) * N = c / (4 * q) * N + c / (6 * q) * N + c / (12 * q) * N := by
        ring
      linarith only [h2, h3, h4, h5, h6, hnot]
    -- tuples of pairwise adjacent vertices
    have htup : (c / (4 * q)) ^ q / 2 * (Fintype.card W : ℝ) ^ q
        ≤ ((tup H Dg).card : ℝ) := by
      rw [hW]
      refine many_tuples H f hsd hτ.le (by positivity) Dg (fun j x hx => ?_) hDgc ?_
      · exact (mem_filter.1 (mem_inter.1 (mem_sdiff.1 hx).1).1).1
      · have h5 := hτc
        rw [le_div_iff₀ (by positivity)] at h5
        have e : (q : ℝ) ^ 2 * (2 * τ / (c / (4 * q)) ^ 2) = 32 * τ * q ^ 4 / c ^ 2 := by
          field_simp; ring
        rw [e, div_le_iff₀ (by positivity)]
        linarith only [h5]
    obtain ⟨Wb, hWb, hWbE⟩ := herd W (by omega) _ htup
    have hne : ∀ j, (Wb j).Nonempty := fun j => card_pos.1 (by rw [hWb j]; omega)
    choose b0 hb0 using hne
    have hmemb : ∀ i, ∀ x ∈ Wb i, x ∈ Dg i := by
      intro i x hx
      have h := hWbE (Function.update b0 i x) fun l => by
        by_cases h1 : l = i
        · subst h1; simpa using hx
        rw [Function.update_of_ne h1]; exact hb0 l
      have := (mem_tup.1 h).1 i
      rwa [Function.update_self] at this
    have hpair : ∀ i j, i ≠ j → ∀ x ∈ Wb i, ∀ y ∈ Wb j, H.Adj x y := by
      intro i j hij x hx y hy
      have h := hWbE (Function.update (Function.update b0 i x) j y) fun l => by
        by_cases h1 : l = j
        · subst h1; simpa using hy
        rw [Function.update_of_ne h1]
        by_cases h2 : l = i
        · subst h2; simpa using hx
        rw [Function.update_of_ne h2]; exact hb0 l
      have := (mem_tup.1 h).2 i j hij
      rwa [Function.update_of_ne hij, Function.update_self, Function.update_self] at this
    -- the forbidden blow-up
    have hZ2S : ∀ z ∈ Z2, ∀ a ∈ AU, z ∈ supp r L M a := by
      intro z hz a ha
      refine hsupp a z (le_trans ?_ (hAfa z a ((hZ1Z z (hZ2 hz)).2 ▸ ha)).1)
      exact mul_le_mul_of_nonneg_right (by linarith only [hβ]) hC'0.le
    have hZW : ∀ z ∈ Z2, ∀ j, ∀ x ∈ Wb j, H.Adj z x := by
      intro z hz j x hx
      have := (mem_inter.1 (mem_sdiff.1 (hmemb j x hx)).1).1
      exact (mem_filter.1 this).2 z hz
    let Wp : Fin (k - 1) → Finset W := fun i => (Fin.cons Z2 Wb : Fin (q + 1) → Finset W)
      (finCongr hkq i)
    have hWpc : ∀ i, (Wp i).card = v := by
      intro i
      simp only [Wp]
      induction finCongr hkq i using Fin.cases with
      | zero => simpa using hZ2c
      | succ j => simpa using hWb j
    have hWpS : ∀ i, ∀ x ∈ Wp i, ∀ a ∈ AU, x ∈ supp r L M a := by
      intro i
      simp only [Wp]
      induction finCongr hkq i using Fin.cases with
      | zero => simpa using hZ2S
      | succ j =>
        intro x hx
        rw [Fin.cons_succ] at hx
        have := (mem_inter.1 (mem_sdiff.1 (hmemb j x hx)).1).2
        exact (mem_filter.1 this).2
    have hWpadj : ∀ i j, i ≠ j → ∀ x ∈ Wp i, ∀ y ∈ Wp j, H.Adj x y := by
      intro i j hij
      have hij' : finCongr hkq i ≠ finCongr hkq j := fun h => hij ((finCongr hkq).injective h)
      simp only [Wp]
      revert hij'
      induction finCongr hkq i using Fin.cases with
      | zero =>
        induction finCongr hkq j using Fin.cases with
        | zero => exact fun h => absurd rfl h
        | succ b =>
          intro _ x hx y hy
          rw [Fin.cons_zero] at hx
          rw [Fin.cons_succ] at hy
          exact hZW x hx b y hy
      | succ a =>
        induction finCongr hkq j using Fin.cases with
        | zero =>
          intro _ x hx y hy
          rw [Fin.cons_succ] at hx
          rw [Fin.cons_zero] at hy
          exact (hZW y hy a x hx).symm
        | succ b =>
          intro h x hx y hy
          rw [Fin.cons_succ] at hx hy
          exact hpair a b (fun e => h (e ▸ rfl)) x hx y hy
    exact lemma4 (W := W) (L := L) hr hU col hcol hL.free hK AU hAUc Wp hWpc hWpS hWpadj hUne
  refine ⟨hBc, hZc, ?_⟩
  have hfin : ((B ∪ Z).card : ℝ) ≤ Bnd := by
    have h1 := (Nat.cast_le (α := ℝ)).2 (card_union_le B Z)
    have h2 := (Nat.cast_le (α := ℝ)).2 hZc.le
    push_cast at h1 h2
    rw [hBnd]
    linarith only [h1, h2, hBc]
  rw [div_le_iff₀ hε] at hbig
  linarith only [hfin, hbig]

/-- Sum of the products over all `d`-subsets of the coordinates (the elementary symmetric
polynomial). -/
noncomputable def esym {q : ℕ} (d : ℕ) (x : Fin q → ℝ) : ℝ :=
  ∑ J ∈ (univ : Finset (Fin q)).powersetCard d, ∏ j ∈ J, x j

lemma esym_le_choose {q d : ℕ} {x : Fin q → ℝ} (h0 : ∀ j, 0 ≤ x j) (h1 : ∀ j, x j ≤ 1) :
    esym d x ≤ q.choose d := by
  have := sum_le_card_nsmul ((univ : Finset (Fin q)).powersetCard d)
    (fun J => ∏ j ∈ J, x j) 1 fun J _ => prod_le_one₀ (fun j _ => h0 j) fun j _ => h1 j
  simpa [esym] using this

/-- If one coordinate is small then `e_d` is small, and every other coordinate which is far from
`1` makes it smaller. -/
lemma esym_le_of_small {q d : ℕ} {x : Fin q → ℝ} (h0 : ∀ j, 0 ≤ x j) (h1 : ∀ j, x j ≤ 1)
    (hd : 1 ≤ d) (hdq : d ≤ q - 1) {i j : Fin q} (hij : i ≠ j) :
    esym d x ≤ (q - 1).choose d + x i * (q - 1).choose (d - 1) - (1 - x j) := by
  set E := (univ : Finset (Fin q)).erase i with hE
  have hEc : E.card = q - 1 := by
    rw [hE, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hsplit : esym d x = (∑ J ∈ E.powersetCard d, ∏ l ∈ J, x l)
      + x i * ∑ J ∈ E.powersetCard (d - 1), ∏ l ∈ J, x l := by
    have h2 : insert i E = univ := insert_erase (mem_univ _)
    have hiE : i ∉ E := notMem_erase _ _
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rw [esym, ← h2, powersetCard_succ_insert hiE, sum_union, sum_image, mul_sum,
      show d' + 1 - 1 = d' by omega]
    · congr 1
      refine sum_congr rfl fun J hJ => ?_
      rw [prod_insert fun h => hiE ((mem_powersetCard.1 hJ).1 h)]
    · intro a ha b hb hab
      have ha' : i ∉ a := fun h => hiE ((mem_powersetCard.1 ha).1 h)
      have hb' : i ∉ b := fun h => hiE ((mem_powersetCard.1 hb).1 h)
      rw [← erase_insert ha', ← erase_insert hb', hab]
    · rw [disjoint_left]
      intro J hJ hJ'
      obtain ⟨K, -, rfl⟩ := mem_image.1 hJ'
      exact hiE ((mem_powersetCard.1 hJ).1 (mem_insert_self _ _))
  have hA : ∑ J ∈ E.powersetCard (d - 1), ∏ l ∈ J, x l ≤ (q - 1).choose (d - 1) := by
    have := sum_le_card_nsmul (E.powersetCard (d - 1)) (fun J => ∏ l ∈ J, x l) 1
      fun J _ => prod_le_one₀ (fun l _ => h0 l) fun l _ => h1 l
    simpa [hEc] using this
  have hB : ∑ J ∈ E.powersetCard d, ∏ l ∈ J, x l ≤ (q - 1).choose d - (1 - x j) := by
    have hjE : j ∈ E := mem_erase.2 ⟨hij.symm, mem_univ _⟩
    obtain ⟨J0, hjJ, hJE, hJc⟩ : ∃ J0, {j} ⊆ J0 ∧ J0 ⊆ E ∧ J0.card = d :=
      exists_subsuperset_card_eq (singleton_subset_iff.2 hjE) (by simpa using hd) (by omega)
    have hJ0 : J0 ∈ E.powersetCard d := mem_powersetCard.2 ⟨hJE, hJc⟩
    have h2 : ∏ l ∈ J0, x l ≤ x j := by
      have hj : j ∈ J0 := singleton_subset_iff.1 hjJ
      rw [← mul_prod_erase J0 x hj]
      exact mul_le_of_le_one_right (h0 j) (prod_le_one₀ (fun l _ => h0 l) fun l _ => h1 l)
    have h3 := sum_le_card_nsmul ((E.powersetCard d).erase J0) (fun J => ∏ l ∈ J, x l) 1
      fun J _ => prod_le_one₀ (fun l _ => h0 l) fun l _ => h1 l
    rw [card_erase_of_mem hJ0, card_powersetCard, hEc, nsmul_eq_mul, mul_one] at h3
    rw [← add_sum_erase _ _ hJ0]
    have h4 : 1 ≤ (q - 1).choose d := Nat.choose_pos hdq
    rw [Nat.cast_sub h4, Nat.cast_one] at h3
    linarith only [h2, h3]
  rw [hsplit]
  have := mul_le_mul_of_nonneg_left hA (h0 i)
  linarith only [hB, this]

open scoped Classical in
/-- The degree of `v` in `E₂*` is bounded through the densities of its neighbourhood. -/
lemma card_E2_containing_le {q : ℕ} {L : Fin s → Finset (Finset W)} (hr : 3 ≤ r) (hq : 1 ≤ q)
    {M K N : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (hW : Fintype.card W = N) (hN : 1 ≤ N) (v : W)
    (f : W → Fin q) (hbal : ∀ i, |((part f i).card : ℝ) - N / q| ≤ τ * N)
    (hsd : (pr univ univ (fun x y => ¬((Γ r L M K).Adj x y ↔ f x ≠ f y)) : ℝ)
      ≤ 2 * τ * (N : ℝ) ^ 2)
    (hv : v ∉ Bset r L M K τ) (x : Fin q → ℝ) (hx0 : ∀ j, 0 ≤ x j)
    (hx : ∀ j, ((nb (Γ r L M K) f v j).card : ℝ) = x j * (part f j).card) :
    (((E2 r L K).filter fun e => v ∈ e).card : ℝ)
      ≤ (esym (r - 2) x * (1 / q + τ) ^ (r - 2) + 2 * τ) * (N : ℝ) ^ (r - 2)
        + τ * (N - 1).choose (r - 2) := by
  set H := Γ r L M K with hH
  set F := (E2' r L M K).filter fun e => v ∈ e with hF
  set T := Fintype.piFinset fun j : Fin q => nb H f v j with hT
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  -- transversal and non-transversal members
  set F1 := F.filter fun e : Finset W => Set.InjOn f (e.erase v : Set W) with hF1
  set F2 := F.filter fun e : Finset W => ¬Set.InjOn f (e.erase v : Set W) with hF2
  have hFm : ∀ e ∈ F, v ∈ e ∧ e.card = r - 1 ∧ ∀ y ∈ e.erase v, H.Adj v y := by
    intro e he
    obtain ⟨he1, hve⟩ := mem_filter.1 he
    obtain ⟨he2, hcl⟩ := mem_filter.1 he1
    refine ⟨hve, (mem_powersetCard.1 (mem_filter.1 he2).1).2, fun y hy => ?_⟩
    rw [mem_erase] at hy
    exact hcl hve hy.2 hy.1.symm
  have h1 : (F1.card : ℝ) ≤ esym (r - 2) x * (1 / q + τ) ^ (r - 2) * (N : ℝ) ^ (r - 2) := by
    set D := univ.filter fun y => H.Adj v y with hD
    have h2 : F1.card ≤ ((D.powersetCard (r - 2)).filter fun e : Finset W =>
        Set.InjOn f (e : Set W)).card := by
      refine card_le_card_of_injOn (fun e => e.erase v) (fun e he => ?_) fun e he e' he' h => ?_
      · obtain ⟨heF, hi⟩ := mem_filter.1 (mem_coe.1 he)
        obtain ⟨hve, hec, hadj⟩ := hFm e heF
        refine mem_coe.2 (mem_filter.2 ⟨mem_powersetCard.2 ⟨fun y hy => ?_, ?_⟩, hi⟩)
        · exact mem_filter.2 ⟨mem_univ _, hadj y hy⟩
        · rw [card_erase_of_mem hve, hec]; omega
      · have hv1 := (hFm e (mem_filter.1 (mem_coe.1 he)).1).1
        have hv2 := (hFm e' (mem_filter.1 (mem_coe.1 he')).1).1
        rw [← insert_erase hv1, ← insert_erase hv2]
        exact congrArg _ h
    have h3 := (Nat.cast_le (α := ℝ)).2 (h2.trans (card_transversal_le D f (r - 2)))
    push_cast at h3
    refine h3.trans ?_
    rw [esym, sum_mul, sum_mul]
    refine sum_le_sum fun J hJ => ?_
    have hJc : J.card = r - 2 := (mem_powersetCard.1 hJ).2
    have h4 : ∀ j, (D.filter fun y => f y = j) = nb H f v j := by
      intro j
      ext y
      simp only [hD, nb, mem_filter, mem_univ, true_and]
      tauto
    have h5 : ∀ j, ((D.filter fun y => f y = j).card : ℝ) ≤ x j * ((1 / q + τ) * N) := by
      intro j
      rw [h4, hx]
      refine mul_le_mul_of_nonneg_left ?_ (hx0 j)
      have := (abs_le.1 (hbal j)).2
      have e : (1 / (q : ℝ) + τ) * N = N / q + τ * N := by ring
      linarith only [this, e]
    refine (prod_le_prod₀ (fun j _ => Nat.cast_nonneg _) fun j _ => h5 j).trans (le_of_eq ?_)
    rw [prod_mul_distrib, prod_const, hJc, mul_pow]
    ring
  have h2 : (F2.card : ℝ) ≤ 2 * τ * (N : ℝ) ^ (r - 2) := by
    set bp := (univ ×ˢ univ : Finset (W × W)).filter
      fun p => ¬(H.Adj p.1 p.2 ↔ f p.1 ≠ f p.2) with hbp
    have hbpc : (bp.card : ℝ) ≤ 2 * τ * (N : ℝ) ^ 2 := by
      refine le_trans (le_of_eq ?_) hsd
      rw [hbp, card_filter, sum_product, pr]
    set F3 := F2.image fun e => e.erase v with hF3
    have h3 : F2.card = F3.card := by
      refine (card_image_of_injOn fun e he e' he' h => ?_).symm
      have hv1 := (hFm e (mem_filter.1 (mem_coe.1 he)).1).1
      have hv2 := (hFm e' (mem_filter.1 (mem_coe.1 he')).1).1
      rw [← insert_erase hv1, ← insert_erase hv2]
      exact congrArg _ h
    rcases Nat.lt_or_ge r 4 with h4 | h4
    · have : F2 = ∅ := by
        refine filter_eq_empty_iff.2 fun e he => not_not.2 ?_
        obtain ⟨hve, hec, -⟩ := hFm e he
        intro a ha b hb _
        have h5 : (e.erase v).card ≤ 1 := by rw [card_erase_of_mem hve, hec]; omega
        exact card_le_one.1 h5 a ha b hb
      rw [this, card_empty, Nat.cast_zero]
      positivity
    have h4' : F3.card ≤ bp.card * N ^ (r - 2 - 2) := by
      rw [← hW]
      refine card_le_pairs F3 (r - 2) (fun e he => ?_) bp fun e he => ?_
      · obtain ⟨e', he', rfl⟩ := mem_image.1 he
        obtain ⟨hve, hec, -⟩ := hFm e' (mem_filter.1 he').1
        rw [card_erase_of_mem hve, hec]; omega
      obtain ⟨e', he', rfl⟩ := mem_image.1 he
      obtain ⟨heF, hni⟩ := mem_filter.1 he'
      rw [Set.InjOn] at hni
      push Not at hni
      obtain ⟨a, ha, b, hb, hfab, hab⟩ := hni
      have hcl := (mem_filter.1 (mem_filter.1 heF).1).2
      have h6 := hcl (mem_of_mem_erase ha) (mem_of_mem_erase hb) hab
      refine ⟨(a, b), mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_univ _⟩, ?_⟩, ha, hb, hab⟩
      exact fun h => h.1 h6 hfab
    have h5 := (Nat.cast_le (α := ℝ)).2 h4'
    push_cast at h5
    rw [h3]
    refine h5.trans ((mul_le_mul_of_nonneg_right hbpc (by positivity)).trans (le_of_eq ?_))
    rw [mul_assoc, ← pow_add, show 2 + (r - 2 - 2) = r - 2 by omega]
  have h3 : (((E2 r L K \ E2' r L M K).filter fun e => v ∈ e).card : ℝ)
      ≤ τ * (N - 1).choose (r - 2) := by
    have := hv
    rw [Bset, mem_filter, not_and, not_le] at this
    have := this (mem_univ _)
    rw [hW] at this
    exact this.le
  have h4 : ((E2 r L K).filter fun e => v ∈ e).card
      ≤ F1.card + F2.card + ((E2 r L K \ E2' r L M K).filter fun e => v ∈ e).card := by
    have h5 : (E2 r L K).filter (fun e => v ∈ e)
        ⊆ F1 ∪ F2 ∪ (E2 r L K \ E2' r L M K).filter fun e => v ∈ e := by
      intro e he
      rw [mem_filter] at he
      by_cases h : e ∈ E2' r L M K
      · have heF : e ∈ F := mem_filter.2 ⟨h, he.2⟩
        refine mem_union_left _ ?_
        by_cases hi : Set.InjOn f (e.erase v : Set W)
        · exact mem_union_left _ (mem_filter.2 ⟨heF, hi⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨heF, hi⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_sdiff.2 ⟨he.1, h⟩, he.2⟩)
    exact (card_le_card h5).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have h5 := (Nat.cast_le (α := ℝ)).2 h4
  push_cast at h5
  linarith only [h1, h2, h3, h5]

end GtzExpansionMatching

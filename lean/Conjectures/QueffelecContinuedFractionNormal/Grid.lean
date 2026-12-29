import Conjectures.QueffelecContinuedFractionNormal.Key

/-!
# Rationals on a translated grid

Let `H` be large. Among words whose rationals have denominator `q * H` and numerators in one residue
class modulo `q`, all but a small proportion of `H` have a long good prefix. Applying this to the
reversed words as well controls every sufficiently long prefix of the word.
-/

namespace QueffelecContinuedFractionNormal

open Finset

/-! ### Distances -/

theorem abs_ev_sub_le {U : List ℕ} (hU : Pos U) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    |ev U t - ev U 0| ≤ clen U := by
  have hd : (0 : ℝ) < den U := by exact_mod_cast den_pos hU
  rw [ev_sub hU le_rfl h0, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, sub_zero,
    abs_of_nonneg h0, abs_of_pos (by positivity), clen, mul_zero, add_zero,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have : (0 : ℝ) ≤ den' U := by positivity
  have h2 : t * (den U + den' U : ℝ) ≤ den U + den' U * t := by nlinarith
  calc t * (den U * (den U + den' U)) = den U * (t * (den U + den' U)) := by ring
    _ ≤ den U * (den U + den' U * t) := by gcongr
    _ = _ := by ring

theorem abs_ev_sub_le' {U V : List ℕ} {a : ℕ} (hU : Pos U) (ha : 0 < a) :
    |ev (U ++ a :: V) 0 - ev U 0| ≤ 1 / (den U * den (U ++ [a])) := by
  have hd : (0 : ℝ) < den U := by exact_mod_cast den_pos hU
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hv := ev_nonneg V le_rfl
  rw [ev_append, ev_cons]
  set y := ev V 0
  have hy : (0 : ℝ) < a + y := by positivity
  rw [ev_sub hU le_rfl (inv_nonneg.2 hy.le), abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, sub_zero, abs_of_pos (inv_pos.2 hy), abs_of_pos (by positivity), mul_zero, add_zero,
    den_append, den_single, num_single, mul_one]
  push_cast
  have e : (a + y)⁻¹ / ((den U + den' U * (a + y)⁻¹) * den U) =
      1 / (den U * (den U * (a + y) + den' U)) := by field_simp
  rw [e]
  refine one_div_le_one_div_of_le (by positivity) ?_
  gcongr
  linarith

theorem card_nat_le {J : Finset ℕ} {a l : ℝ} (hl : 0 ≤ l) (h : ∀ j ∈ J, a ≤ j ∧ (j : ℝ) ≤ a + l) :
    (#J : ℝ) ≤ l + 1 := by
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · simp; linarith
  · have h1 : J ⊆ Icc (J.min' hJ) (J.max' hJ) := fun j hj =>
      mem_Icc.2 ⟨J.min'_le j hj, J.le_max' j hj⟩
    have h2 := card_le_card h1
    rw [Nat.card_Icc] at h2
    have h3 := (h _ (J.min'_mem hJ)).1
    have h4 := (h _ (J.max'_mem hJ)).2
    have h5 : (#J : ℝ) ≤ J.max' hJ + 1 - J.min' hJ := by
      have h6 : #J + J.min' hJ ≤ J.max' hJ + 1 := by
        have := J.min'_le _ (J.max'_mem hJ)
        omega
      have : ((#J + J.min' hJ : ℕ) : ℝ) ≤ ((J.max' hJ + 1 : ℕ) : ℝ) := by exact_mod_cast h6
      push_cast at this
      linarith
    linarith

/-- Words whose fractions lie on one translated grid of spacing `1 / H`. -/
structure Fam (q H c : ℕ) (G : Finset (List ℕ)) : Prop where
  pos : ∀ W ∈ G, Pos W
  even : ∀ W ∈ G, W.length % 2 = 0
  den : ∀ W ∈ G, den W = q * H
  num : ∀ W ∈ G, num W % q = c

theorem card_near {q H c : ℕ} (hq : 0 < q) (hH : 0 < H) {G : Finset (List ℕ)} (hG : Fam q H c G)
    (a : ℝ) {l : ℝ} (hl : 0 ≤ l) (P : List ℕ → Prop) [DecidablePred P]
    (hP : ∀ W ∈ G, P W → |ev W 0 - a| ≤ l) : (#(G.filter P) : ℝ) ≤ 2 * H * l + 1 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have hinj : Set.InjOn (fun W => num W / q) (G.filter P : Set (List ℕ)) := by
    intro U hU V hV h
    rw [mem_coe, mem_filter] at hU hV
    refine word_unique (hG.pos U hU.1) (hG.pos V hV.1) ((hG.even U hU.1).trans (hG.even V hV.1).symm)
      ?_ ((hG.den U hU.1).trans (hG.den V hV.1).symm)
    have h1 := Nat.div_add_mod (num U) q
    have h2 := Nat.div_add_mod (num V) q
    rw [hG.num U hU.1] at h1
    rw [hG.num V hV.1] at h2
    simp only at h
    rw [← h1, ← h2, h]
  rw [← card_image_of_injOn hinj]
  refine card_nat_le (a := H * (a - l) - c / q) (by positivity) fun j hj => ?_
  obtain ⟨V, hV, rfl⟩ := mem_image.1 hj
  rw [mem_filter] at hV
  have h1 := hP V hV.1 hV.2
  rw [ev_zero (hG.pos V hV.1), hG.den V hV.1, abs_le] at h1
  have h2 : (num V : ℝ) = q * ((num V / q : ℕ) : ℝ) + c := by
    have := Nat.div_add_mod (num V) q
    rw [hG.num V hV.1] at this
    exact_mod_cast this.symm
  have h3 : (num V : ℝ) / ((q * H : ℕ) : ℝ) = (((num V / q : ℕ) : ℝ) + c / q) / H := by
    rw [h2]; push_cast; field_simp
  rw [h3] at h1
  have h4 : H * ((((num V / q : ℕ) : ℝ) + c / q) / H) = ((num V / q : ℕ) : ℝ) + c / q := by
    field_simp
  constructor
  · have := mul_le_mul_of_nonneg_left h1.1 hH'.le
    rw [mul_sub, h4] at this
    linarith
  · have := mul_le_mul_of_nonneg_left h1.2 hH'.le
    rw [mul_sub, h4] at this
    linarith

/-! ### Words with bounded denominator -/

theorem finite_words (T : ℕ) : {U : List ℕ | Pos U ∧ den U ≤ T}.Finite := by
  refine Set.Finite.of_finite_image (f := fun U => (U.length % 2, num U, den U)) ?_ ?_
  · refine ((range 2 ×ˢ range (T + 1) ×ˢ range (T + 1)).finite_toSet).subset ?_
    rintro _ ⟨U, ⟨h1, h2⟩, rfl⟩
    have := num_le_den h1
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range]
    omega
  · rintro U ⟨hU, _⟩ V ⟨hV, _⟩ h
    simp only [Prod.mk.injEq] at h
    exact word_unique hU hV h.1 h.2.1 h.2.2

/-- The positive words of denominator at most `T`. -/
noncomputable def small (T : ℕ) : Finset (List ℕ) := (finite_words T).toFinset

theorem mem_small {T : ℕ} {U : List ℕ} : U ∈ small T ↔ Pos U ∧ den U ≤ T := by
  simp [small]

theorem card_small_fiber (T v : ℕ) : #{U ∈ small T | den U = v} ≤ 2 * (v + 1) := by
  have h : #{U ∈ small T | den U = v} ≤ #(range 2 ×ˢ range (v + 1)) := by
    refine card_le_card_of_injOn (fun U => (U.length % 2, num U)) ?_ ?_
    · intro U hU
      rw [mem_coe, mem_filter, mem_small] at hU
      have := num_le_den hU.1.1
      simp only [coe_product, Set.mem_prod, mem_coe, mem_range]
      omega
    · intro U hU V hV h
      rw [mem_coe, mem_filter, mem_small] at hU hV
      simp only [Prod.mk.injEq] at h
      exact word_unique hU.1.1 hV.1.1 h.1 h.2 (hU.2.trans hV.2.symm)
  simpa using h

theorem sum_small (T : ℕ) (f : ℕ → ℝ) (hf : ∀ v, 0 ≤ f v) :
    ∑ U ∈ small T, f (den U) ≤ ∑ v ∈ Icc 1 T, 4 * v * f v := by
  rw [← sum_fiberwise_of_maps_to (g := den) (t := Icc 1 T) fun U hU => by
    have h1 := mem_small.1 hU
    exact mem_Icc.2 ⟨den_pos h1.1, h1.2⟩]
  refine sum_le_sum fun v hv => ?_
  rw [sum_congr rfl fun U hU => by rw [(mem_filter.1 hU).2], sum_const, nsmul_eq_mul]
  have h1 := card_small_fiber T v
  have h2 : (#{U ∈ small T | den U = v} : ℝ) ≤ 4 * v := by
    have h3 := (mem_Icc.1 hv).1
    exact_mod_cast (by omega : #{U ∈ small T | den U = v} ≤ 4 * v)
  exact mul_le_mul_of_nonneg_right h2 (hf v)

theorem card_small (T : ℕ) : (#(small T) : ℝ) ≤ 4 * T ^ 2 := by
  have h := sum_small T (fun _ => 1) fun _ => zero_le_one
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  refine h.trans ?_
  have hv : ∀ v ∈ Icc 1 T, 4 * (v : ℝ) ≤ 4 * T := fun v hv => by
    have : (v : ℝ) ≤ T := by exact_mod_cast (mem_Icc.1 hv).2
    linarith
  refine (sum_le_sum hv).trans (le_of_eq ?_)
  rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  ring

theorem sum_inv_small (T : ℕ) : ∑ U ∈ small T, 1 / (den U : ℝ) ≤ 4 * T := by
  refine (sum_small T (fun v => 1 / (v : ℝ)) fun v => by positivity).trans ?_
  have hv : ∀ v ∈ Icc 1 T, 4 * (v : ℝ) * (1 / v) = 4 := fun v hv => by
    have : (v : ℝ) ≠ 0 := by have := (mem_Icc.1 hv).1; positivity
    field_simp
  rw [sum_congr rfl hv, sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel, mul_comm]

/-! ### The two exceptional events -/

theorem take_append_cons {W : List ℕ} {n : ℕ} (h : n < W.length) :
    W = W.take n ++ W[n] :: W.drop (n + 1) := by
  rw [← List.drop_eq_getElem_cons h, List.take_append_drop]

/-- Some prefix of small denominator is excluded. -/
theorem card_bad_prefix {q H c : ℕ} (hq : 0 < q) (hH : 0 < H) {G : Finset (List ℕ)}
    (hG : Fam q H c G) (T : ℕ) (P : List ℕ → Prop) {s : ℝ}
    (hs : ∀ K : Finset (List ℕ), (∀ U ∈ K, U ∈ firsts P) → ∑ U ∈ K, clen U ≤ s)
    (E : List ℕ → Prop) [DecidablePred E]
    (hE : ∀ W ∈ G, E W → ∃ U, U <+: W ∧ den U ≤ T ∧ P U) :
    (#(G.filter E) : ℝ) ≤ 2 * H * s + 4 * T ^ 2 := by
  classical
  set K := (small T).filter fun U => U ∈ firsts P with hK
  have hsub : G.filter E ⊆ K.biUnion fun U => G.filter fun W => U <+: W := by
    intro W hW
    rw [mem_filter] at hW
    have hWp := hG.pos W hW.1
    obtain ⟨U, hUW, hUd, hUP⟩ := hE W hW.1 hW.2
    have hex : ∃ n, P (W.take n) := ⟨U.length, by rwa [← List.prefix_iff_eq_take.1 hUW]⟩
    set n := Nat.find hex
    have hnU : n ≤ U.length := Nat.find_min' hex (by rwa [← List.prefix_iff_eq_take.1 hUW])
    have hnW : n ≤ W.length := hnU.trans hUW.length_le
    have hpre : W.take n <+: U := by
      refine List.prefix_of_prefix_length_le (List.take_prefix _ _) hUW ?_
      rw [List.length_take]; omega
    obtain ⟨X, hX⟩ := hpre
    have hUp : Pos U := by obtain ⟨Y, rfl⟩ := hUW; exact hWp.left
    have hXp : Pos (W.take n) ∧ Pos X := by rw [← hX] at hUp; exact ⟨hUp.left, hUp.right⟩
    refine mem_biUnion.2 ⟨W.take n, ?_, mem_filter.2 ⟨hW.1, List.take_prefix _ _⟩⟩
    refine mem_filter.2 ⟨mem_small.2 ⟨hXp.1, ?_⟩, hXp.1, Nat.find_spec hex, fun m hm => ?_⟩
    · refine le_trans ?_ hUd
      rw [← hX]; exact den_le_append_left hXp.2
    · rw [List.length_take, min_eq_left hnW] at hm
      rw [List.take_take, min_eq_left hm.le]
      exact Nat.find_min hex hm
  have h1 : (#(G.filter E) : ℝ) ≤ ∑ U ∈ K, (2 * H * clen U + 1) := by
    refine le_trans (by exact_mod_cast (card_le_card hsub).trans card_biUnion_le :
      (#(G.filter E) : ℝ) ≤ ((∑ U ∈ K, #(G.filter fun W => U <+: W) : ℕ) : ℝ)) ?_
    push_cast
    refine sum_le_sum fun U hU => ?_
    refine card_near hq hH hG (ev U 0) (clen_nonneg U) _ fun W hW hUW => ?_
    obtain ⟨V, rfl⟩ := hUW
    have hp := hG.pos _ hW
    rw [ev_append]
    exact abs_ev_sub_le hp.left (ev_nonneg V le_rfl) (ev_le_one hp.right le_rfl zero_le_one)
  refine h1.trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
  have h2 := hs K fun U hU => (mem_filter.1 hU).2
  have h3 : (#K : ℝ) ≤ #(small T) := by exact_mod_cast card_filter_le _ _
  have h4 := card_small T
  have h5 : 2 * H * ∑ U ∈ K, clen U ≤ 2 * H * s := by gcongr
  linarith

/-- The denominators jump across a long range. -/
theorem card_jump {q H c : ℕ} (hq : 0 < q) (hH : 0 < H) {G : Finset (List ℕ)}
    (hG : Fam q H c G) {T S : ℕ} (hT : 0 < T) (hST : S ≤ T)
    (E : List ℕ → Prop) [DecidablePred E]
    (hE : ∀ W ∈ G, E W → ∃ U a V, W = U ++ a :: V ∧ den U ≤ S ∧ T < den (U ++ [a])) :
    (#(G.filter E) : ℝ) ≤ 8 * H * S / T + 4 * T ^ 2 := by
  classical
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  set Q : List ℕ → List ℕ → Prop := fun U W => ∃ a V, W = U ++ a :: V ∧ T < den (U ++ [a])
  have hsub : G.filter E ⊆ (small S).biUnion fun U => G.filter (Q U) := by
    intro W hW
    rw [mem_filter] at hW
    obtain ⟨U, a, V, h1, h2, h3⟩ := hE W hW.1 hW.2
    have hp := hG.pos W hW.1
    rw [h1] at hp
    exact mem_biUnion.2 ⟨U, mem_small.2 ⟨hp.left, h2⟩, mem_filter.2 ⟨hW.1, a, V, h1, h3⟩⟩
  have h1 : (#(G.filter E) : ℝ) ≤ ∑ U ∈ small S, (2 * H * (1 / (den U * T : ℝ)) + 1) := by
    refine le_trans (by exact_mod_cast (card_le_card hsub).trans card_biUnion_le :
      (#(G.filter E) : ℝ) ≤ ((∑ U ∈ small S, #(G.filter (Q U)) : ℕ) : ℝ)) ?_
    push_cast
    refine sum_le_sum fun U hU => ?_
    refine card_near hq hH hG (ev U 0) (by positivity) _ fun W hW hUW => ?_
    obtain ⟨a, V, rfl, h⟩ := hUW
    have hp := hG.pos _ hW
    refine (abs_ev_sub_le' hp.left hp.right.head).trans ?_
    have : (0 : ℝ) < den U := by exact_mod_cast den_pos hp.left
    refine one_div_le_one_div_of_le (by positivity) ?_
    gcongr
  refine h1.trans ?_
  have e : ∀ U : List ℕ, 2 * H * (1 / (den U * T : ℝ)) + 1 = 2 * H / T * (1 / (den U : ℝ)) + 1 := by
    intro U
    ring
  rw [sum_congr rfl fun U _ => e U, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
  have h2 := sum_inv_small S
  have h3 := card_small S
  have h4 : (S : ℝ) ≤ T := by exact_mod_cast hST
  have h5 : 2 * H / T * ∑ U ∈ small S, 1 / (den U : ℝ) ≤ 2 * H / T * (4 * S) := by gcongr
  have h6 : 2 * H / T * (4 * S : ℝ) = 8 * H * S / T := by ring
  have h7 : (S : ℝ) ^ 2 ≤ T ^ 2 := by gcongr
  linarith

end QueffelecContinuedFractionNormal

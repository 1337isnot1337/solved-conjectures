import Mathlib.Tactic
import Mathlib.Algebra.Order.Chebyshev

/-!
# de Caen's covering bound for triples
-/

open Filter Finset
open scoped Classical Topology Real

namespace ConwayCroftAngles

/-! ### de Caen's covering bound -/

section Covering

variable {α : Type*} [DecidableEq α] (V : Finset α) (B : Finset (Finset α))

/-- `S` contains no member of `B`. -/
def Good (S : Finset α) : Prop := ∀ T ∈ B, ¬ T ⊆ S

noncomputable def goods (j : ℕ) : Finset (Finset α) := (V.powersetCard j).filter (Good B)

/-- Proportion of one-point additions to good `j`-sets which fail to be good. -/
noncomputable def pf (j : ℕ) : ℝ :=
  1 - ((j + 1 : ℕ) : ℝ) * ((goods V B (j + 1)).card : ℝ) /
    (((V.card - j : ℕ) : ℝ) * ((goods V B j).card : ℝ))

noncomputable def extn (j : ℕ) (C : Finset α) : Finset α :=
  (V \ C).filter (fun y => insert y C ∈ goods V B j)

omit [DecidableEq α] in
lemma mem_goods {j : ℕ} {S : Finset α} :
    S ∈ goods V B j ↔ (S ⊆ V ∧ S.card = j) ∧ Good B S := by
  simp [goods, mem_powersetCard]

omit [DecidableEq α] in
lemma good_mono {S T : Finset α} (h : S ⊆ T) (hT : Good B T) : Good B S :=
  fun U hU hUS => hT U hU (hUS.trans h)

/-- Every good `(j+1)`-set arises `j+1` times as an extension. -/
lemma sum_extn (j : ℕ) :
    ∑ C ∈ goods V B j, (extn V B (j + 1) C).card = (j + 1) * (goods V B (j + 1)).card := by
  have : ((goods V B j).sigma (extn V B (j + 1))).card =
      ((goods V B (j + 1)).sigma (fun S => S)).card := by
    refine card_bij' (fun x _ => ⟨insert x.2 x.1, x.2⟩) (fun y _ => ⟨y.1.erase y.2, y.2⟩)
      ?_ ?_ ?_ ?_
    · rintro ⟨C, y⟩ h
      simp only [mem_sigma, extn, mem_filter] at h ⊢
      exact ⟨h.2.2, mem_insert_self _ _⟩
    · rintro ⟨S, y⟩ h
      simp only [mem_sigma, mem_goods] at h
      obtain ⟨⟨⟨hSV, hS⟩, hg⟩, hy⟩ := h
      simp only [mem_sigma, extn, mem_filter, Finset.mem_sdiff, mem_goods, insert_erase hy]
      refine ⟨⟨⟨(erase_subset _ _).trans hSV, ?_⟩, good_mono B (erase_subset _ _) hg⟩,
        ⟨hSV hy, notMem_erase _ _⟩, ⟨hSV, hS⟩, hg⟩
      rw [card_erase_of_mem hy, hS]
      rfl
    · rintro ⟨C, y⟩ h
      simp only [mem_sigma, extn, mem_filter, Finset.mem_sdiff] at h
      simp [erase_insert h.2.1.2]
    · rintro ⟨S, y⟩ h
      simp only [mem_sigma] at h
      simp [insert_erase h.2]
  rw [card_sigma, card_sigma] at this
  rw [this, sum_congr rfl (fun S hS => ((mem_goods V B).1 hS).1.2), sum_const, smul_eq_mul,
    mul_comm]

lemma extn_card_le (j : ℕ) {C : Finset α} (hC : C ∈ goods V B j) :
    (extn V B (j + 1) C).card ≤ V.card - j := by
  obtain ⟨⟨h1, h2⟩, -⟩ := (mem_goods V B).1 hC
  refine (card_filter_le _ _).trans ?_
  rw [card_sdiff_of_subset h1, h2]

/-- The number of failing one-point additions to good `j`-sets. -/
lemma sum_fail (j : ℕ) :
    ∑ S ∈ goods V B j, ((((V \ S) \ extn V B (j + 1) S).card : ℕ) : ℝ) =
      ((V.card - j : ℕ) : ℝ) * ((goods V B j).card : ℝ) -
        ((j + 1 : ℕ) : ℝ) * ((goods V B (j + 1)).card : ℝ) := by
  have h : ∀ S ∈ goods V B j, ((((V \ S) \ extn V B (j + 1) S).card : ℕ) : ℝ) =
      ((V.card - j : ℕ) : ℝ) - ((extn V B (j + 1) S).card : ℝ) := by
    intro S hS
    obtain ⟨⟨h1, h2⟩, -⟩ := (mem_goods V B).1 hS
    have hsub : extn V B (j + 1) S ⊆ V \ S := filter_subset _ _
    rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub), card_sdiff_of_subset h1, h2]
  rw [sum_congr rfl h, sum_sub_distrib, sum_const, nsmul_eq_mul, ← Nat.cast_sum, sum_extn]
  push_cast
  ring

/-- The key inequality between consecutive failure proportions. -/
lemma pf_step {j : ℕ} (hj : 3 ≤ j) (hjn : j < V.card)
    (hgj : 0 < (goods V B j).card) (hgj' : 0 < (goods V B (j - 1)).card)
    (hB : ∀ T ∈ B, T.card = 3) :
    ((j : ℝ) - 2) * ((V.card : ℝ) - j) * pf V B j ≤
      j * ((V.card : ℝ) - j + 1) * pf V B (j - 1) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hgj' ⊢
  set n := V.card with hn
  set X := (goods V B i).sigma (fun C =>
    (extn V B (i + 1) C).sigma (fun y =>
      (V \ insert y C).filter (fun x => ¬ Good B (insert x C)))) with hX
  set Y := (goods V B (i + 1)).sigma (fun S => (V \ S) \ extn V B (i + 1 + 1) S) with hY
  -- lower bound for `X`
  have low : Y.card * (i + 1 - 2) ≤ X.card := by
    have hbad : ∀ z ∈ Y, i + 1 - 2 ≤
        (z.1.filter (fun y => ¬ Good B (insert z.2 (z.1.erase y)))).card := by
      rintro ⟨S, x⟩ h
      simp only [hY, mem_sigma, Finset.mem_sdiff, extn, mem_filter] at h
      obtain ⟨hS, ⟨hxV, hxS⟩, hx⟩ := h
      obtain ⟨⟨hSV, hSc⟩, hSg⟩ := (mem_goods V B).1 hS
      have hng : ¬ Good B (insert x S) := by
        intro hg
        refine hx ⟨⟨hxV, hxS⟩, (mem_goods V B).2 ⟨⟨insert_subset hxV hSV, ?_⟩, hg⟩⟩
        rw [card_insert_of_notMem hxS, hSc]
      simp only [Good, not_forall, not_not] at hng
      obtain ⟨T, hT, hTS⟩ := hng
      have hxT : x ∈ T := by
        by_contra hxT
        refine hSg T hT fun t ht => ?_
        rcases mem_insert.1 (hTS ht) with rfl | h
        · exact absurd ht hxT
        · exact h
      have hsub : S \ T ⊆ S.filter (fun y => ¬ Good B (insert x (S.erase y))) := by
        intro y hy
        rw [Finset.mem_sdiff] at hy
        refine mem_filter.2 ⟨hy.1, fun hg => hg T hT fun t ht => ?_⟩
        rcases mem_insert.1 (hTS ht) with rfl | h
        · exact mem_insert_self _ _
        · refine mem_insert_of_mem (mem_erase.2 ⟨?_, h⟩)
          rintro rfl
          exact hy.2 ht
      refine le_trans ?_ (card_le_card hsub)
      have h2 : (S ∩ T).card ≤ 2 := by
        have : S ∩ T ⊆ T.erase x := by
          intro t ht
          rw [mem_inter] at ht
          refine mem_erase.2 ⟨?_, ht.2⟩
          rintro rfl
          exact hxS ht.1
        refine (card_le_card this).trans ?_
        rw [card_erase_of_mem hxT, hB T hT]
      have h3 := card_sdiff_add_card_inter S T
      omega
    have h1 : Y.card * (i + 1 - 2) ≤
        (Y.sigma (fun z => z.1.filter (fun y => ¬ Good B (insert z.2 (z.1.erase y))))).card := by
      have h := card_nsmul_le_sum Y _ _ hbad
      rw [smul_eq_mul] at h
      exact h.trans_eq (card_sigma _ _).symm
    refine h1.trans (card_le_card_of_injOn
      (fun u => ⟨u.1.1.erase u.2, u.2, u.1.2⟩) ?_ ?_)
    · rintro ⟨⟨S, x⟩, y⟩ h
      simp only [mem_coe, mem_sigma, mem_filter, hY, Finset.mem_sdiff] at h
      obtain ⟨⟨hS, ⟨hxV, hxS⟩, -⟩, hy, hbad⟩ := h
      obtain ⟨⟨hSV, hSc⟩, hSg⟩ := (mem_goods V B).1 hS
      simp only [mem_coe, hX, mem_sigma, extn, mem_filter, Finset.mem_sdiff, insert_erase hy]
      refine ⟨(mem_goods V B).2 ⟨⟨(erase_subset _ _).trans hSV, ?_⟩,
        good_mono B (erase_subset _ _) hSg⟩, ⟨⟨hSV hy, notMem_erase _ _⟩, hS⟩, ⟨hxV, hxS⟩, hbad⟩
      rw [card_erase_of_mem hy, hSc]
      rfl
    · rintro ⟨⟨S, x⟩, y⟩ h ⟨⟨S', x'⟩, y'⟩ h' heq
      simp only [mem_coe, mem_sigma, mem_filter] at h h'
      simp only [Sigma.mk.injEq, heq_eq_eq] at heq
      obtain ⟨h1, rfl, rfl⟩ := heq
      have : S = S' := by
        rw [← insert_erase h.2.1, ← insert_erase h'.2.1, h1]
      subst this
      rfl
  -- upper bound for `X`
  have up : (X.card : ℝ) = ∑ C ∈ goods V B i, ((extn V B (i + 1) C).card : ℝ) *
      (((n - i : ℕ) : ℝ) - ((extn V B (i + 1) C).card : ℝ)) := by
    rw [hX, card_sigma, Nat.cast_sum]
    refine sum_congr rfl fun C hC => ?_
    obtain ⟨⟨hCV, hCc⟩, -⟩ := (mem_goods V B).1 hC
    have key : ∀ y ∈ extn V B (i + 1) C,
        ((V \ insert y C).filter (fun x => ¬ Good B (insert x C))).card =
          n - i - (extn V B (i + 1) C).card := by
      intro y hy
      have hy' := hy
      simp only [extn, mem_filter, Finset.mem_sdiff] at hy'
      have hyg := ((mem_goods V B).1 hy'.2).2
      have : (V \ insert y C).filter (fun x => ¬ Good B (insert x C)) =
          (V \ C) \ extn V B (i + 1) C := by
        ext x
        simp only [mem_filter, Finset.mem_sdiff, mem_insert, not_or, extn]
        constructor
        · rintro ⟨⟨hxV, _, hxC⟩, hbad⟩
          refine ⟨⟨hxV, hxC⟩, fun h => hbad ((mem_goods V B).1 h.2).2⟩
        · rintro ⟨⟨hxV, hxC⟩, hx⟩
          have hbad : ¬ Good B (insert x C) := by
            intro hg
            refine hx ⟨⟨hxV, hxC⟩, (mem_goods V B).2 ⟨⟨insert_subset hxV hCV, ?_⟩, hg⟩⟩
            rw [card_insert_of_notMem hxC, hCc]
          refine ⟨⟨hxV, ?_, hxC⟩, hbad⟩
          rintro rfl
          exact hbad hyg
      have hsub : extn V B (i + 1) C ⊆ V \ C := filter_subset _ _
      rw [this, card_sdiff_of_subset hsub, card_sdiff_of_subset hCV, hCc]
    rw [card_sigma, sum_congr rfl key, sum_const, smul_eq_mul, Nat.cast_mul,
      Nat.cast_sub (extn_card_le V B i hC)]
  have hs : ∑ C ∈ goods V B i, ((extn V B (i + 1) C).card : ℝ) =
      ((i + 1 : ℕ) : ℝ) * ((goods V B (i + 1)).card : ℝ) := by
    rw [← Nat.cast_sum, sum_extn, Nat.cast_mul]
  have cs := sq_sum_le_card_mul_sum_sq (s := goods V B i)
    (f := fun C => ((extn V B (i + 1) C).card : ℝ))
  have up2 : (X.card : ℝ) = ((n - i : ℕ) : ℝ) * (∑ C ∈ goods V B i,
      ((extn V B (i + 1) C).card : ℝ)) - ∑ C ∈ goods V B i, ((extn V B (i + 1) C).card : ℝ) ^ 2 := by
    rw [up, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun C _ => by ring
  have hYc : (Y.card : ℝ) = ((n - (i + 1) : ℕ) : ℝ) * ((goods V B (i + 1)).card : ℝ) -
      ((i + 1 + 1 : ℕ) : ℝ) * ((goods V B (i + 1 + 1)).card : ℝ) := by
    rw [hY, card_sigma, Nat.cast_sum]
    exact sum_fail V B (i + 1)
  have low' : (Y.card : ℝ) * ((i : ℝ) - 1) ≤ X.card := by
    have h : ((Y.card * (i + 1 - 2) : ℕ) : ℝ) ≤ X.card := by exact_mod_cast low
    rwa [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat, show (i : ℝ) + 1 - 2 = i - 1 by ring] at h
  set g := ((goods V B i).card : ℝ) with hg
  set g1 := ((goods V B (i + 1)).card : ℝ) with hg1
  set g2 := ((goods V B (i + 1 + 1)).card : ℝ) with hg2
  set Sq := ∑ C ∈ goods V B i, ((extn V B (i + 1) C).card : ℝ) ^ 2
  have hgpos : 0 < g := by rw [hg]; exact_mod_cast hgj'
  have hg1pos : 0 < g1 := by rw [hg1]; exact_mod_cast hgj
  have hni : (((n - i : ℕ) : ℝ)) = (n : ℝ) - i := by rw [Nat.cast_sub (by omega)]
  have hni1 : (((n - (i + 1) : ℕ) : ℝ)) = (n : ℝ) - i - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hpj : pf V B (i + 1) * (((n : ℝ) - i - 1) * g1) = Y.card := by
    have h0 : (0 : ℝ) < (n : ℝ) - i - 1 := by
      have : ((i + 1 : ℕ) : ℝ) < n := by exact_mod_cast hjn
      push_cast at this; linarith
    rw [hYc, pf, ← hn, ← hg1, ← hg2, hni1]
    field_simp
  have hpi : pf V B i * (((n : ℝ) - i) * g) = ((n : ℝ) - i) * g - ((i + 1 : ℕ) : ℝ) * g1 := by
    have h0 : (0 : ℝ) < (n : ℝ) - i := by
      have : ((i + 1 : ℕ) : ℝ) < n := by exact_mod_cast hjn
      push_cast at this; linarith
    rw [pf, ← hn, ← hg, ← hg1, hni]
    field_simp
  rw [hs] at cs up2
  rw [hni] at up2
  have h0 : (0 : ℝ) < (n : ℝ) - i := by
    have : ((i + 1 : ℕ) : ℝ) < n := by exact_mod_cast hjn
    push_cast at this; linarith
  -- combine
  have main : (Y.card : ℝ) * ((i : ℝ) - 1) ≤
      ((i + 1 : ℕ) : ℝ) * g1 * (((n : ℝ) - i) * pf V B i) := by
    refine low'.trans ?_
    refine le_of_mul_le_mul_right ?_ hgpos
    have e1 : ((i + 1 : ℕ) : ℝ) * g1 * (((n : ℝ) - i) * pf V B i) * g =
        ((i + 1 : ℕ) : ℝ) * g1 * (((n : ℝ) - i) * g - ((i + 1 : ℕ) : ℝ) * g1) := by
      rw [← hpi]; ring
    rw [e1, up2]
    nlinarith [cs]
  have e2 : (((i + 1 : ℕ) : ℝ) - 2) * ((n : ℝ) - ((i + 1 : ℕ) : ℝ)) * pf V B (i + 1) * g1 =
      (Y.card : ℝ) * ((i : ℝ) - 1) := by
    rw [← hpj]; push_cast; ring
  refine le_of_mul_le_mul_right ?_ hg1pos
  rw [e2]
  refine main.trans (le_of_eq ?_)
  push_cast
  ring

/-- **de Caen's covering bound** for triples. -/
theorem deCaen (M : ℕ) (hM : 2 ≤ M) (hMn : M < V.card)
    (hB : ∀ T ∈ B, T.card = 3 ∧ T ⊆ V)
    (hgood : ∀ S ⊆ V, Good B S → S.card ≤ M) :
    ((V.card : ℝ) - M) / ((V.card : ℝ) - 2) / (M.choose 2 : ℝ) ≤
      (B.card : ℝ) / (V.card.choose 3 : ℝ) := by
  set n := V.card with hn
  have small : ∀ j ≤ 2, goods V B j = V.powersetCard j := by
    intro j hj
    refine filter_true_of_mem fun S hS T hT hTS => ?_
    have := card_le_card hTS
    rw [(hB T hT).1, (mem_powersetCard.1 hS).2] at this
    omega
  -- the largest size of a good set
  set b := Nat.findGreatest (fun j => (goods V B j).Nonempty) n with hb
  have h2ne : (goods V B 2).Nonempty := by
    rw [small 2 le_rfl]
    exact powersetCard_nonempty.2 (by omega)
  have h2b : 2 ≤ b := Nat.le_findGreatest (by omega) h2ne
  have hbne : (goods V B b).Nonempty :=
    Nat.findGreatest_spec (P := fun j => (goods V B j).Nonempty) (m := 2) (by omega) h2ne
  have hbM : b ≤ M := by
    obtain ⟨S, hS⟩ := hbne
    obtain ⟨⟨h1, h2⟩, h3⟩ := (mem_goods V B).1 hS
    rw [← h2]
    exact hgood S h1 h3
  have hne : ∀ j ≤ b, (goods V B j).Nonempty := by
    intro j hj
    obtain ⟨S, hS⟩ := hbne
    obtain ⟨⟨h1, h2⟩, h3⟩ := (mem_goods V B).1 hS
    obtain ⟨U, hU, hUc⟩ := exists_subset_card_eq (h2 ▸ hj : j ≤ S.card)
    exact ⟨U, (mem_goods V B).2 ⟨⟨hU.trans h1, hUc⟩, good_mono B hU h3⟩⟩
  have hbn : b < n := lt_of_le_of_lt hbM hMn
  have hpb : pf V B b = 1 := by
    have : goods V B (b + 1) = ∅ := by
      rw [← not_nonempty_iff_eq_empty]
      exact Nat.findGreatest_is_greatest (P := fun j => (goods V B j).Nonempty)
        (n := n) (k := b + 1) (by omega) (by omega)
    simp [pf, this]
  -- the value of `pf` at two
  have hp2 : pf V B 2 = (B.card : ℝ) / (n.choose 3 : ℝ) := by
    have h3 : goods V B 3 = V.powersetCard 3 \ B := by
      ext S
      simp only [goods, mem_filter, Finset.mem_sdiff, mem_powersetCard]
      refine and_congr_right fun hS => ⟨fun h hSB => h S hSB (Subset.refl _), fun h T hT hTS => ?_⟩
      have : T = S := eq_of_subset_of_card_le hTS (by rw [(hB T hT).1, hS.2])
      exact h (this ▸ hT)
    have hBs : B ⊆ V.powersetCard 3 := fun T hT =>
      mem_powersetCard.2 ⟨(hB T hT).2, (hB T hT).1⟩
    have hrel : n.choose 3 * 3 = n.choose 2 * (n - 2) := Nat.choose_succ_right_eq n 2
    have hc3 : 0 < n.choose 3 := Nat.choose_pos (by omega)
    have hc2 : 0 < n.choose 2 := Nat.choose_pos (by omega)
    have h3' : ((goods V B 3).card : ℝ) = (n.choose 3 : ℝ) - B.card := by
      rw [h3, card_sdiff_of_subset hBs, card_powersetCard, ← hn,
        Nat.cast_sub (by simpa [hn] using card_le_card hBs)]
    have hden : ((n - 2 : ℕ) : ℝ) * ((goods V B 2).card : ℝ) = 3 * (n.choose 3 : ℝ) := by
      rw [small 2 le_rfl, card_powersetCard, ← hn]
      exact_mod_cast (show (n - 2) * n.choose 2 = 3 * n.choose 3 by
        rw [mul_comm, ← hrel, mul_comm])
    unfold pf
    rw [← hn, hden, h3']
    have : (n.choose 3 : ℝ) ≠ 0 := by exact_mod_cast hc3.ne'
    push_cast
    field_simp
    ring
  have hind : ∀ j, 2 ≤ j → j ≤ b →
      pf V B j * ((n : ℝ) - j) * 2 ≤ (j : ℝ) * ((j : ℝ) - 1) * ((n : ℝ) - 2) * pf V B 2 := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro _
      push_cast
      apply le_of_eq
      ring
    | succ j hj ih =>
      intro hjb
      have ih' := ih (by omega)
      have st := pf_step V B (j := j + 1) (by omega) (by omega)
        (card_pos.2 (hne _ hjb)) (card_pos.2 (hne _ (by omega))) (fun T hT => (hB T hT).1)
      rw [Nat.add_sub_cancel] at st
      rw [← hn] at st
      have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
      have hjn : (j : ℝ) + 1 < n := by exact_mod_cast (show j + 1 < n by omega)
      push_cast at st ⊢
      have h1 : (0 : ℝ) < (j : ℝ) - 1 := by linarith
      have key : ((j : ℝ) - 1) * (pf V B (j + 1) * ((n : ℝ) - (j + 1)) * 2) ≤
          ((j : ℝ) - 1) * (((j : ℝ) + 1) * j * ((n : ℝ) - 2) * pf V B 2) := by
        calc ((j : ℝ) - 1) * (pf V B (j + 1) * ((n : ℝ) - (j + 1)) * 2)
            = 2 * (((j : ℝ) + 1 - 2) * ((n : ℝ) - (j + 1)) * pf V B (j + 1)) := by ring
          _ ≤ 2 * (((j : ℝ) + 1) * ((n : ℝ) - (j + 1) + 1) * pf V B j) := by linarith
          _ = ((j : ℝ) + 1) * (pf V B j * ((n : ℝ) - j) * 2) := by ring
          _ ≤ ((j : ℝ) + 1) * ((j : ℝ) * ((j : ℝ) - 1) * ((n : ℝ) - 2) * pf V B 2) :=
              mul_le_mul_of_nonneg_left ih' (by linarith)
          _ = ((j : ℝ) - 1) * (((j : ℝ) + 1) * j * ((n : ℝ) - 2) * pf V B 2) := by ring
      have := le_of_mul_le_mul_left key h1
      rwa [show (j : ℝ) + 1 - 1 = j by ring]
  have fin := hind b h2b le_rfl
  rw [hpb, one_mul] at fin
  rw [← hp2]
  have hp0 : 0 ≤ pf V B 2 := by rw [hp2]; positivity
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast h2b
  have hbMR : (b : ℝ) ≤ M := by exact_mod_cast hbM
  have hMnR : (M : ℝ) < n := by exact_mod_cast hMn
  have hMR : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hC : (0 : ℝ) < (M.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hM
  rw [div_div, div_le_iff₀ (mul_pos hn2 hC), Nat.cast_choose_two]
  have : (b : ℝ) * ((b : ℝ) - 1) ≤ M * ((M : ℝ) - 1) :=
    mul_le_mul hbMR (by linarith) (by linarith) (by linarith)
  have := mul_le_mul_of_nonneg_right this (mul_nonneg hn2.le hp0)
  linarith

end Covering

end ConwayCroftAngles

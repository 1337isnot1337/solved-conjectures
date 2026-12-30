import Conjectures.ErdosNathansonSimultaneousOrders.Base
import Conjectures.ErdosNathansonSimultaneousOrders.Tools

/-!
# Choosing the auxiliary elements
-/

namespace ErdosNathansonSimultaneousOrders

open Finset Filter

open scoped Classical in
/-- The auxiliary elements can be chosen arbitrarily far out, and every triple needing a repair
then has a group key. -/
theorem exists_base {w : ℕ} (hw : 3 ≤ w) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) {R : Set ℕ}
    (hthin : Thin R α) (O : Finset ℕ) (hOR : ∀ x ∈ O, x ∉ R) (hOS : Sidon (↑O ∪ R)) {Q : ℕ}
    (hQ7 : 7 ≤ Q) {b : ℕ} (hbO : b ∈ O) (hb : ∀ x ∈ O, x % Q = b % Q → x = b) {c : ℕ}
    (hc : c % Q ≠ b % Q) (J X0 : ℕ) :
    ∃ (X : ℕ) (U Cm Ys : Finset ℕ) (res : ℕ → Fin 2 → ℕ), X0 < X ∧
      Base w Q R O b c X J U Cm Ys res ∧ U.card ≤ 2 * Q + 2 * O.card ∧
      ∀ p ∈ (O ∪ U).erase b, ∀ q ∈ (O ∪ U).erase b, ∀ x ∈ O, (p : ZMod Q) + q = b + c →
        ∃ (key : ℕ × ℕ) (Y : Finset ℕ), KeyProp w Q R O U Cm Ys res b c X key ∧ Y ⊆ O ∪ U ∧
          Y.card + key.1 = w + 1 ∧ key.2 + x = p + q + ∑ y ∈ Y, y := by
  classical
  have : NeZero Q := ⟨by omega⟩
  set bz : ZMod Q := (b : ZMod Q) with hbz
  set cz : ZMod Q := (c : ZMod Q) with hcz
  have hbc : cz ≠ bz := fun h => hc ((ZMod.natCast_eq_natCast_iff' _ _ _).1 h)
  have hbuniq : ∀ x ∈ O, (x : ZMod Q) = bz → x = b := fun x hx h =>
    hb x hx ((ZMod.natCast_eq_natCast_iff' _ _ _).1 h)
  set RJ := (range (J + 1)).filter (· ∈ R) with hRJ
  have hRJmem : ∀ x, x ∈ RJ ↔ x ≤ J ∧ x ∈ R := by
    intro x; rw [hRJ, mem_filter, mem_range, Nat.lt_succ_iff]
  have hORJ : Sidon (↑(O ∪ RJ) : Set ℕ) := by
    refine hOS.mono ?_
    intro x hx
    rw [coe_union, Set.mem_union] at hx
    exact hx.imp_right fun h => ((hRJmem x).1 h).2
  -- allowed classes
  set r0 : ZMod Q := 2 * cz - bz with hr0
  set A : Finset (ZMod Q) := univ \ {bz, cz, r0} with hA
  have hAmem : ∀ r, r ∈ A ↔ r ≠ bz ∧ r ≠ cz ∧ r ≠ r0 := by
    intro r; simp [hA]
  have hAc : Q < 2 * A.card := by
    have h1 : A.card + ({bz, cz, r0} : Finset (ZMod Q)).card = Q := by
      rw [hA, card_sdiff_add_card_eq_card (subset_univ _), card_univ, ZMod.card]
    have h2 : ({bz, cz, r0} : Finset (ZMod Q)).card ≤ 3 := card_le_three
    omega
  set Ys : Finset ℕ := (O.erase b).filter fun y => (y : ZMod Q) = r0 with hYs
  have htwo := fun t => exists_two_classes A hAc t
  choose r1 hr1 r2 hr2 hr12 using htwo
  -- the auxiliary elements
  set ι := (A × Fin 2) ⊕ (Ys × Fin 2) with hι
  set ρ : ι → ZMod Q := Sum.elim (fun p => (p.1 : ZMod Q))
    (fun p => if p.2 = 0 then r1 (bz + cz) else r2 (bz + cz)) with hρ
  have hρA : ∀ i, ρ i ∈ A := by
    rintro (p | p)
    · exact p.1.2
    · simp only [hρ, Sum.elim_inr]
      split
      exacts [hr1 _, hr2 _]
  have hιc : Fintype.card ι ≤ 2 * Q + 2 * O.card := by
    show Fintype.card ((A × Fin 2) ⊕ (Ys × Fin 2)) ≤ _
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_coe, Fintype.card_fin]
    have h1 : A.card ≤ Q := (card_le_univ _).trans_eq (ZMod.card Q)
    have h2 : Ys.card ≤ O.card := (card_filter_le _ _).trans (card_erase_le)
    omega
  have hρQ : 0 < Q := by omega
  -- choose the values
  obtain ⟨X, hXbig, hXsmall⟩ : ∃ X, (J + X0 + 2 * O.sup id < X) ∧
      21 * ((2 * (O.card + Fintype.card ι) + 1) ^ 20 *
          (2 * cnt R (20 * X) + 1) ^ 2) +
        ((O.card + Fintype.card ι + RJ.card) ^ 3 + (O.card + Fintype.card ι + RJ.card) ^ 2 +
          (O.card + Fintype.card ι + RJ.card)) + cnt R (2 * X) < X / Q := by
    set No := O.card + Fintype.card ι with hNo
    set c2 := (No + RJ.card) ^ 3 + (No + RJ.card) ^ 2 + (No + RJ.card) with hc2
    have h := eventually_cnt_small hthin hα.le (n := 2) (by push_cast; linarith)
      c2 (21 * (2 * No + 1) ^ 20 * 4 + 1) 20 Q hρQ
    obtain ⟨X, hX, hXb⟩ := (h.and (eventually_gt_atTop (J + X0 + 2 * O.sup id))).exists
    refine ⟨X, hXb, lt_of_le_of_lt ?_ hX⟩
    have h1 : cnt R (2 * X) ≤ cnt R (20 * X) :=
      Set.ncard_le_ncard (Set.inter_subset_inter_right _ (Set.Iic_subset_Iic.2 (by omega)))
        ((Set.finite_Iic _).inter_of_right _)
    set a := cnt R (20 * X) with ha
    have h2 : (2 * a + 1) ^ 2 ≤ 4 * (a + 1) ^ 2 := by
      have : 4 * (a + 1) ^ 2 = (2 * a + 2) ^ 2 := by ring
      rw [this]; exact Nat.pow_le_pow_left (by omega) 2
    have h3 : cnt R (2 * X) ≤ (a + 1) ^ 2 :=
      h1.trans ((Nat.le_succ a).trans (Nat.le_self_pow two_ne_zero _))
    have h4 := Nat.mul_le_mul_left (21 * (2 * No + 1) ^ 20) h2
    have e1 : (21 * (2 * No + 1) ^ 20 * 4 + 1) * (a + 1) ^ 2 =
        21 * (2 * No + 1) ^ 20 * (4 * (a + 1) ^ 2) + (a + 1) ^ 2 := by ring
    rw [← mul_assoc 21, e1]
    omega
  have hXJ : J < X := by omega
  have hchoose : ∀ s : Finset ι, ∃ u : ι → ℕ, Set.InjOn u s ∧
      (∀ i ∈ s, X ≤ u i ∧ u i ≤ 2 * X ∧ (u i : ZMod Q) = ρ i ∧ u i ∉ R ∧ u i ∉ O) ∧
      Indep R O (20 * X) (s.image u) ∧ Sidon (↑(O ∪ s.image u ∪ RJ) : Set ℕ) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      refine ⟨fun _ => 0, by simp, by simp, ?_, by simpa using hORJ⟩
      intro A' B' _ _ _ _ _ u hu
      simp at hu
    | insert i s his ih =>
      obtain ⟨u, huinj, hu, hind, hsid⟩ := ih
      have hN : (O ∪ s.image u).card ≤ O.card + Fintype.card ι :=
        (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans (card_le_univ _)) _)
      have hdisj : ∀ n ∈ O ∪ s.image u, n ∉ R := by
        intro n hn
        rcases mem_union.1 hn with h | h
        · exact hOR n h
        · obtain ⟨j, hj, rfl⟩ := mem_image.1 h
          exact (hu j hj).2.2.2.1
      obtain ⟨Bad, hBad, hgood⟩ := exists_bad_set R O (s.image u) RJ (20 * X) hdisj hind hsid _ hN
      rw [card_filter_range_eq_cnt] at hBad
      set Bad' := Bad ∪ (range (2 * X + 1)).filter (· ∈ R) with hBad'
      have hBad'c : Bad'.card < X / Q := by
        refine lt_of_le_of_lt (card_union_le _ _) ?_
        rw [card_filter_range_eq_cnt]
        omega
      obtain ⟨v, hv1, hv2, hv3, hv4⟩ := exists_in_class (ρ i) Bad' hBad'c
      rw [hBad', mem_union, not_or, mem_filter, mem_range] at hv4
      obtain ⟨hvB, hvR⟩ := hv4
      have hvR' : v ∉ R := fun h => hvR ⟨by omega, h⟩
      obtain ⟨hind', hsid', hvG⟩ := hgood v hvB hvR'
      have hvO : v ∉ O := fun h => hvG (mem_union_left _ (mem_union_left _ h))
      have hvs : v ∉ s.image u := fun h => hvG (mem_union_left _ (mem_union_right _ h))
      set u' := Function.update u i v with hu'
      have heq : ∀ j ∈ s, u' j = u j := fun j hj =>
        Function.update_of_ne (fun h : j = i => his (h ▸ hj)) _ _
      have hi : u' i = v := Function.update_self _ _ _
      have himg : (insert i s).image u' = insert v (s.image u) := by
        rw [image_insert, hi, image_congr heq]
      refine ⟨u', ?_, ?_, himg ▸ hind', himg ▸ hsid'⟩
      · rw [coe_insert, Set.injOn_insert (by simpa using his)]
        refine ⟨huinj.congr fun j hj => (heq j hj).symm, fun h => ?_⟩
        obtain ⟨j, hj, hje⟩ := h
        rw [heq j hj, hi] at hje
        exact hvs (mem_image.2 ⟨j, hj, hje⟩)
      · intro j hj
        rcases mem_insert.1 hj with rfl | hj
        · rw [hi]; exact ⟨hv1, hv2, hv3, hvR', hvO⟩
        · rw [heq j hj]; exact hu j hj
  obtain ⟨u, huinj, hu, hind, hsid⟩ := hchoose univ
  set U : Finset ℕ := univ.image u with hU
  have huI : Function.Injective u := fun x y h => huinj (mem_univ x) (mem_univ y) h
  have huX : ∀ i, X ≤ u i ∧ u i ≤ 2 * X := fun i => ⟨(hu i (mem_univ _)).1, (hu i (mem_univ _)).2.1⟩
  have huρ : ∀ i, (u i : ZMod Q) = ρ i := fun i => (hu i (mem_univ _)).2.2.1
  have huR : ∀ i, u i ∉ R := fun i => (hu i (mem_univ _)).2.2.2.1
  have huO : ∀ i, u i ∉ O := fun i => (hu i (mem_univ _)).2.2.2.2
  have huU : ∀ i, u i ∈ U := fun i => mem_image_of_mem _ (mem_univ i)
  set F : Finset ℕ := O ∪ U with hF
  set F' : Finset ℕ := F.erase b with hF'
  have hOX : ∀ x ∈ O, x ≤ O.sup id := fun x hx => le_sup (f := id) hx
  have hFX : ∀ x ∈ F, x ≤ 2 * X := by
    intro x hx
    rcases mem_union.1 hx with h | h
    · have := hOX x h; omega
    · obtain ⟨i, -, rfl⟩ := mem_image.1 h
      exact (huX i).2
  have hFR : ∀ x ∈ F, x ∉ R := by
    intro x hx
    rcases mem_union.1 hx with h | h
    · exact hOR x h
    · obtain ⟨i, -, rfl⟩ := mem_image.1 h
      exact huR i
  have hF'b : ∀ f ∈ F', (f : ZMod Q) ≠ bz := by
    intro f hf h
    obtain ⟨hne, hfF⟩ := mem_erase.1 hf
    rcases mem_union.1 hfF with h' | h'
    · exact hne (hbuniq f h' h)
    · obtain ⟨i, -, rfl⟩ := mem_image.1 h'
      rw [huρ] at h
      exact ((hAmem _).1 (hρA i)).1 h
  have hbU : b ∉ U := by
    intro h
    obtain ⟨i, -, hi⟩ := mem_image.1 h
    exact huO i (hi ▸ hbO)
  have hFc : F.card ≤ O.card + (2 * Q + 2 * O.card) :=
    (card_union_le _ _).trans (Nat.add_le_add_left
      (card_image_le.trans (le_trans (card_univ (α := ι)).le hιc)) _)
  -- the two kinds of auxiliaries
  set com : A → Fin 2 → ℕ := fun a e => u (Sum.inl (a, e)) with hcom
  set res : Ys → Fin 2 → ℕ := fun y e => u (Sum.inr (y, e)) with hres
  set Cm : Finset ℕ := univ.image (fun p : A × Fin 2 => com p.1 p.2) with hCm
  set resN : ℕ → Fin 2 → ℕ := fun y e => if h : y ∈ Ys then res ⟨y, h⟩ e else 0 with hresN
  have hresN' : ∀ (y : Ys) e, resN y e = res y e := by
    intro y e
    simp only [hresN, dite_eq_left y.2, Subtype.coe_eta]
  have hcomCm : ∀ a e, com a e ∈ Cm := fun a e => mem_image.2 ⟨(a, e), mem_univ _, rfl⟩
  have hkey : ∀ p ∈ F', ∀ q ∈ F', ∀ x ∈ O, (p : ZMod Q) + q = bz + cz →
      ∃ (key : ℕ × ℕ) (Y : Finset ℕ), KeyProp w Q R O U Cm Ys resN b c X key ∧ Y ⊆ F ∧
      Y.card + key.1 = w + 1 ∧ key.2 + x = p + q + ∑ y ∈ Y, y := by
    intro p hp q hq x hx hpq
    have hpF := mem_of_mem_erase hp
    have hqF := mem_of_mem_erase hq
    have hxU : x ∉ U := by
      intro h
      obtain ⟨i, -, hi⟩ := mem_image.1 h
      exact huO i (hi ▸ hx)
    have hF'2 : ∀ f ∈ F', f ≤ 2 * X := fun f hf => hFX f (mem_of_mem_erase hf)
    -- no whole group completes a representation
    have noD : ∀ (s k : ℕ), 1 ≤ k → k ≤ w → s ≤ 8 * X →
        (s : ZMod Q) = bz + ((w : ZMod Q) + 1) * cz - (k : ZMod Q) * cz →
        ∀ D : Multiset ℕ, D.card = w + 2 - k →
          (∀ d ∈ D, d ∈ F' ∨ (d ∈ R ∧ (d : ZMod Q) = cz)) → D.sum = s →
          (∀ d ∈ D, d ∈ O ∨ d ∈ U ∨ (d ∈ R ∧ d ≤ 20 * X)) ∧ 2 ≤ D.countP (· ∈ F') := by
      intro s k hk1 hkw hs8 hsz D hDc hD hDs
      constructor
      · intro d hd
        rcases hD d hd with h | h
        · exact (mem_union.1 (mem_of_mem_erase h)).imp_right Or.inl
        · refine Or.inr (Or.inr ⟨h.1, ?_⟩)
          have := Multiset.le_sum_of_mem hd
          omega
      · refine two_old hbc hF'b D (fun d hd => (hD d hd).imp_right And.right) ?_
        rw [hDs, hsz, hDc, Nat.cast_sub (by omega : k ≤ w + 2)]
        push_cast; ring
    have countR : ∀ D : Multiset ℕ, (∀ d ∈ D, d ∈ F' ∨ (d ∈ R ∧ (d : ZMod Q) = cz)) →
        D.countP (· ∈ R) + D.countP (· ∈ F') ≤ D.card := by
      intro D hD
      rw [Multiset.card_eq_countP_add_countP (p := (· ∈ R)) D]
      refine Nat.add_le_add_left ?_ _
      rw [Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter]
      refine Multiset.card_le_card (Multiset.monotone_filter_right D fun d h => ?_)
      exact hFR d (mem_of_mem_erase h)
    have countF : ∀ D : Multiset ℕ, (∀ d ∈ D, d ∈ F) → D.countP (· ∈ R) = 0 := by
      intro D hD
      exact Multiset.countP_eq_zero.2 fun d hd => hFR d (hD d hd)
    by_cases hcase : x ≠ p ∧ x ≠ q
    · -- case 1
      obtain ⟨hxp, hxq⟩ := hcase
      set t : ZMod Q := cz + (x : ZMod Q) with ht'
      set a1 : A := ⟨r1 t, hr1 t⟩ with ha1
      set a2 : A := ⟨r2 t, hr2 t⟩ with ha2
      set v1 := com a1 0 with hv1
      set v2 := com a2 1 with hv2
      have hv12 : v1 ≠ v2 := by
        intro h
        have := huI h
        rw [Sum.inl.injEq, Prod.mk.injEq] at this
        exact absurd this.2 (by decide)
      have hv1F : v1 ∈ F := mem_union_right _ (huU _)
      have hv2F : v2 ∈ F := mem_union_right _ (huU _)
      set s := p + q + v1 + v2 - x with hs
      have hxX : x < X := by have := hOX x hx; omega
      have hv1X : X ≤ v1 ∧ v1 ≤ 2 * X := huX _
      have hv2X : X ≤ v2 ∧ v2 ≤ 2 * X := huX _
      have hsx : s + x = p + q + v1 + v2 := by omega
      have hs8 : s ≤ 8 * X := by
        have := hF'2 p hp
        have := hF'2 q hq
        omega
      have hsz : (s : ZMod Q) = bz + ((w : ZMod Q) + 1) * cz - ((w - 1 : ℕ) : ZMod Q) * cz := by
        have h1 := congrArg (fun n : ℕ => (n : ZMod Q)) hsx
        push_cast at h1
        have h2 : (v1 : ZMod Q) + (v2 : ZMod Q) = t := by
          rw [hv1, hv2, hcom]
          simp only [huρ]
          exact hr12 t
        rw [Nat.cast_sub (by omega : 1 ≤ w), Nat.cast_one]
        rw [ht'] at h2
        linear_combination h1 + hpq + h2
      have hv1Cm : v1 ∈ Cm := hcomCm _ _
      refine ⟨(w - 1, s), {v1, v2}, ⟨Or.inl rfl, hs8, hsz, ?_, fun _ => ?_, fun h => ?_⟩,
        ?_, ?_, ?_⟩
      · intro D hDc hD hDs
        dsimp only at hDc hDs
        obtain ⟨hDm, hD2⟩ := noD s (w - 1) (by omega) (by omega) hs8 hsz D hDc hD hDs
        have hD3 : D.card = 3 := by omega
        set Al : Multiset ℕ := x ::ₘ D with hAl
        set Bl : Multiset ℕ := {p, q, v1, v2} with hBl
        have hBlF : ∀ z ∈ Bl, z ∈ F := by
          intro z hz
          simp only [hBl, Multiset.insert_eq_cons, Multiset.mem_cons,
            Multiset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          exacts [hpF, hqF, hv1F, hv2F]
        have hABmem : ∀ z ∈ Al + Bl, z ∈ O ∨ z ∈ U ∨ (z ∈ R ∧ z ≤ 20 * X) := by
          intro z hz
          rcases Multiset.mem_add.1 hz with h | h
          · rcases Multiset.mem_cons.1 h with rfl | h
            exacts [Or.inl hx, hDm z h]
          · exact (mem_union.1 (hBlF z h)).imp_right Or.inl
        have hABR : (Al + Bl).countP (· ∈ R) ≤ 2 := by
          rw [Multiset.countP_add, countF Bl hBlF, add_zero, hAl,
            Multiset.countP_cons_of_neg _ (hOR x hx)]
          refine (show D.countP (· ∈ R) ≤ 2 from ?_)
          have := countR D hD
          omega
        have hABs : Al.sum = Bl.sum := by
          simp only [hAl, hBl, Multiset.sum_cons, Multiset.insert_eq_cons, Multiset.sum_singleton]
          omega
        have hcount := hind Al Bl (by rw [hAl, Multiset.card_cons]; omega)
          (by rw [hBl]; simp) hABmem hABR hABs
        have hvD : ∀ v ∈ U, v ∈ Bl → v ∈ D := by
          intro v hvU hvB
          have h1 := hcount v hvU
          have h2 : 0 < Al.count v := h1 ▸ Multiset.count_pos.2 hvB
          rcases Multiset.mem_cons.1 (Multiset.count_pos.1 h2) with h | h
          · exact absurd (h ▸ hvU) hxU
          · exact h
        have hv1D := hvD v1 (huU _) (by rw [hBl]; simp)
        have hv2D := hvD v2 (huU _) (by rw [hBl]; simp)
        have hsub : ({v1, v2} : Multiset ℕ) ≤ D := by
          refine (Multiset.le_iff_subset (by simpa using hv12)).2 fun z hz => ?_
          rcases (by simpa using hz : z = v1 ∨ z = v2) with rfl | rfl
          exacts [hv1D, hv2D]
        obtain ⟨E, hE⟩ := Multiset.le_iff_exists_add.1 hsub
        have hEc : E.card = 1 := by
          have := congrArg Multiset.card hE
          rw [Multiset.card_add, hD3] at this
          simp at this
          omega
        obtain ⟨d, hd⟩ := Multiset.card_eq_one.1 hEc
        have hdD : d ∈ D := by
          rw [hE, hd]; exact Multiset.mem_add.2 (Or.inr (Multiset.mem_singleton_self _))
        have hsum2 : x + d = p + q := by
          have := congrArg Multiset.sum hE
          rw [hDs, Multiset.sum_add, hd] at this
          simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at this
          omega
        refine no_pair hind hOS hxU {x, d} {p, q} (by simp) (by simp) (fun z hz => ?_) ?_
          (by simpa using hsum2) (by simp) (by simp [hxp, hxq])
        · simp only [Multiset.insert_eq_cons, Multiset.mem_add, Multiset.mem_cons,
            Multiset.mem_singleton] at hz
          rcases hz with (h | h) | (h | h)
          · exact Or.inl (h ▸ hx)
          · exact h ▸ hDm d hdD
          · exact h ▸ (mem_union.1 hpF).imp_right Or.inl
          · exact h ▸ (mem_union.1 hqF).imp_right Or.inl
        · rw [Multiset.countP_add, countF {p, q} (by simp [hpF, hqF]), add_zero,
            Multiset.countP_eq_card_filter]
          exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans (by simp)
      · refine ⟨{p, q, v1, v2}, {x}, v1, ?_, by simp, by simp, ?_, by simpa using hx, hv1Cm,
          by simp⟩
        · simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
          omega
        · intro z hz
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          exacts [hpF, hqF, hv1F, hv2F]
      · dsimp only at h; omega
      · intro z hz
        rcases (by simpa using hz : z = v1 ∨ z = v2) with rfl | rfl
        exacts [hv1F, hv2F]
      · rw [card_pair hv12]; omega
      · rw [sum_pair hv12]; dsimp only; omega
    · -- cases 2 and 3: `x` cancels against `p` or `q`
      obtain ⟨y, hy, hyx⟩ : ∃ y ∈ F', p + q = x + y ∧ x ∈ F' := by
        rcases (by omega : x = p ∨ x = q) with h | h
        · exact ⟨q, hq, by omega, h ▸ hp⟩
        · exact ⟨p, hp, by omega, h ▸ hq⟩
      obtain ⟨hpqx, hxF'⟩ := hyx
      have hyF := mem_of_mem_erase hy
      have hyb : y ≠ b := (mem_erase.1 hy).1
      have hxyz : (x : ZMod Q) + (y : ZMod Q) = bz + cz := by
        have := congrArg (fun n : ℕ => (n : ZMod Q)) hpqx
        push_cast at this
        linear_combination hpq - this
      -- the common part
      have finish : ∀ (k : ℕ) (Yaux : Finset ℕ), (k = w - 1 ∨ k = w - 2) → Yaux ⊆ U →
          Yaux.card + k = w → ∀ s, s = y + b + ∑ z ∈ Yaux, z → s ≤ 8 * X →
          (s : ZMod Q) = bz + ((w : ZMod Q) + 1) * cz - (k : ZMod Q) * cz →
          (∀ D : Multiset ℕ, D.card = w + 2 - k →
            (∀ d ∈ D, d ∈ F' ∨ (d ∈ R ∧ (d : ZMod Q) = cz)) → D.sum ≠ s) ∧
          insert b Yaux ⊆ F ∧ (insert b Yaux).card + k = w + 1 ∧
          s + x = p + q + ∑ z ∈ insert b Yaux, z := by
        intro k Yaux hk hYU hYc s hs hs8 hsz
        have hbY : b ∉ Yaux := fun h => hbU (hYU h)
        refine ⟨fun D hDc hD hDs => ?_,
          insert_subset (mem_union_left _ hbO) (hYU.trans subset_union_right), ?_, ?_⟩
        swap
        · rw [card_insert_of_notMem hbY]; omega
        swap
        · rw [sum_insert hbY]; omega
        obtain ⟨hDm, hD2⟩ := noD s k (by omega) (by omega) hs8 hsz D hDc hD hDs
        set Bl : Multiset ℕ := y ::ₘ b ::ₘ Yaux.val with hBl
        have hBlF : ∀ z ∈ Bl, z ∈ F := by
          intro z hz
          rw [hBl, Multiset.mem_cons, Multiset.mem_cons] at hz
          rcases hz with rfl | rfl | h
          exacts [hyF, mem_union_left _ hbO, mem_union_right _ (hYU h)]
        have hBlc : Bl.card = Yaux.card + 2 := by simp [hBl]
        have hABmem : ∀ z ∈ D + Bl, z ∈ O ∨ z ∈ U ∨ (z ∈ R ∧ z ≤ 20 * X) := by
          intro z hz
          rcases Multiset.mem_add.1 hz with h | h
          exacts [hDm z h, (mem_union.1 (hBlF z h)).imp_right Or.inl]
        have hABR : (D + Bl).countP (· ∈ R) ≤ 2 := by
          rw [Multiset.countP_add, countF Bl hBlF, add_zero]
          have := countR D hD
          omega
        have hYval : Yaux.val.sum = ∑ z ∈ Yaux, z := by
          rw [Finset.sum_eq_multiset_sum, Multiset.map_id']
        have hBls : Bl.sum = s := by
          rw [hBl, Multiset.sum_cons, Multiset.sum_cons, hYval, hs, add_assoc]
        have hcount := hind D Bl (by omega) (by omega) hABmem hABR (by rw [hDs, hBls])
        have hsub : Yaux.val ≤ D := by
          refine (Multiset.le_iff_subset Yaux.nodup).2 fun z hz => ?_
          have h1 := hcount z (hYU hz)
          have h2 : z ∈ Bl := by
            rw [hBl]
            exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hz)
          exact Multiset.count_pos.1 (h1 ▸ Multiset.count_pos.2 h2)
        obtain ⟨E, hE⟩ := Multiset.le_iff_exists_add.1 hsub
        have hEc : E.card = 2 := by
          have := congrArg Multiset.card hE
          rw [Multiset.card_add, Finset.card_val] at this
          omega
        have hED : ∀ z ∈ E, z ∈ D := fun z hz => hE ▸ Multiset.mem_add.2 (Or.inr hz)
        have hEs : ({y, b} : Multiset ℕ).sum = E.sum := by
          have := congrArg Multiset.sum hE
          rw [hDs, Multiset.sum_add, hYval, hs] at this
          simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
          omega
        have hbE : b ∉ E := by
          intro h
          rcases hD b (hED b h) with h' | h'
          · exact (mem_erase.1 h').1 rfl
          · exact hOR b hbO h'.1
        refine no_pair hind hOS hbU {y, b} E (by simp) hEc (fun z hz => ?_) ?_ hEs (by simp) hbE
        · rcases Multiset.mem_add.1 hz with h | h
          · rcases (by simpa using h : z = y ∨ z = b) with rfl | rfl
            exacts [(mem_union.1 hyF).imp_right Or.inl, Or.inl hbO]
          · exact hDm z (hED z h)
        · have hybF : ∀ z ∈ ({y, b} : Multiset ℕ), z ∈ F := by
            intro z hz
            rcases (by simpa using hz : z = y ∨ z = b) with rfl | rfl
            exacts [hyF, mem_union_left _ hbO]
          rw [Multiset.countP_add, countF {y, b} hybF, zero_add, Multiset.countP_eq_card_filter]
          exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans hEc.le
      have hbX : b < X := by have := hOX b hbO; omega
      have hyX : y ≤ 2 * X := hF'2 y hy
      by_cases hyr : (y : ZMod Q) = r0
      · -- case 3
        have hyYs : y ∈ Ys := by
          refine mem_filter.2 ⟨mem_erase.2 ⟨hyb, ?_⟩, hyr⟩
          rcases mem_union.1 hyF with h | h
          · exact h
          · obtain ⟨i, -, rfl⟩ := mem_image.1 h
            rw [huρ] at hyr
            exact absurd hyr ((hAmem _).1 (hρA i)).2.2
        set yy : Ys := ⟨y, hyYs⟩ with hyy
        set v1 := res yy 0 with hv1
        set v2 := res yy 1 with hv2
        have hv12 : v1 ≠ v2 := by
          intro h
          have := huI h
          rw [Sum.inr.injEq, Prod.mk.injEq] at this
          exact absurd this.2 (by decide)
        have hv1X : X ≤ v1 ∧ v1 ≤ 2 * X := huX _
        have hv2X : X ≤ v2 ∧ v2 ≤ 2 * X := huX _
        set s := y + b + v1 + v2 with hs
        have hs8 : s ≤ 8 * X := by omega
        have hsz : (s : ZMod Q) = bz + ((w : ZMod Q) + 1) * cz - ((w - 2 : ℕ) : ZMod Q) * cz := by
          have h2 : (v1 : ZMod Q) + (v2 : ZMod Q) = bz + cz := by
            rw [hv1, hv2, hres]
            simp only [huρ, hρ, Sum.elim_inr, ite_eq_left, one_ne_zero, ite_false]
            exact hr12 _
          rw [hs, Nat.cast_sub (by omega : 2 ≤ w)]
          push_cast
          rw [← hbz]
          rw [hr0] at hyr
          linear_combination hyr + h2
        obtain ⟨h1, h2, h3, h4⟩ := finish (w - 2) {v1, v2} (Or.inr rfl)
          (by
            intro z hz
            rcases (by simpa using hz : z = v1 ∨ z = v2) with rfl | rfl <;> exact huU _)
          (by rw [card_pair hv12]; omega) s (by rw [sum_pair hv12]; omega) hs8 hsz
        exact ⟨(w - 2, s), insert b {v1, v2}, ⟨Or.inr rfl, hs8, hsz, h1,
          fun h => by dsimp only at h; omega, fun _ => ⟨y, hyYs, by
            show s = y + b + resN y 0 + resN y 1
            rw [show resN y 0 = v1 from hresN' yy 0, show resN y 1 = v2 from hresN' yy 1]⟩⟩,
          h2, h3, h4⟩
      · -- case 2
        set t : ZMod Q := 2 * cz - (y : ZMod Q) with ht'
        have htA : t ∈ A := by
          refine (hAmem _).2 ⟨fun h => hyr ?_, fun h => ?_, fun h => ?_⟩
          · rw [hr0]; rw [ht'] at h; linear_combination -h
          · have hyc : (y : ZMod Q) = cz := by rw [ht'] at h; linear_combination -h
            have hxb : (x : ZMod Q) = bz := by linear_combination hxyz - hyc
            exact hF'b x hxF' hxb
          · have : (y : ZMod Q) = bz := by rw [ht', hr0] at h; linear_combination -h
            exact hF'b y hy this
        set v := com ⟨t, htA⟩ 0 with hv
        have hvX : X ≤ v ∧ v ≤ 2 * X := huX _
        set s := y + b + v with hs
        have hs8 : s ≤ 8 * X := by omega
        have hsz : (s : ZMod Q) = bz + ((w : ZMod Q) + 1) * cz - ((w - 1 : ℕ) : ZMod Q) * cz := by
          have h2 : (v : ZMod Q) = t := by
            rw [hv, hcom]
            simp only [huρ, hρ, Sum.elim_inl]
          rw [hs, Nat.cast_sub (by omega : 1 ≤ w)]
          push_cast
          rw [← hbz, h2, ht']
          ring
        obtain ⟨h1, h2, h3, h4⟩ := finish (w - 1) {v} (Or.inl rfl)
          (by simpa using huU _) (by rw [card_singleton]; omega) s (by rw [sum_singleton])
          hs8 hsz
        refine ⟨(w - 1, s), insert b {v}, ⟨Or.inl rfl, hs8, hsz, h1, fun _ => ?_,
          fun h => by dsimp only at h; omega⟩, h2, h3, h4⟩
        refine ⟨{y, b, v}, 0, v, ?_, ?_, by simp, ?_, by simp, hcomCm _ _, by simp⟩
        · simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
            Multiset.sum_zero, add_zero]
          omega
        · simp
        · intro z hz
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          exacts [hyF, mem_union_left _ hbO, mem_union_right _ (huU _)]
  have hYO : ∀ y ∈ Ys, y ∈ O ∧ y ≠ b := by
    intro y hy
    have h := mem_erase.1 (mem_filter.1 hy).1
    exact ⟨h.2, h.1⟩
  have hXO : ∀ x ∈ O, x < X := fun x hx => by have := hOX x hx; omega
  refine ⟨X, U, Cm, Ys, resN, by omega, ?_, card_image_le.trans (le_trans (card_univ (α := ι)).le hιc),
    hkey⟩
  refine ⟨hw, by omega, hbc, hbO, hOR, hOS, hXO, hXJ, fun z hz => ?_, fun z hz => ?_,
    fun z hz => ?_, fun z hz => ?_, hYO, fun y hy e => ?_, fun y hy y' hy' e e' h => ?_,
    hF'b, hind, hsid⟩
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hz; exact huX i
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hz; exact huR i
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hz; exact huO i
  · obtain ⟨p, -, rfl⟩ := mem_image.1 hz; exact huU _
  · rw [show resN y e = res ⟨y, hy⟩ e from hresN' ⟨y, hy⟩ e]
    refine ⟨huU _, fun h => ?_⟩
    obtain ⟨p, -, hp⟩ := mem_image.1 h
    exact Sum.inl_ne_inr (huI hp)
  · rw [show resN y e = res ⟨y, hy⟩ e from hresN' ⟨y, hy⟩ e,
      show resN y' e' = res ⟨y', hy'⟩ e' from hresN' ⟨y', hy'⟩ e'] at h
    have := Prod.mk.inj (Sum.inr.inj (huI h))
    exact ⟨congrArg Subtype.val this.1, this.2⟩

end ErdosNathansonSimultaneousOrders

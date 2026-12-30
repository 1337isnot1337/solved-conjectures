import Conjectures.ErdosNathansonSimultaneousOrders.Stage
import Conjectures.ErdosNathansonSimultaneousOrders.StageAux
import Conjectures.ErdosNathansonSimultaneousOrders.StageGroups
import Conjectures.ErdosNathansonSimultaneousOrders.StageShift

/-!
# The stage lemma (`stage.md`)
-/

namespace ErdosNathansonSimultaneousOrders

open Finset Filter

/-- A finite set of `j` members gives a representation with distinct summands. -/
lemma dsumRep_of_finset {A : Set ℕ} {j n : ℕ} (S : Finset ℕ) (hA : ∀ x ∈ S, x ∈ A)
    (hc : S.card = j) (hs : ∑ x ∈ S, x = n) : DSumRep A j n := by
  refine ⟨S.orderEmbOfFin hc, (S.orderEmbOfFin hc).injective,
    fun i => hA _ (S.orderEmbOfFin_mem hc i), ?_⟩
  rw [← hs]
  conv_rhs => rw [← S.image_orderEmbOfFin_univ hc]
  rw [sum_image (S.orderEmbOfFin hc).injective.injOn]

/-- Summing along the increasing enumeration of a finset. -/
lemma sum_orderEmb {m n : ℕ} (s : Finset (Fin m)) (h : s.card = n) (f : Fin m → ℕ) :
    ∑ k, f (s.orderEmbOfFin h k) = ∑ i ∈ s, f i := by
  conv_rhs => rw [← s.image_orderEmbOfFin_univ h]
  rw [sum_image (s.orderEmbOfFin h).injective.injOn]

set_option maxHeartbeats 1000000 in
/-- One stage of the construction: finitely many new labels and a thinned sparse set give a basis
of order `w + 1` with distinct summands, omit a large `n` from the order `w + 2` sumset once `b` is
removed, and provide the shifts for finite deletions. -/
theorem stage {w : ℕ} (hw : 3 ≤ w) {α : ℝ} (hα : 0 < α) (hα1 : ((w - 1 : ℕ) : ℝ) * α < 1)
    {P R : Set ℕ} (hP : P.Infinite) (hPp : ∀ p ∈ P, p.Prime) (hS : Sparse w α P R)
    (O : Finset ℕ) (hOR : ∀ x ∈ O, x ∉ R) (hOS : Sidon (↑O ∪ R))
    {Q : ℕ} (hQ : Admissible P Q) (hQ7 : 7 ≤ Q) (hcl : ∀ r < Q, ∃ x ∈ O, x % Q = r)
    {b : ℕ} (hbO : b ∈ O) (hb : ∀ x ∈ O, x % Q = b % Q → x = b) {c : ℕ} (hc : c % Q ≠ b % Q)
    {N : ℕ} (hcov : ∀ n ≥ N, DSumRep (↑O ∪ (R ∩ cls Q c)) (w + 1) n) (M n0 : ℕ) :
    ∃ n W R', n0 < n ∧ M < n ∧ (∀ x ∈ O, x < n) ∧ StageOut w α P R O Q c b N M n W R' := by
  classical
  have : NeZero Q := ⟨by omega⟩
  set bz : ZMod Q := (b : ZMod Q) with hbz
  set cz : ZMod Q := (c : ZMod Q) with hcz
  have hbc : cz ≠ bz := fun h => hc ((ZMod.natCast_eq_natCast_iff' _ _ _).1 h)
  have hclass : ∀ x : ℕ, x ∈ cls Q c ↔ (x : ZMod Q) = cz := fun x =>
    (ZMod.natCast_eq_natCast_iff' x c Q).symm
  have hα2 : α < 1 / 2 := by
    have h2 : (2 : ℝ) ≤ ((w - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ w - 1)
    have := mul_le_mul_of_nonneg_right h2 hα.le
    linarith
  have hthin : Thin R α := by
    obtain ⟨C, hC⟩ := hS.growth
    exact ⟨max C 0, le_max_right _ _, fun X => (hC X).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))⟩
  set K := labelBound w Q O.card with hK
  obtain ⟨L, hL, J, hLJ, hthinning⟩ :=
    thinning hw hP hPp hS hQ (c := c) K (max M (max N (2 * O.sup id)) + 1)
  obtain ⟨X, U, Cm, Ys, res, hX, hBase, hUc, hkey⟩ := exists_base hw hα hα2 hthin O hOR hOS hQ7
    hbO hb hc J (M + n0 + L + 2 * O.sup id)
  have hOsup : ∀ x ∈ O, x ≤ O.sup id := fun x hx => le_sup (f := id) hx
  have hOX := hBase.hOX
  have hJX := hBase.hJX
  have hUX := hBase.hUX
  have hUO := hBase.hUO
  have hF'b := hBase.hF'b
  set F := O ∪ U with hF
  set F' := F.erase b with hF'
  have hFX : ∀ x ∈ F, x ≤ 2 * X := by
    intro x hx
    rcases mem_union.1 hx with h | h
    exacts [(hOX x h).le.trans (by omega), (hUX x h).2]
  have hFc : F.card ≤ O.card + (2 * Q + 2 * O.card) :=
    (card_union_le _ _).trans (Nat.add_le_add_left hUc _)
  -- the groups for all triples needing a repair
  set T3 : Finset (ℕ × ℕ × ℕ) :=
    (F' ×ˢ F' ×ˢ O).filter (fun t => (t.1 : ZMod Q) + t.2.1 = bz + cz) with hT3
  have hkey' : ∀ t ∈ T3, ∃ (key : ℕ × ℕ) (Y : Finset ℕ),
      KeyProp w Q R O U Cm Ys res b c X key ∧ Y ⊆ F ∧ Y.card + key.1 = w + 1 ∧
      key.2 + t.2.2 = t.1 + t.2.1 + ∑ y ∈ Y, y := by
    intro t ht
    obtain ⟨h, hpq⟩ := mem_filter.1 ht
    rw [mem_product, mem_product] at h
    exact hkey t.1 h.1 t.2.1 h.2.1 t.2.2 h.2.2 hpq
  choose! keyOf Yof hKP hYF hYc hYs using hkey'
  set Keys := T3.image keyOf with hKeys
  have hKeysP : ∀ key ∈ Keys, KeyProp w Q R O U Cm Ys res b c X key := by
    intro key h
    obtain ⟨t, ht, rfl⟩ := mem_image.1 h
    exact hKP t ht
  have hKeysc : Keys.card ≤ (O.card + (2 * Q + 2 * O.card)) ^ 2 * O.card := by
    refine card_image_le.trans ((card_filter_le _ _).trans ?_)
    rw [card_product, card_product, ← mul_assoc, sq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
      ((card_erase_le).trans hFc) ((card_erase_le).trans hFc))
  obtain ⟨n, Pn, hn0, hXn, hJn, hnz, hPn, hPS, hPc, hPgroup, hPomit⟩ :=
    exists_stage_groups hBase hα hα1 hthin Keys hKeysP (10 * w * (X + J + M + n0 + L))
  have hbig : 10 * (X + J + M + n0 + L) ≤ 10 * w * (X + J + M + n0 + L) :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
  have hwX : 2 * w * (2 * X) ≤ 10 * w * (X + J + M + n0 + L) := by
    have e : 10 * w * (X + J + M + n0 + L) = 2 * w * (2 * X) +
        (6 * (w * X) + 10 * w * (J + M + n0 + L)) := by ring
    omega
  set RJ := (range (J + 1)).filter (· ∈ R) with hRJ
  have hRJmem : ∀ x, x ∈ RJ ↔ x ≤ J ∧ x ∈ R := by
    intro x; rw [hRJ, mem_filter, mem_range, Nat.lt_succ_iff]
  set G := F ∪ RJ ∪ Pn with hG
  have hOG : O ⊆ G := fun x hx => mem_union_left _ (mem_union_left _ (mem_union_left _ hx))
  obtain ⟨a1, a2, Z, ha12, ha1, ha2, ha1R, ha2R, hZ, hGZ, hGZS, hZc, hshift⟩ :=
    exists_shift hthin hα.le (by linarith) O G hOG hPS w (4 * n)
  set Z' := insert a1 (insert a2 Z) with hZ'
  set W := U ∪ Pn ∪ Z' with hW
  set D := O ∪ W with hD
  have hZ'big : ∀ z ∈ Z', 4 * n < z ∧ z ∉ R := by
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact ⟨ha1, ha1R⟩
    rcases mem_insert.1 hz with rfl | hz
    exacts [⟨ha2, ha2R⟩, hZ z hz]
  have hZ'c : Z'.card ≤ 2 + (w + 2) * 2 ^ (O.card + 2) * (w + 3) := by
    have h1 := card_insert_le a1 (insert a2 Z)
    have h2 := card_insert_le a2 Z
    have h3 : 2 ^ (O.card + 2) * (w + 2) * (w + 3) = (w + 2) * 2 ^ (O.card + 2) * (w + 3) := by ring
    rw [hZ']
    omega
  have hPc' : Pn.card ≤ O.card * (O.card + (2 * Q + 2 * O.card)) ^ 2 * w := by
    refine hPc.trans (Nat.mul_le_mul_right _ (hKeysc.trans (le_of_eq (mul_comm _ _))))
  have hWc : W.card ≤ (O.card + (2 * Q + 2 * O.card)) +
      O.card * (O.card + (2 * Q + 2 * O.card)) ^ 2 * w +
      (2 + (w + 2) * 2 ^ (O.card + 2) * (w + 3)) := by
    refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add ?_ hPc')) hZ'c)
    omega
  have hDR : ∀ x ∈ D, x ∉ R := by
    intro x hx
    rcases mem_union.1 hx with h | h
    · exact hOR x h
    rcases mem_union.1 h with h | h
    swap
    · exact (hZ'big x h).2
    rcases mem_union.1 h with h | h
    exacts [hBase.hUR x h, (hPn x h).2.2.2.1]
  have hDRJ : G ∪ Z' = D ∪ RJ := by
    ext x
    simp only [hG, hD, hW, hF, mem_union]
    tauto
  -- the finitely many forbidden sums
  set Λ : Finset (ℕ × ℕ) := (Icc 1 w).biUnion fun j =>
    ((Fintype.piFinset fun _ : Fin (w + 2 - j) => F').image fun q => (j, n - ∑ i, q i)).filter
      fun p => p.1 = w → (p.2 : ZMod Q) = (w : ZMod Q) * cz with hΛ
  have hqsum : ∀ (j : ℕ) (q : Fin (w + 2 - j) → ℕ), 1 ≤ j → (∀ i, q i ∈ F') →
      ∑ i, q i ≤ 2 * w * (2 * X) := by
    intro j q hj hq
    refine (sum_le_card_nsmul _ _ (2 * X) fun i _ => hFX _ (mem_of_mem_erase (hq i))).trans ?_
    rw [card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have hΛc : Λ.card ≤ w * (O.card + (2 * Q + 2 * O.card) + 1) ^ (w + 1) := by
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _
      ((O.card + (2 * Q + 2 * O.card) + 1) ^ (w + 1)) fun j hj => ?_).trans ?_)
    · refine (card_filter_le _ _).trans (card_image_le.trans ?_)
      rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
      have h1 : F'.card ≤ O.card + (2 * Q + 2 * O.card) + 1 :=
        (card_erase_le.trans hFc).trans (Nat.le_succ _)
      exact (Nat.pow_le_pow_left h1 _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by have := (mem_Icc.1 hj).1; omega))
    · rw [Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]
  have hData : Data w K J R D Λ := by
    refine ⟨?_, ?_, ?_, ?_, fun p hp => ?_⟩
    · have e : D = F ∪ Pn ∪ Z' := by
        rw [hD, hW, hF, union_assoc U, ← union_assoc O U, ← union_assoc]
      have h1 := card_union_le (F ∪ Pn) Z'
      have h2 := card_union_le F Pn
      rw [e, hK, labelBound]
      omega
    · exact Set.disjoint_left.2 fun x hx => hDR x hx
    · refine hGZS.mono ?_
      rw [hDRJ]
      intro x hx
      rw [coe_union]
      exact hx.imp_right fun h => (hRJmem x).2 ⟨h.2, h.1⟩
    · rw [hK, labelBound]
      omega
    · obtain ⟨j, hj, h⟩ := mem_biUnion.1 hp
      obtain ⟨h, -⟩ := mem_filter.1 h
      obtain ⟨q, hq, rfl⟩ := mem_image.1 h
      rw [mem_Icc] at hj
      refine ⟨hj.1, hj.2, ?_⟩
      have h1 := hqsum j q hj.1 (Fintype.mem_piFinset.1 hq)
      have h2 : w * J + 2 * w * (2 * X) < n := by
        refine lt_of_le_of_lt ?_ hn0
        have e : 10 * w * (X + J + M + n0 + L) = w * J + 2 * w * (2 * X) +
            (6 * (w * X) + 9 * (w * J) + 10 * w * (M + n0 + L)) := by ring
        omega
      dsimp only
      omega
  obtain ⟨R', hR'R, hkeep, hR'S, hR'sid, hnone, hcover⟩ := hthinning D Λ hData
  have hOn : ∀ x ∈ O, x < n := fun x hx => (hOX x hx).trans hXn
  refine ⟨n, W, R', by omega, by omega, hOn, ?_⟩
  have hFD : ∀ x ∈ F, x ∈ D := by
    intro x hx
    rcases mem_union.1 hx with h | h
    exacts [mem_union_left _ h, mem_union_right _ (mem_union_left _ (mem_union_left _ h))]
  have hPD : ∀ x ∈ Pn, x ∈ D := fun x hx =>
    mem_union_right _ (mem_union_left _ (mem_union_right _ hx))
  have hDcoe : ∀ x, x ∈ (↑D : Set ℕ) → x ∈ (↑O ∪ ↑W ∪ (R' ∩ cls Q c) : Set ℕ) := by
    intro x hx
    rw [hD, coe_union] at hx
    exact Or.inl hx
  refine
    { card := ?_
      new := fun x hx => ?_
      sub := hR'R
      keep := fun x hx => hkeep ⟨hx.1, le_trans (Set.mem_Iic.1 hx.2) (by omega)⟩
      sidon := by rw [← coe_union, ← hD]; exact hR'sid
      sparse := hR'S
      cover := fun m hm => ?_
      omit_n := ?_
      shift := ?_ }
  · rw [← hK, hK, labelBound]
    omega
  · rcases mem_union.1 hx with h | h
    swap
    · have h1 := hZ'big x h
      refine ⟨by omega, fun hO => ?_, h1.2⟩
      have := hOn x hO
      omega
    rcases mem_union.1 h with h | h
    · have := (hUX x h).1
      exact ⟨by omega, hUO x h, hBase.hUR x h⟩
    · have h1 := hPn x h
      refine ⟨by omega, fun hO => ?_, h1.2.2.2.1⟩
      have := hOX x hO
      have := h1.2.1
      omega
  · -- every `m ≥ N` is a sum of `w + 1` distinct elements
    rcases le_or_gt m L with hmL | hmL
    · obtain ⟨x, hinj, hx, hsum⟩ := hcov m hm
      refine ⟨x, hinj, fun i => ?_, hsum⟩
      have hle : x i ≤ m := hsum ▸ single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ i)
      rcases hx i with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨hkeep ⟨h.1, Set.mem_Iic.2 (hle.trans hmL)⟩, h.2⟩
    obtain ⟨x0, hx0, hx0r⟩ := hcl ((m : ZMod Q) - (w : ZMod Q) * cz).val (ZMod.val_lt _)
    have hx0z : (x0 : ZMod Q) = (m : ZMod Q) - (w : ZMod Q) * cz := by
      rw [← ZMod.natCast_mod, hx0r, ZMod.natCast_rightInverse]
    have hx0s := hOsup x0 hx0
    set z := m - x0 with hz
    have hmz : m = z + x0 := by omega
    have hzc : (z : ZMod Q) = (w : ZMod Q) * cz := by
      rw [hz, Nat.cast_sub (by omega), hx0z]
      ring
    have hLz : L ≤ 2 * z := by omega
    by_cases hcase : ∀ q ∈ Λ, q.1 = w → z ≠ q.2
    · have hzmod : z ≡ w * c [MOD Q] := by
        rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ← hcz, hzc]
      obtain ⟨y, hyinj, hy, hysum⟩ := hcover z hLz hzmod hcase
      have hx0y : x0 ∉ univ.image y := by
        intro h
        obtain ⟨i, -, hi⟩ := mem_image.1 h
        exact hOR x0 hx0 (hi ▸ hR'R (hy i).1)
      refine dsumRep_of_finset (insert x0 (univ.image y)) (fun v hv => ?_) ?_ ?_
      · rcases mem_insert.1 hv with rfl | hv
        · exact Or.inl (Or.inl hx0)
        · obtain ⟨i, -, rfl⟩ := mem_image.1 hv
          exact Or.inr (hy i)
      · rw [card_insert_of_notMem hx0y, card_image_of_injective _ hyinj, card_univ,
          Fintype.card_fin]
      · rw [sum_insert hx0y, sum_image hyinj.injOn, hysum]
        omega
    · push Not at hcase
      obtain ⟨p, hp, hpw, hzp⟩ := hcase
      obtain ⟨j, hj, h⟩ := mem_biUnion.1 hp
      obtain ⟨h, -⟩ := mem_filter.1 h
      obtain ⟨q, hq, rfl⟩ := mem_image.1 h
      obtain rfl : j = w := hpw
      have hq' := Fintype.mem_piFinset.1 hq
      have h2 : j + 2 - j = 2 := by omega
      set q0 := q ⟨0, by omega⟩ with hq0
      set q1 := q ⟨1, by omega⟩ with hq1
      have hqs : ∑ i, q i = q0 + q1 := by
        rw [← (finCongr h2.symm).sum_comp q, Fin.sum_univ_two]
        rfl
      dsimp only at hzp
      rw [hqs] at hzp
      have h01 : q0 + q1 < n := by
        have := hFX _ (mem_of_mem_erase (hq' ⟨0, by omega⟩))
        have := hFX _ (mem_of_mem_erase (hq' ⟨1, by omega⟩))
        rw [← hq0] at *
        rw [← hq1] at *
        omega
      have hpq : (q0 : ZMod Q) + q1 = bz + cz := by
        have : (z : ZMod Q) = (n : ZMod Q) - ((q0 : ZMod Q) + q1) := by
          rw [hzp, Nat.cast_sub h01.le, Nat.cast_add]
        rw [hzc, hnz] at this
        linear_combination this
      have ht : (q0, q1, x0) ∈ T3 :=
        mem_filter.2 ⟨mem_product.2 ⟨hq' _, mem_product.2 ⟨hq' _, hx0⟩⟩, hpq⟩
      set t := (q0, q1, x0) with htd
      obtain ⟨Gk, hGP, hGc, hGs⟩ := hPgroup (keyOf t) (mem_image_of_mem _ ht)
      have hdis : Disjoint (Yof t) Gk := by
        refine disjoint_left.2 fun v hv hv' => ?_
        have := hFX v (hYF t ht hv)
        have := (hPn v (hGP hv')).2.1
        omega
      refine dsumRep_of_finset (Yof t ∪ Gk) (fun v hv => ?_) ?_ ?_
      · rcases mem_union.1 hv with hv | hv
        exacts [hDcoe v (hFD v (hYF t ht hv)), hDcoe v (hPD v (hGP hv))]
      · rw [card_union_of_disjoint hdis, hGc, hYc t ht]
      · rw [sum_union hdis]
        have h1 : (keyOf t).2 + x0 = q0 + q1 + ∑ y ∈ Yof t, y := hYs t ht
        omega
  · -- `n` is not a sum of `w + 2` elements once `b` is removed
    rintro ⟨x, hx, hsum⟩
    have hcases : ∀ i, x i ∈ F' ∨ x i ∈ Pn ∨ (x i ∈ R' ∧ (x i : ZMod Q) = cz) := by
      intro i
      obtain ⟨h, hxb⟩ := hx i
      rw [Set.mem_singleton_iff] at hxb
      have hle : x i ≤ n := hsum ▸ single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ i)
      rcases h with (h | h) | h
      · exact Or.inl (mem_erase.2 ⟨hxb, mem_union_left _ h⟩)
      · rcases mem_union.1 h with h | h
        swap
        · have := (hZ'big _ h).1
          omega
        rcases mem_union.1 h with h | h
        exacts [Or.inl (mem_erase.2 ⟨hxb, mem_union_right _ h⟩), Or.inr (Or.inl h)]
      · exact Or.inr (Or.inr ⟨h.1, (hclass _).1 h.2⟩)
    by_cases hPx : ∃ i, x i ∈ Pn
    · exact hPomit x (fun i => (hcases i).imp_right (Or.imp_right
        fun h => ⟨hR'R h.1, h.2⟩)) hPx hsum
    have hcases' : ∀ i, x i ∉ F' → x i ∈ R' ∧ (x i : ZMod Q) = cz := by
      intro i hi
      rcases hcases i with h | h | h
      exacts [(hi h).elim, (hPx ⟨i, h⟩).elim, h]
    set T := univ.filter fun i => x i ∉ F' with hTdef
    have hTc : Tᶜ = univ.filter fun i => x i ∈ F' := by
      ext i
      simp [hTdef]
    have htwo : 2 ≤ Tᶜ.card := by
      set Dm : Multiset ℕ := univ.val.map x with hDm
      have h := two_old (b := bz) (c := cz) hbc (F := F') (fun f hf => hF'b f hf) Dm
        (fun d hd => by
          obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hd
          rcases hcases i with h | h | h
          exacts [Or.inl h, (hPx ⟨i, h⟩).elim, Or.inr h.2])
        (by
          have e1 : Dm.sum = n := hsum
          have e2 : Dm.card = w + 2 := by simp [hDm]
          rw [e1, e2, hnz]
          push_cast
          ring)
      rw [hDm, Multiset.countP_map] at h
      rw [hTc]
      exact h
    have hTw : T.card ≤ w := by
      have := card_add_card_compl T
      rw [Fintype.card_fin] at this
      omega
    set j := T.card with hj
    have hjc : Tᶜ.card = w + 2 - j := by
      rw [card_compl, Fintype.card_fin]
    set q : Fin (w + 2 - j) → ℕ := fun k => x (Tᶜ.orderEmbOfFin hjc k) with hq
    have hqF : ∀ k, q k ∈ F' := by
      intro k
      have := Tᶜ.orderEmbOfFin_mem hjc k
      by_contra h
      exact mem_compl.1 this (mem_filter.2 ⟨mem_univ _, h⟩)
    have hsplit : ∑ i ∈ T, x i + ∑ k, q k = n := by
      rw [hq, sum_orderEmb Tᶜ hjc x, sum_add_sum_compl, hsum]
    have hj1 : 1 ≤ j := by
      by_contra h
      have h0 : T = ∅ := card_eq_zero.1 (by omega)
      have hxF : ∀ i, x i ∈ F' := by
        intro i
        by_contra hi
        have : i ∈ T := mem_filter.2 ⟨mem_univ _, hi⟩
        simp [h0] at this
      have h1 : ∑ i, x i ≤ 2 * w * (2 * X) := by
        refine (sum_le_card_nsmul _ _ (2 * X) fun i _ => hFX _ (mem_of_mem_erase (hxF i))).trans ?_
        rw [card_univ, Fintype.card_fin, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    have hy : ∀ k, x (T.orderEmbOfFin hj.symm k) ∈ R' ∩ cls Q c := by
      intro k
      have := (mem_filter.1 (T.orderEmbOfFin_mem hj.symm k)).2
      exact ⟨(hcases' _ this).1, (hclass _).2 (hcases' _ this).2⟩
    have hysum : ∑ k, x (T.orderEmbOfFin hj.symm k) = n - ∑ k, q k := by
      rw [sum_orderEmb T hj.symm x]
      omega
    have hΛm : (j, n - ∑ k, q k) ∈ Λ := by
      refine mem_biUnion.2 ⟨j, mem_Icc.2 ⟨hj1, hTw⟩, mem_filter.2 ⟨mem_image.2
        ⟨q, Fintype.mem_piFinset.2 hqF, rfl⟩, fun h => ?_⟩⟩
      change j = w at h
      dsimp only
      rw [← hysum, Nat.cast_sum, sum_congr rfl fun k _ => (hclass _).1 (hy k).2, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul, h]
    exact hnone _ hΛm ⟨_, hy, hysum⟩
  · refine ⟨a1, mem_union_right _ (mem_insert_self _ _), a2,
      mem_union_right _ (mem_insert_of_mem (mem_insert_self _ _)), ha12, by omega, by omega,
      fun I hI hne hcard => ?_⟩
    obtain ⟨H, hH1, hH2⟩ := hshift I hI hne hcard
    exact ⟨H, hH1, fun i => ⟨fun v hv => mem_union_right _
      (mem_insert_of_mem (mem_insert_of_mem ((hH2 i).1 hv))), (hH2 i).2⟩⟩

end ErdosNathansonSimultaneousOrders

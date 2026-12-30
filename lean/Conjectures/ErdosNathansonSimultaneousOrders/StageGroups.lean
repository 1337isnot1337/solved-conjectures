import Conjectures.ErdosNathansonSimultaneousOrders.Base
import Conjectures.ErdosNathansonSimultaneousOrders.Generic
import Conjectures.ErdosNathansonSimultaneousOrders.Tools

/-!
# The groups of class `c` and the omission of `n` (`stage.md`)
-/

namespace ErdosNathansonSimultaneousOrders

open Finset Filter

/-- Padding a short sum with zeros. -/
lemma exists_pad {S : Finset ℕ} {n : ℕ} (M : Multiset ℕ) (hn : M.card ≤ n) (hM : ∀ a ∈ M, a ∈ S) :
    ∃ f : Fin n → ℕ, (∀ i, f i ∈ insert 0 S) ∧ ∑ i, f i = M.sum := by
  induction n generalizing M with
  | zero =>
    rw [Nat.le_zero, Multiset.card_eq_zero] at hn
    exact ⟨fun i => i.elim0, fun i => i.elim0, by simp [hn]⟩
  | succ n ih =>
    obtain ⟨a, M', ha, hM', hsum, hn'⟩ : ∃ a, ∃ M' : Multiset ℕ, a ∈ insert 0 S ∧
        (∀ b ∈ M', b ∈ S) ∧ M.sum = a + M'.sum ∧ M'.card ≤ n := by
      rcases M.empty_or_exists_mem with rfl | ⟨a, ha⟩
      · exact ⟨0, 0, mem_insert_self _ _, by simp, by simp, by simp⟩
      · obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem ha
        rw [Multiset.card_cons] at hn
        exact ⟨a, M', mem_insert_of_mem (hM a ha), fun b hb => hM b (Multiset.mem_cons_of_mem hb),
          Multiset.sum_cons a M', by omega⟩
    obtain ⟨f, hf, hfs⟩ := ih M' hn' hM'
    refine ⟨Fin.cons a f, fun i => ?_, by rw [Fin.sum_cons, hfs, hsum]⟩
    induction i using Fin.cases with
    | zero => simpa using ha
    | succ i => simpa using hf i

set_option maxHeartbeats 1000000 in
open scoped Classical in
/-- There are a large `n` and new entries of class `c`, split into one group of sum `n - key.2` for
every key, which keep the old sets Sidon and give `n` no representation by `w + 2` summands. -/
theorem exists_stage_groups {w Q : ℕ} {R : Set ℕ} {O U Cm Ys : Finset ℕ}
    {res : ℕ → Fin 2 → ℕ} {b c X J : ℕ} (hB : Base w Q R O b c X J U Cm Ys res) {α : ℝ}
    (hα : 0 < α) (hα1 : ((w - 1 : ℕ) : ℝ) * α < 1) (hthin : Thin R α) (Keys : Finset (ℕ × ℕ))
    (hKeys : ∀ key ∈ Keys, KeyProp w Q R O U Cm Ys res b c X key) (n0 : ℕ) :
    ∃ (n : ℕ) (P : Finset ℕ), n0 < n ∧ X < n ∧ J < n ∧
      (n : ZMod Q) = b + ((w : ZMod Q) + 1) * c ∧
      (∀ p ∈ P, n0 < p ∧ 2 * X < p ∧ J < p ∧ p ∉ R ∧ (p : ZMod Q) = c) ∧
      Sidon (↑(O ∪ U ∪ (range (J + 1)).filter (· ∈ R) ∪ P) : Set ℕ) ∧ P.card ≤ Keys.card * w ∧
      (∀ key ∈ Keys, ∃ G ⊆ P, G.card = key.1 ∧ key.2 + ∑ x ∈ G, x = n) ∧
      ∀ x : Fin (w + 2) → ℕ, (∀ i, x i ∈ (O ∪ U).erase b ∨ x i ∈ P ∨
        (x i ∈ R ∧ (x i : ZMod Q) = c)) → (∃ i, x i ∈ P) → ∑ i, x i ≠ n := by
  have hw := hB.hw
  have hρQ := hB.hQ
  have : NeZero Q := ⟨by omega⟩
  obtain ⟨-, -, hbc, hbO, hOR, -, hOX, hXJ, hUX, hUR, hUO, hCm, hYsO, hres, hresinj, hF'b,
    hind, hsid⟩ := hB
  set bz : ZMod Q := (b : ZMod Q) with hbz
  set cz : ZMod Q := (c : ZMod Q) with hcz
  set L := 0 with hL
  set M := 0 with hM
  set F := O ∪ U with hF
  set F' := F.erase b with hF'
  set RJ := (range (J + 1)).filter (· ∈ R) with hRJ
  have hRJmem : ∀ x, x ∈ RJ ↔ x ≤ J ∧ x ∈ R := by
    intro x; rw [hRJ, mem_filter, mem_range, Nat.lt_succ_iff]
  have hFX : ∀ x ∈ F, x ≤ 2 * X := by
    intro x hx
    rcases mem_union.1 hx with h | h
    exacts [(hOX x h).le.trans (by omega), (hUX x h).2]
  have hFR : ∀ x ∈ F, x ∉ R := by
    intro x hx
    rcases mem_union.1 hx with h | h
    exacts [hOR x h, hUR x h]
  classical
  set m := Keys.card with hm
  set g : Fin m ≃ Keys := Keys.equivFin.symm with hg
  set kk : Fin m → ℕ := fun j => (g j : ℕ × ℕ).1 with hkk
  set ss : Fin m → ℕ := fun j => (g j : ℕ × ℕ).2 with hss
  have hKPg : ∀ j, KeyProp w Q R O U Cm Ys res b c X (g j : ℕ × ℕ) := by
    intro j
    exact hKeys _ (g j).2
  have hkk12 : ∀ j, kk j = w - 1 ∨ kk j = w - 2 := fun j => (hKPg j).size
  have hkkpos : ∀ j, 0 < kk j := fun j => by rcases hkk12 j with h | h <;> omega
  have hkkw : ∀ j, kk j ≤ w := fun j => by rcases hkk12 j with h | h <;> omega
  have hss8 : ∀ j, ss j ≤ 8 * X := fun j => (hKPg j).le
  have keyeq : ∀ j j', kk j = kk j' → ss j = ss j' → j = j' := by
    intro j j' h1 h2
    exact g.injective (Subtype.ext (Prod.ext h1 h2))
  -- the labels of the groups and their tests
  set Lab := Σ j : Fin m, Fin (kk j) with hLab
  have hLabc : Fintype.card Lab ≤ m * w := by
    show Fintype.card (Σ j : Fin m, Fin (kk j)) ≤ _
    rw [Fintype.card_sigma]
    refine (sum_le_card_nsmul _ _ w fun j _ => ?_).trans (by simp)
    rw [Fintype.card_fin]; exact hkkw j
  set Fo := F ∪ RJ with hFo
  have hFoX : ∀ x ∈ Fo, x ≤ 2 * X := by
    intro x hx
    rcases mem_union.1 hx with h | h
    · exact hFX x h
    · have := ((hRJmem x).1 h).1; omega
  set δ : Lab → Lab → ℤ := fun l l' => if l = l' then 1 else 0 with hδ
  set TI := (Lab × Lab) ⊕ Lab ⊕ (Fin 4 → Fo ⊕ Lab) ⊕ (Fin (w + 2) → Option Lab) with hTI
  set lam : TI → Lab → ℤ := Sum.elim (fun p l => δ p.1 l - δ p.2 l)
    (Sum.elim (fun l0 l => δ l0 l) (Sum.elim
      (fun τ l => (if τ 0 = Sum.inr l then 1 else 0) + (if τ 1 = Sum.inr l then 1 else 0) -
        (if τ 2 = Sum.inr l then 1 else 0) - (if τ 3 = Sum.inr l then 1 else 0))
      (fun τ l => ∑ i, if τ i = some l then 1 else 0))) with hlam
  set oldv : Fo ⊕ Lab → ℤ := Sum.elim (fun x => ((x : ℕ) : ℤ)) (fun _ => 0) with holdv
  set Tn : ℕ → Finset ℕ := fun n => (range (n + 1)).filter (· ∈ R) with hTn
  set Vn : ℕ → TI → Finset ℤ := fun n => Sum.elim (fun _ => {0})
    (Sum.elim (fun _ => (F ∪ Tn n).image (fun x : ℕ => (x : ℤ))) (Sum.elim
      (fun τ => {oldv (τ 2) + oldv (τ 3) - oldv (τ 0) - oldv (τ 1)})
      (fun τ => if ∃ i, τ i ≠ none then
        ((Fintype.piFinset fun _ : Fin (w + 2) => insert 0 F') ×ˢ
          (Fintype.piFinset fun _ : Fin (w - 1) => insert 0 (Tn n))).image
          (fun p => (n : ℤ) - ((∑ i, p.1 i : ℕ) : ℤ) - ((∑ i, p.2 i : ℕ) : ℤ))
        else ∅))) with hVn
  set Tests : Finset TI := univ.filter fun t => Nonuniform (lam t) with hTests
  set V1 := 1 + F.card + 1 + (insert 0 F').card ^ (w + 2) with hV1
  have hVc : ∀ n t, (Vn n t).card ≤ V1 * (cnt R (1 * n) + 1) ^ (w - 1) := by
    intro n t
    have hTnc : (Tn n).card = cnt R n := card_filter_range_eq_cnt R n
    set a := cnt R n + 1 with ha
    have ha1 : a ≤ a ^ (w - 1) := Nat.le_self_pow (by omega) _
    have ha0 : 1 ≤ a ^ (w - 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    rw [one_mul, ← ha]
    have e1 : V1 * a ^ (w - 1) = a ^ (w - 1) + F.card * a ^ (w - 1) + a ^ (w - 1) +
        (insert 0 F').card ^ (w + 2) * a ^ (w - 1) := by rw [hV1]; ring
    rcases t with p | l | τ | τ
    · simp only [hVn, Sum.elim_inl, card_singleton]; omega
    · simp only [hVn, Sum.elim_inr, Sum.elim_inl]
      refine card_image_le.trans ((card_union_le _ _).trans ?_)
      rw [hTnc]
      have : F.card ≤ F.card * a ^ (w - 1) := Nat.le_mul_of_pos_right _ ha0
      omega
    · simp only [hVn, Sum.elim_inr, Sum.elim_inl, card_singleton]; omega
    · simp only [hVn, Sum.elim_inr]
      split
      swap
      · simp
      refine card_image_le.trans ?_
      rw [card_product, Fintype.card_piFinset, Fintype.card_piFinset, prod_const, prod_const,
        card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
      have : (insert 0 (Tn n)).card ≤ a := (card_insert_le _ _).trans (by rw [hTnc])
      have := Nat.mul_le_mul_left ((insert 0 F').card ^ (w + 2))
        (Nat.pow_le_pow_left this (w - 1))
      omega
  have hsumV : ∀ n, ∑ t ∈ Tests, (Vn n t).card ≤
      Fintype.card TI * V1 * (cnt R (1 * n) + 1) ^ (w - 1) := by
    intro n
    refine (sum_le_card_nsmul _ _ _ fun t _ => hVc n t).trans ?_
    rw [smul_eq_mul, mul_assoc]
    exact Nat.mul_le_mul_right _ (card_le_univ _)
  have hα2 : α < 1 := by
    have h2 : (2 : ℝ) ≤ ((w - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ w - 1)
    have := mul_le_mul_of_nonneg_right h2 hα.le
    linarith
  -- choose `n`
  set Kc := 16 * w ^ 2 * Q with hKc
  have hKc0 : 0 < Kc := by
    have : 0 < w ^ 2 := pow_pos (by omega) _
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) this) hρQ
  obtain ⟨n, hnz, hnbig, hnM, hnl⟩ : ∃ n : ℕ, (n : ZMod Q) = bz + ((w : ZMod Q) + 1) * cz ∧
      100 * w * (X + J + M + n0 + L) < n ∧
      Fintype.card TI * V1 * (cnt R (1 * n) + 1) ^ (w - 1) + 2 < n / Kc ∧
      ∀ j, kk j = 1 → n - ss j ∉ R := by
    have h1 := eventually_cnt_small hthin hα.le (n := w - 1) hα1 2
      (Fintype.card TI * V1) 1 Kc hKc0
    have h2 := eventually_cnt_small hthin hα.le (n := 1)
      (by rw [Nat.cast_one, one_mul]; exact hα2) 0 (m + 1) 2 (2 * Q) (by omega)
    obtain ⟨N1, hN1⟩ := eventually_atTop.1 h1
    obtain ⟨Y, hY2, hY3⟩ := (h2.and (eventually_gt_atTop
      (100 * w * (X + J + M + n0 + L) + 8 * X + N1))).exists
    -- `n` will be taken in `[Y, 2 Y]`
    set Bad : Finset ℕ := univ.biUnion fun j : Fin m => (Tn (2 * Y)).image fun r => r + ss j
      with hBad
    have hBadc : Bad.card < Y / Q := by
      refine lt_of_le_of_lt (card_biUnion_le.trans
        (sum_le_card_nsmul _ _ (cnt R (2 * Y)) fun j _ => card_image_le.trans
          (card_filter_range_eq_cnt R _).le)) ?_
      rw [card_univ, Fintype.card_fin, smul_eq_mul]
      rw [pow_one, zero_add] at hY2
      have h3 : m * cnt R (2 * Y) ≤ (m + 1) * (cnt R (2 * Y) + 1) :=
        Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
      have h4 : Y / (2 * Q) ≤ Y / Q := Nat.div_le_div_left (by omega) hρQ
      omega
    obtain ⟨n, hn1, hn2, hn3, hn4⟩ := exists_in_class (bz + ((w : ZMod Q) + 1) * cz) Bad hBadc
    refine ⟨n, hn3, by omega, ?_, fun j _ h => hn4 ?_⟩
    · have := hN1 n (by omega)
      omega
    · have h8 := hss8 j
      have h9 : 8 * X ≤ n := by omega
      refine mem_biUnion.2 ⟨j, mem_univ _, mem_image.2 ⟨n - ss j, ?_, by omega⟩⟩
      exact mem_filter.2 ⟨mem_range.2 (by omega), h⟩
  -- the groups of class `c`
  have hssn : ∀ j, ss j ≤ n := by
    intro j
    have := hss8 j
    have : X ≤ w * X := Nat.le_mul_of_pos_left _ (by omega)
    have e : 100 * w * (X + J + M + n0 + L) = 100 * (w * X) + 100 * w * (J + M + n0 + L) := by ring
    omega
  have hXn : 100 * (w * X) < n := by
    refine lt_of_le_of_lt ?_ hnbig
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have hXn' : 300 * X < n := by
    have : 3 * X ≤ w * X := Nat.mul_le_mul_right _ hw
    omega
  have hn0n : J + M + n0 + L + X < n := by
    refine lt_of_le_of_lt ?_ hnbig
    have : 1 ≤ 100 * w := by omega
    refine le_trans (le_of_eq ?_) (Nat.le_mul_of_pos_left _ this)
    ring
  have hndiv : Kc * (n / Kc) ≤ n := Nat.mul_div_le n Kc
  have hσ : ∀ j, n - ss j ≡ kk j * c [MOD Q] := by
    intro j
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_sub (hssn j), hnz, (hKPg j).cls]
    push_cast
    rw [← hcz]
    simp only [hkk]
    ring
  have hgbig : ∀ j, 8 * w ^ 2 * Q * (n / Kc - 2 + 2) ≤ n - ss j := by
    intro j
    have h2 : n / Kc - 2 + 2 = n / Kc := by omega
    rw [h2]
    have h3 : Kc * (n / Kc) = 2 * (8 * w ^ 2 * Q * (n / Kc)) := by rw [hKc]; ring
    have := hss8 j
    omega
  have hTsum : ∑ t ∈ Tests, (Vn n t).card < n / Kc - 2 :=
    lt_of_le_of_lt (hsumV n) (by omega)
  obtain ⟨val, hvsum, hvmod, hvbd, hvT⟩ := exists_groups (M := n / Kc - 2) (c := c) (K := w)
    hρQ kk (fun j => n - ss j) hkkpos hkkw hσ hgbig Tests lam (Vn n)
    (fun t ht => (mem_filter.1 ht).2) hTsum
  have hT : ∀ t, Nonuniform (lam t) → ∑ l, lam t l * (val l : ℤ) ∉ Vn n t := fun t ht =>
    hvT t (mem_filter.2 ⟨mem_univ _, ht⟩)
  have hvle : ∀ l : Lab, val l ≤ n - ss l.1 := by
    rintro ⟨j, i⟩
    rw [← hvsum j]
    exact single_le_sum (f := fun i => val ⟨j, i⟩) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hvbig : ∀ l : Lab, 10 * (X + J + M + n0 + L) < val l := by
    rintro ⟨j, i⟩
    have h1 := (hvbd j i).1
    have h2 : 2 * kk j * val ⟨j, i⟩ ≤ 2 * w * val ⟨j, i⟩ :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hkkw j))
    have h3 := hss8 j
    by_contra h
    have h4 := Nat.mul_le_mul_left (2 * w) (not_lt.1 h)
    have e : 100 * w * (X + J + M + n0 + L) = 5 * (2 * w * (10 * (X + J + M + n0 + L))) := by ring
    have h5 : 2 * w * (10 * (X + J + M + n0 + L)) = 20 * (w * X) + 20 * w * (J + M + n0 + L) := by
      ring
    have : 3 * X ≤ w * X := Nat.mul_le_mul_right _ hw
    omega
  have hvsingle : ∀ l : Lab, kk l.1 = 1 → val l = n - ss l.1 := by
    rintro ⟨j, i⟩ h
    dsimp only at h ⊢
    have : Subsingleton (Fin (kk j)) := by rw [h]; infer_instance
    rw [← hvsum j, Fintype.sum_subsingleton _ i]
  have hsumδ : ∀ l0 : Lab, ∑ l, δ l0 l * (val l : ℤ) = val l0 := by
    intro l0
    rw [Fintype.sum_eq_single l0 fun l h => by simp [hδ, Ne.symm h]]
    simp [hδ]
  have hvR : ∀ l : Lab, val l ∉ R := by
    intro l hl
    have hle : val l ≤ n := (hvle l).trans (Nat.sub_le _ _)
    by_cases h1 : kk l.1 = 1
    · exact hnl l.1 h1 (hvsingle l h1 ▸ hl)
    have h2 : 1 < kk l.1 := by have := hkkpos l.1; omega
    have : Nontrivial (Fin (kk l.1)) := Fin.nontrivial_iff_two_le.2 h2
    obtain ⟨i, hi⟩ := exists_ne l.2
    have hnu : Nonuniform (lam (Sum.inr (Sum.inl l))) := by
      refine ⟨l.1, l.2, i, ?_⟩
      have h3 : l ≠ ⟨l.1, i⟩ := by
        intro h
        exact hi (by have := (Sigma.ext_iff.1 h).2; exact (eq_of_heq this).symm)
      simp only [hlam, Sum.elim_inr, Sum.elim_inl, hδ, Sigma.eta, ite_true, ite_eq_right h3]
      exact one_ne_zero
    refine hT _ hnu ?_
    have e : ∑ l', lam (Sum.inr (Sum.inl l)) l' * (val l' : ℤ) = val l := hsumδ l
    have e' : Vn n (Sum.inr (Sum.inl l)) = (F ∪ Tn n).image (fun x : ℕ => (x : ℤ)) := rfl
    rw [e, e']
    exact mem_image_of_mem _ (mem_union_right _ (mem_filter.2 ⟨mem_range.2 (by omega), hl⟩))
  have hvinj : Function.Injective val := by
    intro l l' h
    by_contra hne
    have key : ∀ l1 l2 : Lab, l1 ≠ l2 → ¬ Nonuniform (lam (Sum.inl (l1, l2))) → kk l1.1 = 1 := by
      intro l1 l2 h12 hu
      by_contra h1
      have h2 : 1 < kk l1.1 := by have := hkkpos l1.1; omega
      have : Nontrivial (Fin (kk l1.1)) := Fin.nontrivial_iff_two_le.2 h2
      obtain ⟨i, hi⟩ := exists_ne l1.2
      refine hu ⟨l1.1, l1.2, i, ?_⟩
      have h3 : l1 ≠ ⟨l1.1, i⟩ := by
        intro h
        exact hi (by have := (Sigma.ext_iff.1 h).2; exact (eq_of_heq this).symm)
      simp only [hlam, Sum.elim_inl, hδ, Sigma.eta, ite_true, ite_eq_right h3, ite_eq_right h12.symm,
        sub_zero, zero_sub]
      split <;> omega
    have hnu : ¬ Nonuniform (lam (Sum.inl (l, l'))) := by
      intro hnu
      refine hT _ hnu ?_
      have e : ∑ x, lam (Sum.inl (l, l')) x * (val x : ℤ) = (val l : ℤ) - val l' := by
        simp only [hlam, Sum.elim_inl, sub_mul, sum_sub_distrib, hsumδ]
      have e' : Vn n (Sum.inl (l, l')) = {0} := rfl
      rw [e, e', mem_singleton, h, sub_self]
    have hnu' : ¬ Nonuniform (lam (Sum.inl (l', l))) := by
      rintro ⟨j, i, i', hii⟩
      refine hnu ⟨j, i, i', fun h' => hii ?_⟩
      simp only [hlam, Sum.elim_inl] at h' ⊢
      omega
    have h1 := key l l' hne hnu
    have h2 := key l' l (Ne.symm hne) hnu'
    have e1 := hvsingle l h1
    have e2 := hvsingle l' h2
    have h3 : ss l.1 = ss l'.1 := by
      have := hssn l.1
      have := hssn l'.1
      omega
    have h4 : l.1 = l'.1 := keyeq _ _ (by rw [h1, h2]) h3
    obtain ⟨j, i⟩ := l
    obtain ⟨j', i'⟩ := l'
    dsimp only at h4 h1
    subst h4
    have : Subsingleton (Fin (kk j)) := by rw [h1]; infer_instance
    exact hne (by rw [Subsingleton.elim i i'])
  set PV : Finset ℕ := univ.image val with hPV
  -- the old sets
  have hFoF : Fo = O ∪ U ∪ RJ := rfl
  have hUR20 : ∀ z, z ∈ Fo → z ∈ O ∨ z ∈ U ∨ (z ∈ R ∧ z ≤ 20 * X) := by
    intro z hz
    rcases mem_union.1 hz with h | h
    · exact (mem_union.1 h).imp_right Or.inl
    · have := (hRJmem z).1 h
      exact Or.inr (Or.inr ⟨this.2, by omega⟩)
  have hFR' : ∀ D : Multiset ℕ, (∀ d ∈ D, d ∈ F) → D.countP (· ∈ R) = 0 := by
    intro D hD
    exact Multiset.countP_eq_zero.2 fun d hd => hFR d (hD d hd)
  have hY1 : ∀ y ∈ Ys, y ∈ O := fun y hy => (hYsO y hy).1
  have hcomO : ∀ c0 ∈ Cm, c0 ∉ O := fun c0 h => hUO c0 (hCm h)
  have hresU : ∀ y ∈ Ys, ∀ e, res y e ∈ U := fun y hy e => (hres y hy e).1
  have hresO : ∀ y ∈ Ys, ∀ e, res y e ∉ O := fun y hy e => hUO _ (hresU y hy e)
  have hcomres : ∀ c0 ∈ Cm, ∀ y ∈ Ys, ∀ e, c0 ≠ res y e :=
    fun c0 h y hy e he => (hres y hy e).2 (he ▸ h)
  have hyOf : ∀ j, kk j = 1 → ∃ y ∈ Ys, ss j = y + b + res y 0 + res y 1 := by
    intro j hj
    refine (hKPg j).small ?_
    have : kk j = w - 2 := by rcases hkk12 j with h | h <;> omega
    exact this
  -- the shape of a side of a constant pair comparison
  set Form : ℕ → ℕ → Prop := fun a d =>
    (a ∈ Fo ∧ d ∈ Fo) ∨
    (∃ j, kk j = 2 ∧ a + d = n - ss j ∧ (∃ i, val ⟨j, i⟩ = a) ∧
      ∀ i, val ⟨j, i⟩ = a ∨ val ⟨j, i⟩ = d) ∨
    (∃ j, ∃ e ∈ Fo, kk j = 1 ∧ a + d = n - ss j + e ∧ (a = n - ss j ∨ d = n - ss j)) ∨
    (∃ j j', kk j = 1 ∧ kk j' = 1 ∧ a + d = (n - ss j) + (n - ss j') ∧ a = n - ss j) with hForm
  set value : Fo ⊕ Lab → ℕ := Sum.elim (fun x => (x : ℕ)) val with hvalue
  have classify : ∀ t0 t1 : Fo ⊕ Lab,
      (∀ l, (t0 = Sum.inr l ∨ t1 = Sum.inr l) →
        (∀ i, t0 = Sum.inr ⟨l.1, i⟩ ∨ t1 = Sum.inr ⟨l.1, i⟩) ∧ (kk l.1 = 2 → t0 ≠ t1)) →
      Form (value t0) (value t1) := by
    intro t0 t1 h
    have hk2 : ∀ l, (t0 = Sum.inr l ∨ t1 = Sum.inr l) → kk l.1 = 1 ∨ kk l.1 = 2 := by
      intro l hl
      have h1 := (h l hl).1
      have h2 := hkkpos l.1
      by_contra h3
      have h4 : 3 ≤ kk l.1 := by omega
      have e : ∀ i i' : Fin (kk l.1), (t0 = Sum.inr ⟨l.1, i⟩ → t0 = Sum.inr ⟨l.1, i'⟩ → i = i') ∧
          (t1 = Sum.inr ⟨l.1, i⟩ → t1 = Sum.inr ⟨l.1, i'⟩ → i = i') := by
        intro i i'
        constructor <;> intro a b <;>
          exact eq_of_heq (Sigma.ext_iff.1 (Sum.inr.inj (a.symm.trans b))).2
      have i01 : (⟨0, by omega⟩ : Fin (kk l.1)) ≠ ⟨1, by omega⟩ := by simp
      have i02 : (⟨0, by omega⟩ : Fin (kk l.1)) ≠ ⟨2, by omega⟩ := by simp
      have i12 : (⟨1, by omega⟩ : Fin (kk l.1)) ≠ ⟨2, by omega⟩ := by simp
      rcases h1 ⟨0, by omega⟩ with a | a <;> rcases h1 ⟨1, by omega⟩ with b' | b' <;>
        rcases h1 ⟨2, by omega⟩ with d | d
      all_goals first
        | exact i01 ((e _ _).1 a b') | exact i01 ((e _ _).2 a b')
        | exact i02 ((e _ _).1 a d) | exact i02 ((e _ _).2 a d)
        | exact i12 ((e _ _).1 b' d) | exact i12 ((e _ _).2 b' d)
    -- a group of two fills the side
    have two : ∀ l, (t0 = Sum.inr l ∨ t1 = Sum.inr l) → kk l.1 = 2 →
        Form (value t0) (value t1) := by
      intro l hl h2
      obtain ⟨h1, hne⟩ := h l hl
      have hne := hne h2
      refine Or.inr (Or.inl ⟨l.1, h2, ?_⟩)
      have i01 : (⟨0, by omega⟩ : Fin (kk l.1)) ≠ ⟨1, by omega⟩ := by simp
      have hinj : ∀ i i' : Fin (kk l.1),
          (Sum.inr ⟨l.1, i⟩ : Fo ⊕ Lab) = Sum.inr ⟨l.1, i'⟩ → i = i' := fun i i' e =>
        eq_of_heq (Sigma.ext_iff.1 (Sum.inr.inj e)).2
      have huniv : (univ : Finset (Fin (kk l.1))) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        refine (eq_of_subset_of_card_le (subset_univ _) ?_).symm
        rw [card_univ, Fintype.card_fin, card_pair i01, h2]
      have hs : val ⟨l.1, ⟨0, by omega⟩⟩ + val ⟨l.1, ⟨1, by omega⟩⟩ = n - ss l.1 := by
        rw [← hvsum l.1, huniv, sum_pair i01]
      have hpos : ∃ i0 i1 : Fin (kk l.1), t0 = Sum.inr ⟨l.1, i0⟩ ∧ t1 = Sum.inr ⟨l.1, i1⟩ ∧
          val ⟨l.1, i0⟩ + val ⟨l.1, i1⟩ = n - ss l.1 ∧
          ∀ i, val ⟨l.1, i⟩ = val ⟨l.1, i0⟩ ∨ val ⟨l.1, i⟩ = val ⟨l.1, i1⟩ := by
        have hall : ∀ i : Fin (kk l.1), i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
          intro i
          have := mem_univ i
          rw [huniv] at this
          simpa using this
        rcases h1 ⟨0, by omega⟩ with a | a <;> rcases h1 ⟨1, by omega⟩ with b' | b'
        · exact absurd (hinj _ _ (a.symm.trans b')) i01
        · exact ⟨_, _, a, b', hs, fun i => by rcases hall i with rfl | rfl <;> simp⟩
        · refine ⟨_, _, b', a, by omega, fun i => ?_⟩
          rcases hall i with rfl | rfl <;> simp
        · exact absurd (hinj _ _ (a.symm.trans b')) i01
      obtain ⟨i0, i1, a, b', hsum, hmem⟩ := hpos
      rw [a, b']
      exact ⟨hsum, ⟨i0, rfl⟩, hmem⟩
    rcases e0 : t0 with x0 | l0 <;> rcases e1 : t1 with x1 | l1 <;> rw [← e0, ← e1]
    · exact Or.inl ⟨by rw [e0]; exact x0.2, by rw [e1]; exact x1.2⟩
    · rcases hk2 l1 (Or.inr e1) with h1 | h1
      swap
      · exact two l1 (Or.inr e1) h1
      refine Or.inr (Or.inr (Or.inl ⟨l1.1, (x0 : ℕ), x0.2, h1, ?_, Or.inr ?_⟩))
      · rw [e0, e1]
        show (x0 : ℕ) + val l1 = _
        rw [hvsingle l1 h1, add_comm]
      · rw [e1]; exact hvsingle l1 h1
    · rcases hk2 l0 (Or.inl e0) with h0 | h0
      swap
      · exact two l0 (Or.inl e0) h0
      refine Or.inr (Or.inr (Or.inl ⟨l0.1, (x1 : ℕ), x1.2, h0, ?_, Or.inl ?_⟩))
      · rw [e0, e1]
        show val l0 + (x1 : ℕ) = _
        rw [hvsingle l0 h0]
      · rw [e0]; exact hvsingle l0 h0
    · rcases hk2 l0 (Or.inl e0) with h0 | h0
      swap
      · exact two l0 (Or.inl e0) h0
      rcases hk2 l1 (Or.inr e1) with h1 | h1
      swap
      · exact two l1 (Or.inr e1) h1
      refine Or.inr (Or.inr (Or.inr ⟨l0.1, l1.1, h0, h1, ?_, ?_⟩))
      · rw [e0, e1]
        show val l0 + val l1 = _
        rw [hvsingle l0 h0, hvsingle l1 h1]
      · rw [e0]; exact hvsingle l0 h0
  have nocollide : ∀ a d c' d' : ℕ, Form a d → Form c' d' → a + d = c' + d' →
      a ≠ c' → a ≠ d' → d ≠ c' → d ≠ d' → False := by
    intro a d c' d' hL hR hsum h1 h2 h3 h4
    have hFoX' : ∀ z ∈ Fo, z ≤ 2 * X := hFoX
    have low : ∀ a d, a ∈ Fo → d ∈ Fo → a + d ≤ 4 * X := by
      intro a d ha hd
      have := hFoX' a ha
      have := hFoX' d hd
      omega
    -- a singleton value on both sides
    have shared : ∀ v, (a = v ∨ d = v) → (c' = v ∨ d' = v) → False := by
      intro v hv hv'
      omega
    -- the two comparisons involving a group of two and a singleton
    have mixed : ∀ j h e, kk j = 2 → kk h = 1 → e ∈ Fo → n - ss j = n - ss h + e → False := by
      intro j h e hj hh he heq
      have hw3 : w = 3 := by rcases hkk12 j with a | a <;> rcases hkk12 h with b | b <;> omega
      have hjk : (g j : ℕ × ℕ).1 = w - 1 := by
        have : kk j = w - 1 := by omega
        exact this
      obtain ⟨plus, minus, c0, hpm, hpc, hmc, hpF, hmO, hc0, hcp⟩ := (hKPg j).big hjk
      obtain ⟨y, hy, hys⟩ := hyOf h hh
      have hss' : ss h = ss j + e := by
        have := hssn j
        have := hssn h
        omega
      set Al : Multiset ℕ := y ::ₘ b ::ₘ res y 0 ::ₘ res y 1 ::ₘ minus with hAl
      set Bl : Multiset ℕ := e ::ₘ plus with hBl
      have hAlF : ∀ z ∈ Al, z ∈ F := by
        intro z hz
        simp only [hAl, Multiset.mem_cons] at hz
        rcases hz with rfl | rfl | rfl | rfl | hz
        exacts [mem_union_left _ (hY1 _ hy), mem_union_left _ hbO,
          mem_union_right _ (hresU _ hy _), mem_union_right _ (hresU _ hy _),
          mem_union_left _ (hmO z hz)]
      have hmem : ∀ z ∈ Al + Bl, z ∈ O ∨ z ∈ U ∨ (z ∈ R ∧ z ≤ 20 * X) := by
        intro z hz
        rcases Multiset.mem_add.1 hz with hz | hz
        · exact (mem_union.1 (hAlF z hz)).imp_right Or.inl
        rcases Multiset.mem_cons.1 hz with rfl | hz
        exacts [hUR20 _ he, (mem_union.1 (hpF z hz)).imp_right Or.inl]
      have hcR : (Al + Bl).countP (· ∈ R) ≤ 2 := by
        rw [Multiset.countP_add, hFR' Al hAlF, zero_add, hBl, Multiset.countP_cons,
          hFR' plus hpF]
        split <;> omega
      have hsAB : Al.sum = Bl.sum := by
        simp only [hAl, hBl, Multiset.sum_cons]
        have := congrArg (· + e) hpm
        change ss j + minus.sum + e = plus.sum + e at this
        omega
      have hcount := hind Al Bl (by rw [hAl]; simp only [Multiset.card_cons]; omega)
        (by rw [hBl, Multiset.card_cons]; omega) hmem hcR hsAB c0 (hCm hc0)
      have hA0 : Al.count c0 = 0 := by
        refine Multiset.count_eq_zero.2 fun hz => ?_
        simp only [hAl, Multiset.mem_cons] at hz
        rcases hz with h | h | h | h | h
        exacts [hcomO c0 hc0 (h ▸ hY1 _ hy), hcomO c0 hc0 (h ▸ hbO), hcomres _ hc0 _ hy _ h,
          hcomres _ hc0 _ hy _ h, hcomO c0 hc0 (hmO _ h)]
      have hB0 : 0 < Bl.count c0 :=
        Multiset.count_pos.2 (Multiset.mem_cons_of_mem hcp)
      omega
    have hfour : ∀ y ∈ Ys, ∀ z ∈ ({y, b, res y 0, res y 1} : Multiset ℕ), z ∈ F := by
      intro y hy z hz
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      exacts [mem_union_left _ (hY1 _ hy), mem_union_left _ hbO, mem_union_right _ (hresU _ hy _),
        mem_union_right _ (hresU _ hy _)]
    have hsame : ∀ j h y, ss j = y + b + res y 0 + res y 1 →
        ss h = y + b + res y 0 + res y 1 → ss j = ss h := fun j h y a b => a.trans b.symm
    have hreseq : ∀ y ∈ Ys, ∀ z ∈ Ys, ∀ i : Fin 2, res y i ∈
        ({z, b, res z 0, res z 1} : Multiset ℕ) → y = z := by
      intro y hy z hz i h
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h
      rcases h with h | h | h | h
      exacts [(hresO y hy i (h ▸ hY1 z hz)).elim, (hresO y hy i (h ▸ hbO)).elim,
        (hresinj _ hy _ hz _ _ h).1, (hresinj _ hy _ hz _ _ h).1]
    -- levels
    have hnX : 100 * X < n := by omega
    have level : ∀ a d, Form a d → (a ∈ Fo ∧ d ∈ Fo ∧ a + d ≤ 4 * X) ∨
        (n ≤ a + d + 8 * X ∧ a + d ≤ n + 2 * X ∧
          ((∃ j, kk j = 2 ∧ a + d = n - ss j ∧ (∃ i, val ⟨j, i⟩ = a) ∧
              ∀ i, val ⟨j, i⟩ = a ∨ val ⟨j, i⟩ = d) ∨
            (∃ j, ∃ e ∈ Fo, kk j = 1 ∧ a + d = n - ss j + e ∧ (a = n - ss j ∨ d = n - ss j)))) ∨
        (2 * n ≤ a + d + 16 * X ∧
          ∃ j j', kk j = 1 ∧ kk j' = 1 ∧ a + d = (n - ss j) + (n - ss j') ∧ a = n - ss j) := by
      intro a d h
      rcases h with ⟨ha, hd⟩ | ⟨j, hj, hs, hi, hm⟩ | ⟨j, e, he, hj, hs, hv⟩ |
        ⟨j, j', hj, hj', hs, hv⟩
      · exact Or.inl ⟨ha, hd, low a d ha hd⟩
      · have := hss8 j
        have := hssn j
        exact Or.inr (Or.inl ⟨by omega, by omega, Or.inl ⟨j, hj, hs, hi, hm⟩⟩)
      · have := hss8 j
        have := hssn j
        have := hFoX' e he
        exact Or.inr (Or.inl ⟨by omega, by omega, Or.inr ⟨j, e, he, hj, hs, hv⟩⟩)
      · have := hss8 j
        have := hssn j
        have := hss8 j'
        have := hssn j'
        exact Or.inr (Or.inr ⟨by omega, j, j', hj, hj', hs, hv⟩)
    rcases level a d hL with ⟨ha, hd, l1⟩ | ⟨l1, u1, f1⟩ | ⟨l1, f1⟩ <;>
      rcases level c' d' hR with ⟨hc', hd', l2⟩ | ⟨l2, u2, f2⟩ | ⟨l2, f2⟩
    all_goals try omega
    · -- level zero
      rcases hsid a ha d hd c' hc' d' hd' hsum with ⟨e, -⟩ | ⟨e, -⟩
      exacts [h1 e, h2 e]
    · -- level one
      rcases f1 with ⟨j, hj, hs, ⟨i, hi⟩, hm⟩ | ⟨j, e, he, hj, hs, hv⟩ <;>
        rcases f2 with ⟨h, hh, ht, ⟨i', hi'⟩, hm'⟩ | ⟨h, e', he', hh, ht, hv'⟩
      · have : ss j = ss h := by
          have := hssn j
          have := hssn h
          omega
        obtain rfl : j = h := keyeq _ _ (by rw [hj, hh]) this
        exact shared a (Or.inl rfl)
          ((hm' i).imp (fun h => h.symm.trans hi) (fun h => h.symm.trans hi))
      · exact mixed j h e' hj hh he' (by omega)
      · exact mixed h j e hh hj he (by omega)
      · obtain ⟨y, hyY, hy⟩ := hyOf j hj
        obtain ⟨z, hzY, hz⟩ := hyOf h hh
        by_cases hyz : y = z
        · subst hyz
          have := hsame j h y hy hz
          refine shared (n - ss j) hv ?_
          rw [this]; exact hv'
        have hss' : ss h + e = ss j + e' := by
          have := hssn j
          have := hssn h
          omega
        set Al : Multiset ℕ := e ::ₘ {z, b, res z 0, res z 1} with hAl
        set Bl : Multiset ℕ := e' ::ₘ {y, b, res y 0, res y 1} with hBl
        have hmem : ∀ v ∈ Al + Bl, v ∈ O ∨ v ∈ U ∨ (v ∈ R ∧ v ≤ 20 * X) := by
          intro v hv
          rcases Multiset.mem_add.1 hv with hv | hv <;> rcases Multiset.mem_cons.1 hv with rfl | hv
          exacts [hUR20 _ he, (mem_union.1 (hfour z hzY v hv)).imp_right Or.inl, hUR20 _ he',
            (mem_union.1 (hfour y hyY v hv)).imp_right Or.inl]
        have hcR : (Al + Bl).countP (· ∈ R) ≤ 2 := by
          rw [Multiset.countP_add, hAl, hBl, Multiset.countP_cons, Multiset.countP_cons,
            hFR' _ (hfour z hzY), hFR' _ (hfour y hyY)]
          split <;> split <;> omega
        have hsAB : Al.sum = Bl.sum := by
          simp only [hAl, hBl, Multiset.sum_cons, Multiset.insert_eq_cons, Multiset.sum_singleton]
          omega
        have hcount := hind Al Bl (by simp [hAl]) (by simp [hBl]) hmem hcR hsAB
        have he'z : ∀ i, e' = res z i := by
          intro i
          have hA0 : 0 < Al.count (res z i) := by
            refine Multiset.count_pos.2 (Multiset.mem_cons_of_mem ?_)
            fin_cases i <;> simp
          rw [hcount _ (hresU z hzY i)] at hA0
          rcases Multiset.mem_cons.1 (Multiset.count_pos.1 hA0) with h | h
          · exact h.symm
          · exact absurd (hreseq z hzY y hyY i h) (Ne.symm hyz)
        have := (hresinj z hzY z hzY 0 1 ((he'z 0).symm.trans (he'z 1))).2
        exact absurd this (by decide)
    · -- level two
      obtain ⟨j, j', hj, hj', hs, hv⟩ := f1
      obtain ⟨h, h', hh, hh', ht, hv'⟩ := f2
      obtain ⟨y, hyY, hy⟩ := hyOf j hj
      obtain ⟨y', hyY', hy'⟩ := hyOf j' hj'
      obtain ⟨z, hzY, hz⟩ := hyOf h hh
      obtain ⟨z', hzY', hz'⟩ := hyOf h' hh'
      set Al : Multiset ℕ := {y, b, res y 0, res y 1} + {y', b, res y' 0, res y' 1} with hAl
      set Bl : Multiset ℕ := {z, b, res z 0, res z 1} + {z', b, res z' 0, res z' 1} with hBl
      have hAlF : ∀ v ∈ Al, v ∈ F := fun v hv => by
        rcases Multiset.mem_add.1 hv with hv | hv
        exacts [hfour y hyY v hv, hfour y' hyY' v hv]
      have hBlF : ∀ v ∈ Bl, v ∈ F := fun v hv => by
        rcases Multiset.mem_add.1 hv with hv | hv
        exacts [hfour z hzY v hv, hfour z' hzY' v hv]
      have hsAB : Al.sum = Bl.sum := by
        have := hssn j
        have := hssn j'
        have := hssn h
        have := hssn h'
        simp only [hAl, hBl, Multiset.sum_add, Multiset.sum_cons, Multiset.insert_eq_cons,
          Multiset.sum_singleton]
        omega
      have hcount := hind Al Bl (by simp [hAl]) (by simp [hBl])
        (fun v hv => by
          rcases Multiset.mem_add.1 hv with hv | hv
          exacts [(mem_union.1 (hAlF v hv)).imp_right Or.inl,
            (mem_union.1 (hBlF v hv)).imp_right Or.inl])
        (by rw [Multiset.countP_add, hFR' _ hAlF, hFR' _ hBlF]; omega) hsAB (res y 0) (hresU y hyY 0)
      have hA0 : 0 < Al.count (res y 0) :=
        Multiset.count_pos.2 (Multiset.mem_add.2 (Or.inl (by simp)))
      rw [hcount] at hA0
      rcases Multiset.mem_add.1 (Multiset.count_pos.1 hA0) with hm | hm
      · have := hreseq y hyY z hzY 0 hm
        subst this
        refine shared a (Or.inl rfl) (Or.inl ?_)
        rw [hv, hv', hsame j h y hy hz]
      · have := hreseq y hyY z' hzY' 0 hm
        subst this
        refine shared a (Or.inl rfl) (Or.inr ?_)
        have e2 : d' = n - ss h' := by
          have := hssn h
          have := hssn h'
          omega
        rw [e2, hv, hsame j h' y hy hz']
  -- the Sidon property of the old sets and the groups of class `c`
  set G1 := Fo ∪ PV with hG1
  have hvalue_mem : ∀ z ∈ G1, ∃ t : Fo ⊕ Lab, value t = z := by
    intro z hz
    rcases mem_union.1 hz with h | h
    · exact ⟨Sum.inl ⟨z, h⟩, rfl⟩
    · obtain ⟨l, -, rfl⟩ := mem_image.1 h
      exact ⟨Sum.inr l, rfl⟩
  have hG1S : Sidon (↑G1 : Set ℕ) := by
    intro a ha d hd c' hc' d' hd' hsum
    by_contra hcon
    rw [not_or] at hcon
    have h1 : a ≠ c' := fun h => hcon.1 ⟨h, by omega⟩
    have h2 : a ≠ d' := fun h => hcon.2 ⟨h, by omega⟩
    have h3 : d ≠ c' := fun h => hcon.2 ⟨by omega, h⟩
    have h4 : d ≠ d' := fun h => hcon.1 ⟨by omega, h⟩
    obtain ⟨t0, e0⟩ := hvalue_mem a ha
    obtain ⟨t1, e1⟩ := hvalue_mem d hd
    obtain ⟨t2, e2⟩ := hvalue_mem c' hc'
    obtain ⟨t3, e3⟩ := hvalue_mem d' hd'
    have n02 : t0 ≠ t2 := fun h => h1 (by rw [← e0, ← e2, h])
    have n03 : t0 ≠ t3 := fun h => h2 (by rw [← e0, ← e3, h])
    have n12 : t1 ≠ t2 := fun h => h3 (by rw [← e1, ← e2, h])
    have n13 : t1 ≠ t3 := fun h => h4 (by rw [← e1, ← e3, h])
    set τ : Fin 4 → Fo ⊕ Lab := ![t0, t1, t2, t3] with hτ
    set lm := lam (Sum.inr (Sum.inr (Sum.inl τ))) with hlm
    have hlmv : ∀ l, lm l = (if t0 = Sum.inr l then 1 else 0) + (if t1 = Sum.inr l then 1 else 0) -
        (if t2 = Sum.inr l then 1 else 0) - (if t3 = Sum.inr l then 1 else 0) := fun l => rfl
    by_cases hnu : Nonuniform lm
    · refine hT (Sum.inr (Sum.inr (Sum.inl τ))) hnu ?_
      have hsplit : ∀ t : Fo ⊕ Lab,
          (∑ l, (if t = Sum.inr l then 1 else 0) * (val l : ℤ)) + oldv t = value t := by
        rintro (x | l)
        · simp [holdv, hvalue]
        · rw [Fintype.sum_eq_single l fun x h => by simp [Ne.symm h]]
          simp [holdv, hvalue]
      have hV : Vn n (Sum.inr (Sum.inr (Sum.inl τ))) =
          {oldv t2 + oldv t3 - oldv t0 - oldv t1} := rfl
      rw [hV, mem_singleton, ← hlm]
      simp only [hlmv, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib]
      have a0 := hsplit t0
      have a1 := hsplit t1
      have a2 := hsplit t2
      have a3 := hsplit t3
      rw [e0] at a0
      rw [e1] at a1
      rw [e2] at a2
      rw [e3] at a3
      have : (a : ℤ) + d = c' + d' := by exact_mod_cast hsum
      omega
    have huni : ∀ j (i i' : Fin (kk j)), lm ⟨j, i⟩ = lm ⟨j, i'⟩ := by
      intro j i i'
      by_contra h
      exact hnu ⟨j, i, i', h⟩
    have side : ∀ (s0 s1 s2 s3 : Fo ⊕ Lab) (σ : ℤ), (σ = 1 ∨ σ = -1) →
        (∀ l, σ * lm l = (if s0 = Sum.inr l then 1 else 0) + (if s1 = Sum.inr l then 1 else 0) -
          (if s2 = Sum.inr l then 1 else 0) - (if s3 = Sum.inr l then 1 else 0)) →
        s0 ≠ s2 → s0 ≠ s3 → s1 ≠ s2 → s1 ≠ s3 → Form (value s0) (value s1) := by
      intro s0 s1 s2 s3 σ hσ1 hl m02 m03 m12 m13
      refine classify s0 s1 fun l hl0 => ?_
      have hz : (if s2 = Sum.inr l then (1 : ℤ) else 0) = 0 ∧
          (if s3 = Sum.inr l then (1 : ℤ) else 0) = 0 := by
        rcases hl0 with h | h
        · exact ⟨ite_eq_right fun h' => m02 (h.trans h'.symm), ite_eq_right fun h' => m03 (h.trans h'.symm)⟩
        · exact ⟨ite_eq_right fun h' => m12 (h.trans h'.symm), ite_eq_right fun h' => m13 (h.trans h'.symm)⟩
      have hpos : (1 : ℤ) ≤ σ * lm l := by
        rw [hl, hz.1, hz.2]
        rcases hl0 with h | h <;> rw [ite_eq_left h] <;> split <;> omega
      have hmem : ∀ i, s0 = Sum.inr ⟨l.1, i⟩ ∨ s1 = Sum.inr ⟨l.1, i⟩ := by
        intro i
        have h1 : (1 : ℤ) ≤ σ * lm ⟨l.1, i⟩ := by rwa [huni l.1 i l.2]
        rw [hl] at h1
        by_contra h
        rw [not_or] at h
        rw [ite_eq_right h.1, ite_eq_right h.2] at h1
        split at h1 <;> split at h1 <;> omega
      refine ⟨hmem, fun h2 h01 => ?_⟩
      have i01 : (⟨0, by omega⟩ : Fin (kk l.1)) ≠ ⟨1, by omega⟩ := by simp
      have a := (hmem ⟨0, by omega⟩).elim id (fun h => h01.trans h)
      have b' := (hmem ⟨1, by omega⟩).elim id (fun h => h01.trans h)
      exact i01 (eq_of_heq (Sigma.ext_iff.1 (Sum.inr.inj (a.symm.trans b'))).2)
    refine nocollide a d c' d' ?_ ?_ hsum h1 h2 h3 h4
    · rw [← e0, ← e1]
      exact side t0 t1 t2 t3 1 (Or.inl rfl) (fun l => by rw [one_mul, hlmv]) n02 n03 n12 n13
    · rw [← e2, ← e3]
      exact side t2 t3 t0 t1 (-1) (Or.inr rfl) (fun l => by rw [hlmv]; ring) n02.symm n12.symm
        n03.symm n13.symm
  have hFX' : ∀ z ∈ F, z ≤ 2 * X := hFX
  refine ⟨n, PV, by omega, by omega, by omega, hnz, fun p hp => ?_, hG1S, ?_, fun key hkey => ?_,
    fun x hx ⟨i0, hi0⟩ hsum => ?_⟩
  · obtain ⟨l, -, rfl⟩ := mem_image.1 hp
    have := hvbig l
    refine ⟨by omega, by omega, by omega, hvR l, ?_⟩
    rw [hcz, ZMod.natCast_eq_natCast_iff]
    exact hvmod l
  · refine card_image_le.trans ?_
    rw [card_univ]; exact hLabc
  · set j := g.symm ⟨key, hkey⟩ with hj
    have hgj : (g j : ℕ × ℕ) = key := by rw [hj, Equiv.apply_symm_apply]
    have hinj : Function.Injective fun i : Fin (kk j) => val ⟨j, i⟩ := fun i i' h =>
      eq_of_heq (Sigma.ext_iff.1 (hvinj h)).2
    refine ⟨univ.image fun i : Fin (kk j) => val ⟨j, i⟩, fun z hz => ?_, ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hz
      exact mem_image_of_mem _ (mem_univ _)
    · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
      simp only [hkk, hgj]
    · rw [sum_image hinj.injOn, hvsum]
      have h1 : ss j = key.2 := by simp only [hss, hgj]
      have := hssn j
      omega
  -- a representation of `n` that uses a new entry
  have hPVc : ∀ z ∈ PV, (z : ZMod Q) = cz ∧ 8 * X < z := by
    intro z hz
    obtain ⟨l, -, rfl⟩ := mem_image.1 hz
    have := hvbig l
    refine ⟨?_, by omega⟩
    rw [hcz, ZMod.natCast_eq_natCast_iff]
    exact hvmod l
  have hPF : ∀ z ∈ PV, z ∉ F' := by
    intro z hz h
    have := (hPVc z hz).2
    have := hFX z (mem_of_mem_erase h)
    omega
  set T := univ.filter fun i => x i ∉ F' with hTdef
  have htwo : 2 ≤ (univ.filter fun i => x i ∈ F').card := by
    set Dm : Multiset ℕ := univ.val.map x with hDm
    have h := two_old (b := bz) (c := cz) hbc (F := F') (fun f hf => hF'b f hf) Dm
      (fun d hd => by
        obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hd
        rcases hx i with h | h | h
        exacts [Or.inl h, Or.inr (hPVc _ h).1, Or.inr h.2])
      (by
        have e1 : Dm.sum = n := hsum
        have e2 : Dm.card = w + 2 := by simp [hDm]
        rw [e1, e2, hnz]
        push_cast
        ring)
    rw [hDm, Multiset.countP_map] at h
    exact h
  have hTc : T.card ≤ w := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (w + 2))))
      (p := fun i => x i ∈ F')
    rw [← hTdef, card_univ, Fintype.card_fin] at this
    omega
  set τ : Fin (w + 2) → Option Lab := fun i =>
    if h : ∃ l, val l = x i then some h.choose else none with hτ
  have hτs : ∀ i l, τ i = some l ↔ val l = x i := by
    intro i l
    simp only [hτ]
    split_ifs with h
    · rw [Option.some.injEq]
      exact ⟨fun e => e ▸ h.choose_spec, fun e => hvinj (h.choose_spec.trans e.symm)⟩
    · exact ⟨fun e => by simp at e, fun e => (h ⟨l, e⟩).elim⟩
  have hPiff : ∀ i, x i ∈ PV ↔ ∃ l, val l = x i := by
    intro i; simp [hPV]
  obtain ⟨l0, hl0⟩ := (hPiff i0).1 hi0
  set lm := lam (Sum.inr (Sum.inr (Sum.inr τ))) with hlm
  have hlmv : ∀ l, lm l = ∑ i, if val l = x i then 1 else 0 := by
    intro l
    show (∑ i, if τ i = some l then (1 : ℤ) else 0) = _
    refine sum_congr rfl fun i _ => ?_
    simp only [hτs]
  by_cases hnu : Nonuniform lm
  · refine hT (Sum.inr (Sum.inr (Sum.inr τ))) hnu ?_
    have hex : ∃ i, τ i ≠ none := ⟨i0, by rw [(hτs i0 l0).2 hl0]; simp⟩
    have hV' : Vn n (Sum.inr (Sum.inr (Sum.inr τ))) =
        ((Fintype.piFinset fun _ : Fin (w + 2) => insert 0 F') ×ˢ
          (Fintype.piFinset fun _ : Fin (w - 1) => insert 0 (Tn n))).image
          (fun p => (n : ℤ) - ((∑ i, p.1 i : ℕ) : ℤ) - ((∑ i, p.2 i : ℕ) : ℤ)) := by
      simp only [hVn, Sum.elim_inr, ite_eq_left hex]
    set f : Fin (w + 2) → ℕ := fun i => if x i ∈ F' then x i else 0 with hf
    set RT := T.filter fun i => x i ∉ PV with hRT
    have hRTc : RT.card ≤ w - 1 := by
      have : RT ⊂ T := by
        refine (filter_subset _ _).ssubset_of_ne fun h => ?_
        have h0 : i0 ∈ T := mem_filter.2 ⟨mem_univ _, hPF _ hi0⟩
        rw [← h] at h0
        exact (mem_filter.1 h0).2 hi0
      have := card_lt_card this
      omega
    obtain ⟨g', hg', hg's⟩ := exists_pad (S := Tn n) (n := w - 1) (RT.val.map x)
      (by simpa using hRTc) (fun a ha => by
        obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 ha
        obtain ⟨hiT, hiP⟩ := mem_filter.1 (show i ∈ RT from hi)
        rcases hx i with h | h | h
        · exact ((mem_filter.1 hiT).2 h).elim
        · exact (hiP h).elim
        refine mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le ?_), h.1⟩
        exact hsum ▸ single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ i))
    have hsplit : (∑ i ∈ univ.filter (fun i => x i ∈ PV), x i) + ∑ i, f i + ∑ i, g' i = n := by
      have h1 : ∑ i, f i = ∑ i ∈ univ.filter (fun i => x i ∈ F'), x i := by
        rw [sum_filter]
      have h2 : ∑ i, g' i = ∑ i ∈ RT, x i := hg's
      have h3 : RT = univ.filter (fun i => x i ∉ F' ∧ x i ∉ PV) := by
        rw [hRT, hTdef, filter_filter]
      rw [h1, h2, h3, sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib,
        ← hsum]
      refine sum_congr rfl fun i _ => ?_
      by_cases hP : x i ∈ PV
      · simp [hP, hPF _ hP]
      · by_cases hF1 : x i ∈ F' <;> simp [hP, hF1]
    have hlsum : ∑ l, lm l * (val l : ℤ) =
        ((∑ i ∈ univ.filter (fun i => x i ∈ PV), x i : ℕ) : ℤ) := by
      simp only [hlmv, sum_mul, ite_mul, one_mul, zero_mul]
      rw [sum_comm, sum_filter, Nat.cast_sum]
      refine sum_congr rfl fun i _ => ?_
      by_cases hP : x i ∈ PV
      · obtain ⟨l, hl⟩ := (hPiff i).1 hP
        rw [ite_eq_left hP, Fintype.sum_eq_single l fun l' h => ite_eq_right fun e =>
          h (hvinj (e.trans hl.symm)), ite_eq_left hl, hl]
      · rw [ite_eq_right hP, Nat.cast_zero]
        exact sum_eq_zero fun l _ => ite_eq_right fun e => hP ((hPiff i).2 ⟨l, e⟩)
    rw [hV', ← hlm, hlsum]
    refine mem_image.2 ⟨(f, g'), mem_product.2 ⟨Fintype.mem_piFinset.2 fun i => ?_,
      Fintype.mem_piFinset.2 hg'⟩, by dsimp only; omega⟩
    simp only [hf]
    split_ifs with h
    exacts [mem_insert_of_mem h, mem_insert_self _ _]
  · have hpos : 1 ≤ lm l0 := by
      rw [hlmv]
      refine le_trans (by rw [ite_eq_left hl0])
        (single_le_sum (f := fun i => if val l0 = x i then (1 : ℤ) else 0)
          (fun _ _ => by split <;> omega) (mem_univ i0))
    have hall : ∀ i : Fin (kk l0.1), ∃ p, val ⟨l0.1, i⟩ = x p := by
      intro i
      by_contra h
      have h0 : lm ⟨l0.1, i⟩ = 0 := by
        rw [hlmv]
        exact sum_eq_zero fun p _ => ite_eq_right fun e => h ⟨p, e⟩
      exact hnu ⟨l0.1, l0.2, i, by rw [Sigma.eta]; omega⟩
    choose pos hpos' using hall
    let j := l0.1
    have hposinj : Function.Injective pos := by
      intro i i' h
      have : val ⟨j, i⟩ = val ⟨j, i'⟩ := by rw [hpos' i, hpos' i', h]
      exact eq_of_heq (Sigma.ext_iff.1 (hvinj this)).2
    set S := univ.image pos with hS
    have hSc : S.card = kk j := by
      rw [card_image_of_injective _ hposinj, card_univ, Fintype.card_fin]
    have hSs : ∑ p ∈ S, x p = n - ss j := by
      rw [sum_image hposinj.injOn, ← hvsum j]
      exact sum_congr rfl fun i _ => (hpos' i).symm
    have hcs : ∑ p ∈ Sᶜ, x p = ss j := by
      have := sum_add_sum_compl S x
      have := hssn j
      omega
    refine (hKPg j).noD (Sᶜ.val.map x) ?_ (fun d hd => ?_) hcs
    · have h : (g j : ℕ × ℕ).1 = kk j := rfl
      rw [Multiset.card_map, card_val, card_compl, Fintype.card_fin, hSc, h]
    · obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hd
      rcases hx p with h | h | h
      · exact Or.inl h
      swap
      · exact Or.inr h
      exfalso
      have h1 : x p ≤ ss j := by
        rw [← hcs]
        exact single_le_sum (f := x) (fun _ _ => Nat.zero_le _) hp
      have := (hPVc _ h).2
      have := hss8 j
      omega

end ErdosNathansonSimultaneousOrders

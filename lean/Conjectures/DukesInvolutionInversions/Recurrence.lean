import Conjectures.DukesSignedInvolutions.Checker

/-!
# Involutions counted by inversions: definitions and the last-letter recurrence

`count n k` is the number of permutations `w` of `Fin n` with `w (w i) = i` for all `i`
(the identity included) and exactly `k` inversions.  The generating function
`gf n x = ∑ x ^ invs w` over these involutions satisfies Dukes's Proposition 2.8
(`gf_rec`):  `F (n+2) = F (n+1) + (x + x^3 + ⋯ + x^(2n+1)) F n`.
The proof reuses the insertion maps of `DukesSignedInvolutions.Recurrence`.
-/

namespace DukesInvolutionInversions

open Finset
open DukesSignedInvolutions (fixFun swapFun fixFun_last fixFun_cast swapFun_last swapFun_r
  swapFun_other cases3 sum3 fixFun_invol swapFun_invol card_below)

/-- The number of inversions of a permutation of `Fin n`. -/
def invs {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1).card

open Classical in
/-- The number of involutions of `Fin n` (identity included) with `k` inversions. -/
noncomputable def count (n k : ℕ) : ℕ :=
  (univ.filter fun w : Equiv.Perm (Fin n) => (∀ i, w (w i) = i) ∧ invs w = k).card

open Classical in
/-- The involutions of `Fin n`. -/
noncomputable def invols (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter fun w => ∀ i, w (w i) = i

lemma mem_invols {n : ℕ} {w : Equiv.Perm (Fin n)} : w ∈ invols n ↔ ∀ i, w (w i) = i := by
  simp [invols]

/-- The inversion generating function of the involutions of `Fin n`. -/
noncomputable def gf {R : Type*} [CommSemiring R] (n : ℕ) (x : R) : R :=
  ∑ w ∈ invols n, x ^ invs w

/-- Contribution of the pair of positions `i < j`. -/
def pairW {n : ℕ} (w : Equiv.Perm (Fin n)) (i j : Fin n) : ℕ :=
  if i < j then (if w j < w i then 1 else 0) else 0

lemma invs_eq_sum {n : ℕ} (w : Equiv.Perm (Fin n)) : invs w = ∑ i, ∑ j, pairW w i j := by
  unfold invs
  rw [card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold pairW
  by_cases hij : i < j <;> simp [hij]

/-! ### Insertion of a fixed last letter and of a transposition with the last letter -/

/-- Extend an involution by a fixed last letter. -/
def fixP {n : ℕ} (w : Equiv.Perm (Fin n)) (h : ∀ i, w (w i) = i) : Equiv.Perm (Fin (n+1)) :=
  Function.Involutive.toPerm (fixFun w) (fixFun_invol h)

/-- Extend an involution of the other letters by the transposition `(r, last)`. -/
def swapP {n : ℕ} (r : Fin (n+1)) (w : Equiv.Perm (Fin n)) (h : ∀ i, w (w i) = i) :
    Equiv.Perm (Fin (n+2)) :=
  Function.Involutive.toPerm (swapFun r w) (swapFun_invol r h)

@[simp] lemma fixP_apply {n : ℕ} (w : Equiv.Perm (Fin n)) (h i) : fixP w h i = fixFun w i := rfl
@[simp] lemma swapP_apply {n : ℕ} (r : Fin (n+1)) (w : Equiv.Perm (Fin n)) (h i) :
    swapP r w h i = swapFun r w i := rfl

lemma fixP_invol {n : ℕ} (w : Equiv.Perm (Fin n)) (h) : ∀ i, fixP w h (fixP w h i) = i :=
  fixFun_invol h

lemma swapP_invol {n : ℕ} (r : Fin (n+1)) (w : Equiv.Perm (Fin n)) (h) :
    ∀ i, swapP r w h (swapP r w h i) = i :=
  swapFun_invol r h

lemma invs_fixP {n : ℕ} (w : Equiv.Perm (Fin n)) (h) : invs (fixP w h) = invs w := by
  have key : ∀ i j : Fin n, pairW (fixP w h) i.castSucc j.castSucc = pairW w i j := by
    intro i j
    simp [pairW]
  have hl : ∀ j : Fin (n+1), pairW (fixP w h) (Fin.last n) j = 0 := by
    intro j
    simp [pairW, not_lt.mpr (Fin.le_last j)]
  have hr : ∀ i : Fin n, pairW (fixP w h) i.castSucc (Fin.last n) = 0 := by
    intro i
    simp [pairW, not_lt.mpr (Fin.le_last _)]
  rw [invs_eq_sum, invs_eq_sum]
  simp only [Fin.sum_univ_castSucc (n := n), hl, key, hr, sum_const_zero, add_zero]

lemma invs_swapP {n : ℕ} (r : Fin (n+1)) (w : Equiv.Perm (Fin n)) (h : ∀ i, w (w i) = i) :
    invs (swapP r w h) = invs w + (2 * (n - r.val) + 1) := by
  set v := swapP r w h with hv
  have key : ∀ i j : Fin n,
      pairW v (r.succAbove i).castSucc (r.succAbove j).castSucc = pairW w i j := by
    intro i j
    simp [hv, pairW, Fin.succAbove_lt_succAbove_iff]
  have hll : ∀ x, pairW v (Fin.last (n+1)) x = 0 := by
    intro x; simp [pairW, not_lt.mpr (Fin.le_last x)]
  have hrr : pairW v r.castSucc r.castSucc = 0 := by simp [pairW]
  have hrl : pairW v r.castSucc (Fin.last (n+1)) = 1 := by
    simp [hv, pairW, Fin.castSucc_lt_last]
  have hro : ∀ j : Fin n, pairW v r.castSucc (r.succAbove j).castSucc =
      if j.castSucc < r then 0 else 1 := by
    intro j
    rcases lt_or_ge j.castSucc r with hj | hj
    · have : ¬ r < j.castSucc := not_lt.mpr hj.le
      simp [pairW, Fin.succAbove_of_castSucc_lt _ _ hj, hj, this]
    · have h2 : r.castSucc < (r.succAbove j).castSucc := by
        rw [Fin.castSucc_lt_castSucc_iff, Fin.succAbove_of_le_castSucc _ _ hj]
        exact lt_of_le_of_lt hj Fin.castSucc_lt_succ
      simp only [pairW, h2, ite_true, hv, swapP_apply, swapFun_r, swapFun_other,
        Fin.castSucc_lt_last, ite_eq_right (not_lt.mpr hj)]
  have hor : ∀ i : Fin n, pairW v (r.succAbove i).castSucc r.castSucc = 0 := by
    intro i
    rcases lt_or_ge i.castSucc r with hi | hi
    · have : ¬ Fin.last (n+1) < (r.succAbove (w i)).castSucc := not_lt.mpr (Fin.le_last _)
      have h2 : (r.succAbove i).castSucc < r.castSucc := by
        rw [Fin.castSucc_lt_castSucc_iff, Fin.succAbove_of_castSucc_lt _ _ hi]; exact hi
      simp only [pairW, h2, ite_true, hv, swapP_apply, swapFun_r, swapFun_other, this,
        ite_false]
    · have h2 : ¬ (r.succAbove i).castSucc < r.castSucc := by
        rw [Fin.castSucc_lt_castSucc_iff, Fin.succAbove_of_le_castSucc _ _ hi, not_lt]
        exact (lt_of_le_of_lt hi Fin.castSucc_lt_succ).le
      simp only [pairW, h2, ite_false]
  have hol : ∀ i : Fin n, pairW v (r.succAbove i).castSucc (Fin.last (n+1)) =
      if (w i).castSucc < r then 0 else 1 := by
    intro i
    have h0 : (r.succAbove i).castSucc < Fin.last (n+1) := Fin.castSucc_lt_last _
    have hiff : r.castSucc < (r.succAbove (w i)).castSucc ↔ ¬ (w i).castSucc < r := by
      rw [Fin.castSucc_lt_castSucc_iff]
      rcases lt_or_ge (w i).castSucc r with hi | hi
      · rw [Fin.succAbove_of_castSucc_lt _ _ hi]
        exact ⟨fun h => absurd (h.trans hi) (lt_irrefl _), fun h => absurd hi h⟩
      · rw [Fin.succAbove_of_le_castSucc _ _ hi]
        exact ⟨fun _ => not_lt.mpr hi, fun _ => lt_of_le_of_lt hi Fin.castSucc_lt_succ⟩
    simp only [pairW, h0, ite_true, hv, swapP_apply, swapFun_last, swapFun_other, hiff]
    by_cases hi : (w i).castSucc < r <;> simp [hi]
  have hperm : (∑ i : Fin n, if (w i).castSucc < r then 0 else 1) =
      ∑ i : Fin n, if i.castSucc < r then 0 else 1 :=
    Equiv.sum_comp w (fun i : Fin n => if i.castSucc < r then 0 else 1)
  have hcnt : (∑ i : Fin n, if i.castSucc < r then 0 else 1) = n - r.val := by
    have : (∑ i : Fin n, if i.castSucc < r then 1 else 0) +
        (∑ i : Fin n, if i.castSucc < r then 0 else 1) = n := by
      rw [← sum_add_distrib]
      have : ∀ i : Fin n, ((if i.castSucc < r then 1 else 0) +
          (if i.castSucc < r then 0 else 1) : ℕ) = 1 := by
        intro i; split_ifs <;> rfl
      simp [this]
    rw [card_below] at this
    omega
  have inner_o : ∀ i : Fin n, ∑ x, pairW v (r.succAbove i).castSucc x =
      (if (w i).castSucc < r then 0 else 1) + ∑ j, pairW w i j := by
    intro i
    rw [sum3 r, hol, hor]
    simp only [key, add_zero]
  have inner_r : ∑ x, pairW v r.castSucc x =
      1 + ∑ j : Fin n, if j.castSucc < r then 0 else 1 := by
    rw [sum3 r, hrl, hrr]
    simp only [hro, add_zero]
  rw [invs_eq_sum, invs_eq_sum, sum3 r]
  simp only [hll, sum_const_zero, zero_add, inner_r, inner_o, sum_add_distrib, hperm, hcnt]
  omega

/-! ### The decomposition is a bijection -/

lemma fixP_inj {n : ℕ} {w w' : Equiv.Perm (Fin n)} {h h'} (e : fixP w h = fixP w' h') :
    w = w' := by
  refine Equiv.ext fun i => ?_
  have := congrArg (fun v => v i.castSucc) e
  simpa [fixP] using this

lemma swapP_inj {n : ℕ} {r r' : Fin (n+1)} {w w' : Equiv.Perm (Fin n)} {h h'}
    (e : swapP r w h = swapP r' w' h') : r = r' ∧ w = w' := by
  have e1 : ∀ i, swapFun r w i = swapFun r' w' i := fun i => by
    rw [← swapP_apply r w h, ← swapP_apply r' w' h', e]
  have hr : r = r' := by
    have := e1 (Fin.last (n+1))
    simpa using this
  subst hr
  refine ⟨rfl, Equiv.ext fun i => ?_⟩
  have := e1 (r.succAbove i).castSucc
  simp only [swapFun_other, Fin.castSucc_inj] at this
  exact Fin.succAbove_right_injective this

lemma fix_surj {n : ℕ} (v : Equiv.Perm (Fin (n+1))) (hv : ∀ i, v (v i) = i)
    (hl : v (Fin.last n) = Fin.last n) :
    ∃ (w : Equiv.Perm (Fin n)) (h : ∀ i, w (w i) = i), fixP w h = v := by
  have hne : ∀ i : Fin n, v i.castSucc ≠ Fin.last n := by
    intro i hi
    have := v.injective (hi.trans hl.symm)
    exact (Fin.castSucc_lt_last i).ne this
  let f : Fin n → Fin n := fun i => (v i.castSucc).castPred (hne i)
  have hf : ∀ i, (f i).castSucc = v i.castSucc := fun i => Fin.castSucc_castPred _ _
  have hinv : Function.Involutive f := by
    intro i
    apply Fin.castSucc_injective
    rw [hf, hf]
    exact hv _
  refine ⟨hinv.toPerm f, hinv, Equiv.ext fun i => ?_⟩
  induction i using Fin.lastCases with
  | last => simp [fixP, hl]
  | cast i => simpa [fixP] using hf i

lemma swap_surj {n : ℕ} (v : Equiv.Perm (Fin (n+2))) (hv : ∀ i, v (v i) = i) (r : Fin (n+1))
    (hl : v (Fin.last (n+1)) = r.castSucc) :
    ∃ (w : Equiv.Perm (Fin n)) (h : ∀ i, w (w i) = i), swapP r w h = v := by
  have hr : v r.castSucc = Fin.last (n+1) := by rw [← hl]; exact hv _
  have hne : ∀ i : Fin n, ∃ k : Fin n, (r.succAbove k).castSucc = v (r.succAbove i).castSucc := by
    intro i
    have key : ∀ x, x = v (r.succAbove i).castSucc → ∃ k : Fin n, (r.succAbove k).castSucc = x := by
      intro x
      induction x using cases3 r with
      | hl =>
        intro hx
        have := v.injective (hr.trans hx)
        rw [Fin.castSucc_inj] at this
        exact absurd this.symm (Fin.succAbove_ne r i)
      | hr =>
        intro hx
        have := v.injective (hl.trans hx)
        exact absurd this (Fin.castSucc_lt_last _).ne'
      | ho k => exact fun _ => ⟨k, rfl⟩
    exact key _ rfl
  choose f hf using hne
  have hinv : Function.Involutive f := by
    intro i
    apply Fin.succAbove_right_injective (p := r)
    apply Fin.castSucc_injective
    rw [hf, hf]
    exact hv _
  refine ⟨hinv.toPerm f, hinv, Equiv.ext fun x => ?_⟩
  induction x using cases3 r with
  | hl => simp [swapP, hl]
  | hr => simp [swapP, hr]
  | ho i => simpa [swapP] using hf i

/-! ### The recurrence (Dukes, Proposition 2.8) -/

/-- `F (n+2) = F (n+1) + (∑_{r ≤ n} x^(2(n-r)+1)) F n`. -/
lemma gf_rec {R : Type*} [CommSemiring R] (n : ℕ) (x : R) :
    gf (n+2) x = gf (n+1) x + (∑ r : Fin (n+1), x ^ (2*(n - r.val)+1)) * gf n x := by
  classical
  have hsplit : gf (n+2) x =
      (∑ w ∈ (invols (n+2)).filter (fun v => v (Fin.last (n+1)) = Fin.last (n+1)),
        x ^ invs w) +
      ∑ r : Fin (n+1),
        ∑ w ∈ (invols (n+2)).filter (fun v => v (Fin.last (n+1)) = r.castSucc), x ^ invs w := by
    unfold gf
    rw [← sum_fiberwise (invols (n+2)) (fun v => v (Fin.last (n+1))), Fin.sum_univ_castSucc,
      add_comm]
  have hfix : (∑ w ∈ (invols (n+2)).filter (fun v => v (Fin.last (n+1)) = Fin.last (n+1)),
        x ^ invs w) = gf (n+1) x := by
    rw [gf]
    symm
    refine sum_bij (fun w hw => fixP w (mem_invols.mp hw)) ?_ ?_ ?_ ?_
    · intro w hw
      simp only [mem_filter, mem_invols]
      exact ⟨fixP_invol _ _, by simp⟩
    · intro w hw w' hw' e
      exact fixP_inj e
    · intro v hv
      simp only [mem_filter, mem_invols] at hv
      obtain ⟨hv, hl⟩ := hv
      obtain ⟨w, h, rfl⟩ := fix_surj v hv hl
      exact ⟨w, mem_invols.mpr h, rfl⟩
    · intro w hw
      rw [invs_fixP]
  have hswap : ∀ r : Fin (n+1),
      (∑ w ∈ (invols (n+2)).filter (fun v => v (Fin.last (n+1)) = r.castSucc), x ^ invs w) =
        x ^ (2*(n - r.val)+1) * gf n x := by
    intro r
    rw [gf, mul_sum]
    symm
    refine sum_bij (fun w hw => swapP r w (mem_invols.mp hw)) ?_ ?_ ?_ ?_
    · intro w hw
      simp only [mem_filter, mem_invols]
      exact ⟨swapP_invol _ _ _, by simp⟩
    · intro w hw w' hw' e
      exact (swapP_inj e).2
    · intro v hv
      simp only [mem_filter, mem_invols] at hv
      obtain ⟨hv, hl⟩ := hv
      obtain ⟨w, h, rfl⟩ := swap_surj v hv r hl
      exact ⟨w, mem_invols.mpr h, rfl⟩
    · intro w hw
      rw [invs_swapP, ← pow_add, add_comm]
  rw [hsplit, hfix, sum_mul]
  simp only [hswap]

lemma gf_zero {R : Type*} [CommSemiring R] (x : R) : gf 0 x = 1 := by
  have : invols 0 = univ := by
    ext w; simp only [mem_invols, mem_univ, iff_true]; exact fun i => i.elim0
  simp [gf, this, invs]

lemma gf_one {R : Type*} [CommSemiring R] (x : R) : gf 1 x = 1 := by
  have : invols 1 = univ := by
    ext w; simp only [mem_invols, mem_univ, iff_true]; intro i; exact Subsingleton.elim _ _
  have hi : ∀ w : Equiv.Perm (Fin 1), invs w = 0 := by
    intro w; rw [invs_eq_sum]; simp [pairW]
  simp [gf, this, hi]

end DukesInvolutionInversions

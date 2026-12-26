import Mathlib
import Definitions.Def_Prove2MeAthanasiadisChapotonPolar

/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b,
files lean/Conjectures/AthanasiadisChapoton{Chain,Transfer,Gauge,Polar}.lean
(https://github.com/1337isnot1337/solved-conjectures), curated by OpenAI Codex and Cinna Davis
(discovery issue #423). The gauge is Luo's (arXiv:2609.28507, Prop. 2.4) and the transfer is
Stanley's; the conjecture is Conjecture 6.2 of Athanasiadis and Chapoton (arXiv:2605.26916). Used under the MIT License:

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Changes for Prove2Me: the four modules merged into one file in dependency order (imports removed,
each module wrapped in its own `section`); `set_option autoImplicit false` added. New: the bridge
`preorderPolar_eq_platform` (the source's `preorderPolar` for a preorder equals the platform's
`polar` of the relation `≤`), and the final `solution`, which equips `V` with the preorder `r`,
takes `F = preorderReversal V`, and uses `preorderReversal_smul`, `preorderReversal_image_dilate`
(at scale 1, and for `Vᵒᵈ`, whose order is `flip r`) and `reversal_intCast`.
-/

set_option autoImplicit false

-- ===== from lean/Conjectures/AthanasiadisChapotonChain.lean =====
section
/-! The dual Stanley transfer and the reversal-invariant chain statistic. -/

namespace AthanasiadisChapotonPolar

open Finset

section Max

variable {R ι : Type*} [LinearOrder R] [Zero R]

/-- A finite maximum with zero included, also defined for the empty family. -/
noncomputable def maxZero (s : Finset ι) (f : ι → R) : R := by
  classical
  exact (insert 0 (s.image f)).max' (by simp)

theorem maxZero_le_iff {s : Finset ι} {f : ι → R} {a : R} :
    maxZero s f ≤ a ↔ 0 ≤ a ∧ ∀ i ∈ s, f i ≤ a := by
  classical
  simp [maxZero, max'_le_iff, or_imp, forall_and]

theorem zero_le_maxZero (s : Finset ι) (f : ι → R) : 0 ≤ maxZero s f :=
  (maxZero_le_iff.mp le_rfl).1

theorem le_maxZero {s : Finset ι} (f : ι → R) {i : ι} (hi : i ∈ s) : f i ≤ maxZero s f :=
  (maxZero_le_iff.mp le_rfl).2 i hi

theorem maxZero_eq_zero_or_attained (s : Finset ι) (f : ι → R) :
    maxZero s f = 0 ∨ ∃ i ∈ s, f i = maxZero s f := by
  classical
  have h := max'_mem (insert (0 : R) (s.image f)) (by simp)
  change maxZero s f ∈ insert 0 (s.image f) at h
  simpa only [mem_insert, mem_image] using h

theorem maxZero_mono_set {s t : Finset ι} (hst : s ⊆ t) (f : ι → R) :
    maxZero s f ≤ maxZero t f :=
  maxZero_le_iff.mpr ⟨zero_le_maxZero _ _, fun _ hi => le_maxZero f (hst hi)⟩

theorem maxZero_congr {s : Finset ι} {f g : ι → R} (h : ∀ i ∈ s, f i = g i) :
    maxZero s f = maxZero s g := by
  classical
  apply le_antisymm <;> apply maxZero_le_iff.mpr
  · exact ⟨zero_le_maxZero _ _, fun i hi => (h i hi).le.trans (le_maxZero g hi)⟩
  · exact ⟨zero_le_maxZero _ _, fun i hi => (h i hi).symm.le.trans (le_maxZero f hi)⟩

end Max

section Chain

variable {P R : Type*} [PartialOrder P]
variable [AddCommGroup R] [LinearOrder R]

section Above

variable [Fintype P]

noncomputable def above (c : P) : Finset P := by
  classical
  exact univ.filter (fun d => c ≤ d)

noncomputable def strictlyAbove (c : P) : Finset P := by
  classical
  exact univ.filter (fun d => c < d)

@[simp] theorem mem_above {c d : P} : d ∈ above c ↔ c ≤ d := by
  classical
  simp [above]

@[simp] theorem mem_strictlyAbove {c d : P} : d ∈ strictlyAbove c ↔ c < d := by
  classical
  simp [strictlyAbove]

theorem above_mono {c d : P} (h : c ≤ d) : above d ⊆ above c := by
  intro e he
  exact mem_above.mpr (h.trans (mem_above.mp he))

end Above

/-- The largest total weight of a chain contained in a finite set. -/
noncomputable def chainMax (s : Finset P) (b : P → R) : R := by
  classical
  exact maxZero (s.powerset.filter (fun t : Finset P => IsChain (· ≤ ·) (↑t : Set P))) (fun t => ∑ i ∈ t, b i)

theorem zero_le_chainMax (s : Finset P) (b : P → R) : 0 ≤ chainMax s b :=
  zero_le_maxZero _ _

theorem sum_chain_le {s t : Finset P} (b : P → R) (hst : t ⊆ s)
    (ht : IsChain (· ≤ ·) (↑t : Set P)) : (∑ i ∈ t, b i) ≤ chainMax s b := by
  classical
  unfold chainMax
  apply le_maxZero (fun u : Finset P => ∑ i ∈ u, b i) (i := t)
  exact mem_filter.mpr ⟨mem_powerset.mpr hst, ht⟩

theorem chainMax_le {s : Finset P} {b : P → R} {v : R} (hv : 0 ≤ v)
    (h : ∀ t : Finset P, t ⊆ s → IsChain (· ≤ ·) (↑t : Set P) → (∑ i ∈ t, b i) ≤ v) :
    chainMax s b ≤ v := by
  classical
  exact maxZero_le_iff.mpr ⟨hv, fun t ht =>
    h t (mem_powerset.mp (mem_filter.mp ht).1) (mem_filter.mp ht).2⟩

theorem chainMax_mono {s t : Finset P} (hst : s ⊆ t) (b : P → R) :
    chainMax s b ≤ chainMax t b :=
  chainMax_le (zero_le_chainMax _ _) fun _ hu hc => sum_chain_le b (hu.trans hst) hc

private theorem chain_min {t : Finset P} (h : t.Nonempty) (ht : IsChain (· ≤ ·) (↑t : Set P)) :
    ∃ c ∈ t, ∀ d ∈ t, c ≤ d := by
  obtain ⟨c, hc⟩ := t.exists_minimal h
  refine ⟨c, hc.1, fun d hd => ?_⟩
  by_cases he : c = d
  · simp [he]
  rcases ht hc.1 hd he with hh | hh
  · exact hh
  · exact (he (le_antisymm (hc.2 hd hh) hh)).elim

variable [Fintype P]

/-- The height of a class is the maximum weight of a chain in its upper set. -/
noncomputable def height (b : P → R) (c : P) : R := chainMax (above c) b

theorem height_antitone (b : P → R) : Antitone (height b) :=
  fun _ _ h => chainMax_mono (above_mono h) b

theorem height_nonneg (b : P → R) (c : P) : 0 ≤ height b c := zero_le_chainMax _ _

theorem maxHeight_eq_chainMax (b : P → R) :
    maxZero univ (height b) = chainMax univ b := by
  apply le_antisymm
  · exact maxZero_le_iff.mpr ⟨zero_le_chainMax _ _, fun _ _ =>
      chainMax_mono (subset_univ _) b⟩
  · apply chainMax_le (zero_le_maxZero ..)
    intro t _ ht
    by_cases h : t.Nonempty
    · obtain ⟨c, _, hc⟩ := chain_min h ht
      exact (sum_chain_le b (fun d hd => mem_above.mpr (hc d hd)) ht).trans
        (le_maxZero (height b) (mem_univ c))
    · simp [not_nonempty_iff_eq_empty.mp h, zero_le_maxZero]

theorem maxStrictHeight_eq_chainMax (b : P → R) (c : P) :
    maxZero (strictlyAbove c) (height b) = chainMax (strictlyAbove c) b := by
  apply le_antisymm
  · apply maxZero_le_iff.mpr ⟨zero_le_chainMax _ _, ?_⟩
    intro d hd
    exact chainMax_mono (fun e he => mem_strictlyAbove.mpr
      ((mem_strictlyAbove.mp hd).trans_le (mem_above.mp he))) b
  · apply chainMax_le (zero_le_maxZero ..)
    intro t hsub ht
    by_cases h : t.Nonempty
    · obtain ⟨d, hd, hmin⟩ := chain_min h ht
      exact (sum_chain_le b (fun e he => mem_above.mpr (hmin e he)) ht).trans
        (le_maxZero (height b) (hsub hd))
    · simp [not_nonempty_iff_eq_empty.mp h, zero_le_maxZero]

variable [IsOrderedAddMonoid R]

theorem height_rec (b : P → R) (hb : ∀ i, 0 ≤ b i) (c : P) :
    height b c = b c + maxZero (strictlyAbove c) (height b) := by
  classical
  rw [maxStrictHeight_eq_chainMax]
  apply le_antisymm
  · apply chainMax_le (add_nonneg (hb c) (zero_le_chainMax _ _))
    intro t hsub ht
    by_cases hc : c ∈ t
    · rw [← sum_erase_add _ _ hc, add_comm _ (b c)]
      apply add_le_add_right
      apply sum_chain_le b _ (ht.mono (erase_subset _ _))
      intro d hd
      have hne := (mem_erase.mp hd).1
      exact mem_strictlyAbove.mpr (lt_of_le_of_ne (mem_above.mp (hsub (mem_erase.mp hd).2)) hne.symm)
    · have ht' : t ⊆ strictlyAbove c := by
        intro d hd
        exact mem_strictlyAbove.mpr (lt_of_le_of_ne (mem_above.mp (hsub hd))
          (fun h => hc (h.symm ▸ hd)))
      exact (sum_chain_le b ht' ht).trans (le_add_of_nonneg_left (hb c))
  · have hc : b c ≤ height b c := by
      simpa only [sum_singleton, height] using sum_chain_le b (singleton_subset_iff.mpr (mem_above.mpr le_rfl))
        (by rw [coe_singleton]; exact IsChain.singleton)
    rw [← le_sub_iff_add_le']
    apply chainMax_le (sub_nonneg.mpr hc)
    intro t hsub ht
    have hct : c ∉ t := fun h => (lt_irrefl c) (mem_strictlyAbove.mp (hsub h))
    have hchain : IsChain (· ≤ ·) (↑(insert c t) : Set P) := by
      rw [coe_insert]
      exact ht.insert fun d hd _ => Or.inl (mem_strictlyAbove.mp (hsub hd)).le
    apply le_sub_iff_add_le.mpr
    rw [add_comm, ← sum_insert hct]
    exact sum_chain_le b (by
      intro d hd
      rcases mem_insert.mp hd with rfl | h
      · exact mem_above.mpr le_rfl
      · exact mem_above.mpr (mem_strictlyAbove.mp (hsub h)).le) hchain

/-- Recover the height from its successive gaps. -/
theorem height_of_gaps {a : P → R} (ha : Antitone a) (ha₀ : ∀ c, 0 ≤ a c) :
    height (fun c => a c - maxZero (strictlyAbove c) a) = a := by
  let b := fun c => a c - maxZero (strictlyAbove c) a
  have hb (c : P) : 0 ≤ b c := sub_nonneg.mpr (maxZero_le_iff.mpr
    ⟨ha₀ c, fun d hd => ha (mem_strictlyAbove.mp hd).le⟩)
  funext c
  change height b c = a c
  induction c using WellFoundedGT.induction with
  | ind c ih =>
    rw [height_rec b hb c, maxZero_congr (fun d hd => ih d (mem_strictlyAbove.mp hd))]
    exact sub_add_cancel _ _

omit [IsOrderedAddMonoid R] in
theorem chainMax_dual (b : P → R) :
    chainMax (univ : Finset Pᵒᵈ) (fun c => b (OrderDual.ofDual c)) = chainMax univ b := by
  apply le_antisymm
  · apply chainMax_le (zero_le_chainMax _ _)
    intro t _ ht
    apply sum_chain_le (P := P) b (t := t) (subset_univ _)
    intro i hi j hj hne
    exact (ht (x := OrderDual.toDual i) (y := OrderDual.toDual j) hi hj hne).symm
  · apply chainMax_le (zero_le_chainMax _ _)
    intro t _ ht
    apply sum_chain_le (P := Pᵒᵈ) (fun c => b (OrderDual.ofDual c)) (t := t) (subset_univ _)
    intro i hi j hj hne
    exact (ht (x := OrderDual.ofDual i) (y := OrderDual.ofDual j) hi hj hne).symm

end Chain

end AthanasiadisChapotonPolar
end

-- ===== from lean/Conjectures/AthanasiadisChapotonTransfer.lean =====
section
/-! Reversal preserves the chain weights and the class deficits of each vector. -/

namespace AthanasiadisChapotonPolar

open Finset

section Transfer

variable {E P R : Type*} [Fintype E] [PartialOrder P]
variable [AddCommGroup R] [LinearOrder R]
variable (owner : E → P)

noncomputable def upperCoordinates (c : P) : Finset E := by
  classical
  exact univ.filter fun i => c ≤ owner i

@[simp] theorem mem_upperCoordinates {i : E} {c : P} :
    i ∈ upperCoordinates owner c ↔ c ≤ owner i := by
  classical
  simp [upperCoordinates]

/-- The least nonnegative, order-reversing class majorant of a vector. -/
noncomputable def majorant (z : E → R) (c : P) : R :=
  maxZero (upperCoordinates owner c) z

theorem majorant_nonneg (z : E → R) (c : P) : 0 ≤ majorant owner z c := zero_le_maxZero _ _

theorem majorant_antitone (z : E → R) : Antitone (majorant owner z) := by
  intro c d h
  exact maxZero_mono_set (fun i hi => (mem_upperCoordinates owner).mpr
    (h.trans ((mem_upperCoordinates owner).mp hi))) z

theorem le_majorant (z : E → R) (i : E) : z i ≤ majorant owner z (owner i) :=
  le_maxZero _ ((mem_upperCoordinates owner).mpr le_rfl)

theorem majorant_le_of {z : E → R} {a : P → R} (ha : Antitone a) (ha₀ : ∀ c, 0 ≤ a c)
    (hz : ∀ i, z i ≤ a (owner i)) (c : P) : majorant owner z c ≤ a c :=
  maxZero_le_iff.mpr ⟨ha₀ c, fun i hi => (hz i).trans (ha ((mem_upperCoordinates owner).mp hi))⟩

variable [Fintype P] [IsOrderedAddMonoid R]

noncomputable def gauge (z : E → R) : R :=
  maxZero univ (majorant owner z) + ∑ i, (majorant owner z (owner i) - z i)

/-- Weights and deficits in the transfer. A positive weight requires one zero
deficit in its class. -/
@[ext]
structure TransferData where
  weights : P → R
  deficits : E → R
  weights_nonneg : ∀ c, 0 ≤ weights c
  deficits_nonneg : ∀ i, 0 ≤ deficits i
  zero_in_class : ∀ c, 0 < weights c → ∃ i, owner i = c ∧ deficits i = 0

noncomputable def encode (z : E → R) : TransferData (R := R) owner := by
  let a := majorant owner z
  let b := fun c => a c - maxZero (strictlyAbove c) a
  refine ⟨b, fun i => a (owner i) - z i, ?_, fun i => sub_nonneg.mpr (le_majorant owner z i), ?_⟩
  · intro c
    exact sub_nonneg.mpr (maxZero_le_iff.mpr ⟨majorant_nonneg owner z c,
      fun d hd => majorant_antitone owner z (mem_strictlyAbove.mp hd).le⟩)
  · intro c hc
    have hgap : maxZero (strictlyAbove c) a < a c := sub_pos.mp hc
    have ha₀ : 0 < a c := (zero_le_maxZero _ _).trans_lt hgap
    obtain hz | ⟨i, hi, he⟩ := maxZero_eq_zero_or_attained (upperCoordinates owner c) z
    · exact (ha₀.ne' hz).elim
    · have hci := (mem_upperCoordinates owner).mp hi
      have hite : owner i = c := by
        by_contra hn
        have ht : c < owner i := lt_of_le_of_ne hci (Ne.symm hn)
        have hle : a (owner i) ≤ maxZero (strictlyAbove c) a := le_maxZero a (mem_strictlyAbove.mpr ht)
        exact (not_lt_of_ge ((he ▸ le_majorant owner z i).trans hle)) hgap
      exact ⟨i, hite, sub_eq_zero.mpr (by rw [hite]; exact he.symm)⟩

noncomputable def decode (D : TransferData (R := R) owner) (i : E) : R :=
  height D.weights (owner i) - D.deficits i

theorem majorant_decode (D : TransferData (R := R) owner) :
    majorant owner (decode owner D) = height D.weights := by
  let a := height D.weights
  let z := decode owner D
  have hupper (c : P) : majorant owner z c ≤ a c :=
    majorant_le_of owner (height_antitone _) (height_nonneg _)
      (fun i => sub_le_self _ (D.deficits_nonneg i)) c
  funext c
  apply le_antisymm (hupper c)
  induction c using WellFoundedGT.induction with
  | ind c ih =>
    by_cases hpos : 0 < D.weights c
    · obtain ⟨i, hi, hz⟩ := D.zero_in_class c hpos
      exact (le_maxZero z ((mem_upperCoordinates owner).mpr (show c ≤ owner i by rw [hi]))).trans_eq'
        (by simp [z, decode, hi, hz, a])
    · have hb : D.weights c = 0 := le_antisymm (le_of_not_gt hpos) (D.weights_nonneg c)
      have ha : a c = maxZero (strictlyAbove c) a := by
        dsimp only [a]
        rw [height_rec _ D.weights_nonneg, hb, zero_add]
      rw [ha]
      exact maxZero_le_iff.mpr ⟨majorant_nonneg owner z c, fun d hd =>
        (ih d (mem_strictlyAbove.mp hd)).trans
          (majorant_antitone owner z (mem_strictlyAbove.mp hd).le)⟩

theorem decode_encode (z : E → R) : decode owner (encode owner z) = z := by
  have h : height (encode owner z).weights = majorant owner z :=
    height_of_gaps (majorant_antitone owner z) (majorant_nonneg owner z)
  funext i
  unfold decode
  rw [h]
  change majorant owner z (owner i) - (majorant owner z (owner i) - z i) = z i
  abel

theorem encode_decode (D : TransferData (R := R) owner) : encode owner (decode owner D) = D := by
  ext c
  · change majorant owner (decode owner D) c -
      maxZero (strictlyAbove c) (majorant owner (decode owner D)) = _
    rw [majorant_decode, height_rec _ D.weights_nonneg]
    exact add_sub_cancel_right _ _
  · change majorant owner (decode owner D) (owner c) - decode owner D c = _
    rw [majorant_decode, decode]
    abel

noncomputable def encoding : (E → R) ≃ TransferData (R := R) owner :=
  ⟨encode owner, decode owner, decode_encode owner, encode_decode owner⟩

theorem gauge_decode (D : TransferData (R := R) owner) :
    gauge owner (decode owner D) = chainMax univ D.weights + ∑ i, D.deficits i := by
  unfold gauge
  rw [majorant_decode, maxHeight_eq_chainMax]
  congr 1
  apply sum_congr rfl
  intro i _
  unfold decode
  abel

/-- The transfer to the opposite order keeps both the weights and deficits. -/
noncomputable def reversal : (E → R) ≃ (E → R) :=
  (encoding owner).trans (encoding (fun i => OrderDual.toDual (owner i))).symm

theorem gauge_reversal (z : E → R) :
    gauge (fun i => OrderDual.toDual (owner i)) (reversal owner z) = gauge owner z := by
  have h₁ := gauge_decode (fun i => OrderDual.toDual (owner i))
    (show TransferData (R := R) (fun i => OrderDual.toDual (owner i)) from encode owner z)
  have h₂ := gauge_decode owner (encode owner z)
  change gauge (fun i => OrderDual.toDual (owner i))
    (decode (fun i => OrderDual.toDual (owner i)) (encode owner z)) = _
  rw [h₁]
  calc
    _ = chainMax univ (encode owner z).weights + ∑ i, (encode owner z).deficits i :=
      congrArg (· + ∑ i, (encode owner z).deficits i) (chainMax_dual (encode owner z).weights)
    _ = _ := by simpa only [decode_encode] using h₂.symm

end Transfer

end AthanasiadisChapotonPolar
end

-- ===== from lean/Conjectures/AthanasiadisChapotonGauge.lean =====
section
/-! The dilation gauge of the actual convex hull of polar-preorder generators. -/

namespace AthanasiadisChapotonPolar

open Finset Set
open scoped Pointwise

variable {E P : Type*} [PartialOrder P]
variable (owner : E → P)

noncomputable def idealVector (I : Set E) : E → ℝ := by
  classical
  exact fun i => if i ∈ I then 1 else 0

noncomputable def negativeUnit (i : E) : E → ℝ := by
  classical
  exact fun j => if j = i then -1 else 0

def IsIdeal (I : Set E) : Prop :=
  ∀ ⦃i j : E⦄, owner i ≤ owner j → j ∈ I → i ∈ I

/-- The source polar polytope, with the zero generator included. -/
noncomputable def polar : Set (E → ℝ) :=
  convexHull ℝ (Set.range negativeUnit ∪ {v | ∃ I : Set E, IsIdeal owner I ∧ idealVector I = v})

theorem idealVector_mem_polar {I : Set E} (hI : IsIdeal owner I) : idealVector I ∈ polar owner :=
  subset_convexHull ℝ _ (Or.inr ⟨I, hI, rfl⟩)

theorem negativeUnit_mem_polar (i : E) : negativeUnit i ∈ polar owner :=
  subset_convexHull ℝ _ (Or.inl ⟨i, rfl⟩)

theorem zero_mem_polar : (0 : E → ℝ) ∈ polar owner := by
  have h := idealVector_mem_polar owner (I := ∅) (by simp [IsIdeal])
  have he : idealVector (∅ : Set E) = 0 := by funext i; simp [idealVector]
  rwa [he] at h

private theorem maxZero_add_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    maxZero s (fun i => f i + g i) ≤ maxZero s f + maxZero s g :=
  maxZero_le_iff.mpr ⟨add_nonneg (zero_le_maxZero ..) (zero_le_maxZero ..),
    fun _ hi => add_le_add (le_maxZero f hi) (le_maxZero g hi)⟩

theorem maxZero_smul {ι : Type*} (s : Finset ι) (f : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    maxZero s (fun i => t * f i) = t * maxZero s f := by
  apply le_antisymm
  · exact maxZero_le_iff.mpr ⟨mul_nonneg ht (zero_le_maxZero ..),
      fun _ hi => mul_le_mul_of_nonneg_left (le_maxZero f hi) ht⟩
  · rcases maxZero_eq_zero_or_attained s f with he | ⟨i, hi, he⟩
    · rw [he, mul_zero]
      exact zero_le_maxZero ..
    · rw [← he]
      exact le_maxZero (fun j => t * f j) hi

variable [Fintype E] [Fintype P]

private theorem gauge_smul (z : E → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    gauge owner (t • z) = t * gauge owner z := by
  have hmaj : majorant owner (t • z) = fun c => t * majorant owner z c := by
    funext c
    exact maxZero_smul _ _ ht
  unfold gauge
  rw [hmaj, maxZero_smul _ _ ht, mul_add, Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  change t * majorant owner z (owner i) - t * z i = _
  ring

private theorem gauge_add_le (x y : E → ℝ) :
    gauge owner (x + y) ≤ gauge owner x + gauge owner y := by
  have hmaj (c : P) : majorant owner (x + y) c ≤ majorant owner x c + majorant owner y c :=
    maxZero_add_le _ x y
  have hm : maxZero univ (majorant owner (x + y)) ≤
      maxZero univ (majorant owner x) + maxZero univ (majorant owner y) :=
    maxZero_le_iff.mpr ⟨add_nonneg (zero_le_maxZero ..) (zero_le_maxZero ..), fun c hc =>
      (hmaj c).trans (add_le_add (le_maxZero _ hc) (le_maxZero _ hc))⟩
  have hd : (∑ i, (majorant owner (x + y) (owner i) - (x + y) i)) ≤
      (∑ i, ((majorant owner x (owner i) - x i) + (majorant owner y (owner i) - y i))) := by
    apply sum_le_sum
    intro i _
    have h := hmaj (owner i)
    change majorant owner (x + y) (owner i) - (x i + y i) ≤ _
    linarith only [h]
  simp only [sum_add_distrib] at hd
  unfold gauge
  linarith only [hm, hd]

private theorem gauge_negativeUnit_le (i : E) : gauge owner (negativeUnit i) ≤ 1 := by
  classical
  have hn (j : E) : negativeUnit i j ≤ 0 := by unfold negativeUnit; split <;> norm_num
  have hmaj : majorant owner (negativeUnit i) = 0 := by
    funext c
    exact le_antisymm (maxZero_le_iff.mpr ⟨le_rfl, fun j _ => hn j⟩)
      (majorant_nonneg owner _ _)
  have hmax : maxZero (univ : Finset P) (0 : P → ℝ) = 0 :=
    le_antisymm (maxZero_le_iff.mpr ⟨le_rfl, fun _ _ => le_rfl⟩) (zero_le_maxZero ..)
  simp [gauge, hmaj, hmax, negativeUnit, neg_ite]

private theorem gauge_idealVector_le {I : Set E} (hI : IsIdeal owner I) :
    gauge owner (idealVector I) ≤ 1 := by
  classical
  have he (i : E) : majorant owner (idealVector I) (owner i) = idealVector I i := by
    refine le_antisymm (maxZero_le_iff.mpr ⟨?_, ?_⟩) (le_majorant owner _ _)
    · unfold idealVector
      split <;> norm_num
    · intro j hj
      by_cases h : j ∈ I
      · simp [idealVector, h, hI ((mem_upperCoordinates owner).mp hj) h]
      · simp [idealVector, h]
        split <;> norm_num
  have hmax : maxZero univ (majorant owner (idealVector I)) ≤ 1 :=
    maxZero_le_iff.mpr ⟨zero_le_one, fun _ _ => maxZero_le_iff.mpr
      ⟨zero_le_one, fun i _ => by unfold idealVector; split <;> norm_num⟩⟩
  simpa [gauge, he] using hmax

private theorem gauge_le_one_of_mem {z : E → ℝ} (hz : z ∈ polar owner) : gauge owner z ≤ 1 := by
  apply convexHull_min (s := _) (t := {v | gauge owner v ≤ 1}) _ _ hz
  · rintro v (⟨i, rfl⟩ | ⟨I, hI, rfl⟩)
    · exact gauge_negativeUnit_le owner i
    · exact gauge_idealVector_le owner hI
  · intro x hx y hy a b ha hb hab
    change gauge owner (a • x + b • y) ≤ 1
    calc
      _ ≤ gauge owner (a • x) + gauge owner (b • y) := gauge_add_le owner _ _
      _ = _ := by rw [gauge_smul owner x ha, gauge_smul owner y hb]
      _ ≤ _ := by
        change gauge owner x ≤ 1 at hx
        change gauge owner y ≤ 1 at hy
        linarith only [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb, hab]

omit [Fintype E] [Fintype P] in
private theorem add_mem_polar_dilate {x y : E → ℝ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hx : x ∈ s • polar owner) (hy : y ∈ t • polar owner) :
    x + y ∈ (s + t) • polar owner := by
  have hc : Convex ℝ (polar owner) := convex_convexHull ℝ _
  rw [hc.add_smul hs ht]
  exact Set.add_mem_add hx hy

omit [Fintype E] [Fintype P] in
private theorem enlarge_polar_dilate {x : E → ℝ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hx : x ∈ s • polar owner) : x ∈ t • polar owner := by
  have hz : (0 : E → ℝ) ∈ (t - s) • polar owner := by
    simpa only [smul_zero] using Set.smul_mem_smul_set (a := t - s) (zero_mem_polar owner)
  have h := add_mem_polar_dilate owner hs (sub_nonneg.mpr hst) hx hz
  rw [add_zero, add_sub_cancel] at h
  exact h

private noncomputable def positiveIndices (w : E → ℝ) : Finset E := by
  classical
  exact univ.filter (fun i => 0 < w i)

private theorem positiveIndices_mem {w : E → ℝ} {i : E} :
    i ∈ positiveIndices w ↔ 0 < w i := by
  classical
  simp [positiveIndices]

omit [Fintype P] in
private theorem antitone_mem_dilate_aux (n : ℕ) (w : E → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ha : ∀ i j, owner i ≤ owner j → w j ≤ w i) (hc : (positiveIndices w).card = n) :
    w ∈ maxZero univ w • polar owner := by
  classical
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    let S := positiveIndices w
    by_cases hn : S.Nonempty
    · let δ := (S.image w).min' (hn.image _)
      obtain ⟨i, hi, hwi⟩ := mem_image.mp (min'_mem (S.image w) (hn.image _))
      have heδ : w i = δ := hwi
      have hδ : 0 < δ := heδ ▸ positiveIndices_mem.mp hi
      have hδle (j : E) (hj : 0 < w j) : δ ≤ w j :=
        min'_le _ _ (mem_image_of_mem _ (positiveIndices_mem.mpr hj))
      let v : E → ℝ := fun j => max 0 (w j - δ)
      have hv (j : E) : 0 ≤ v j := le_max_left ..
      have hva (j k : E) (hjk : owner j ≤ owner k) : v k ≤ v j :=
        max_le_max_left 0 (sub_le_sub_right (ha j k hjk) _)
      have hvc : (positiveIndices v).card < n := by
        rw [← hc]
        apply Finset.card_lt_card
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨?_, ?_⟩
        · intro j hj
          have h := positiveIndices_mem.mp hj
          change 0 < max 0 (w j - δ) at h
          exact positiveIndices_mem.mpr (hδ.trans (sub_pos.mp ((lt_max_iff.mp h).resolve_left (lt_irrefl 0))))
        · intro he
          have hj' : i ∈ positiveIndices w := hi
          have hj := positiveIndices_mem.mp (he.symm ▸ hj')
          simp [v, heδ] at hj
      have hv_mem := ih _ hvc v hv hva rfl
      let I : Set E := {j | 0 < w j}
      have hI : IsIdeal owner I := by
        intro j k h hj
        exact (show 0 < w k from hj).trans_le (ha j k h)
      have hw_eq : w = δ • idealVector I + v := by
        funext j
        change w j = δ * idealVector I j + max 0 (w j - δ)
        by_cases h : 0 < w j
        · simp [idealVector, I, h, max_eq_right (sub_nonneg.mpr (hδle j h))]
        · have hj : w j = 0 := le_antisymm (le_of_not_gt h) (hw j)
          simp [idealVector, I, hj, hδ.le]
      have hmax : maxZero univ w = δ + maxZero univ v := by
        have hδM : δ ≤ maxZero univ w := heδ ▸ le_maxZero w (mem_univ i)
        apply le_antisymm
        · refine maxZero_le_iff.mpr ⟨add_nonneg hδ.le (zero_le_maxZero ..), fun j _ => ?_⟩
          have hvj := le_maxZero v (mem_univ j)
          change max 0 (w j - δ) ≤ _ at hvj
          linarith only [(le_max_right (0 : ℝ) (w j - δ)).trans hvj]
        · rw [← le_sub_iff_add_le']
          refine maxZero_le_iff.mpr ⟨sub_nonneg.mpr hδM, fun j _ => ?_⟩
          exact max_le (sub_nonneg.mpr hδM)
            (sub_le_sub_right (le_maxZero _ (mem_univ j)) _)
      have hs := Set.smul_mem_smul_set (a := δ) (idealVector_mem_polar owner hI)
      rw [hmax]
      exact hw_eq ▸ add_mem_polar_dilate owner hδ.le (zero_le_maxZero ..) hs hv_mem
    · have he : w = 0 := by
        funext i
        have h : ¬ 0 < w i := fun hh => hn ⟨i, positiveIndices_mem.mpr hh⟩
        exact le_antisymm (le_of_not_gt h) (hw i)
      rw [he]
      simpa only [smul_zero] using Set.smul_mem_smul_set
        (a := maxZero (univ : Finset E) (0 : E → ℝ)) (zero_mem_polar owner)

omit [Fintype P] in
private theorem deficit_mem_dilate (d : E → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (-d) ∈ (∑ i, d i) • polar owner := by
  classical
  have h (s : Finset E) : (∑ i ∈ s, d i • negativeUnit i) ∈ (∑ i ∈ s, d i) • polar owner := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [sum_empty, smul_zero] using Set.smul_mem_smul_set (a := (0 : ℝ)) (zero_mem_polar owner)
    | insert i s hi ih =>
      rw [sum_insert hi, sum_insert hi]
      exact add_mem_polar_dilate owner (hd i) (sum_nonneg fun j _ => hd j)
        (Set.smul_mem_smul_set (negativeUnit_mem_polar owner i)) ih
  have he : (∑ i, d i • negativeUnit i) = -d := by
    funext j
    simp [negativeUnit, mul_ite, Pi.smul_apply, Pi.neg_apply, eq_comm (a := j)]
  exact he ▸ h univ

/-- Membership in a dilate of the literal hull is equivalent to the gauge inequality. -/
theorem mem_polar_dilate_iff {m : ℝ} (hm : 0 ≤ m) (z : E → ℝ) :
    z ∈ m • polar owner ↔ gauge owner z ≤ m := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [gauge_smul owner y hm]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (gauge_le_one_of_mem owner hy) hm
  · intro hz
    let a := majorant owner z
    let w := fun i => a (owner i)
    let d := fun i => w i - z i
    have ha : ∀ i j, owner i ≤ owner j → w j ≤ w i := fun _ _ h => majorant_antitone owner z h
    have hw (i : E) : 0 ≤ w i := majorant_nonneg owner z _
    have hd (i : E) : 0 ≤ d i := sub_nonneg.mpr (le_majorant owner z i)
    have hww := antitone_mem_dilate_aux owner _ w hw ha rfl
    have hmax : maxZero univ w ≤ maxZero univ a := maxZero_le_iff.mpr
      ⟨zero_le_maxZero .., fun i _ => le_maxZero a (mem_univ (owner i))⟩
    have hwd : w + (-d) = z := by funext i; change w i + -(w i - z i) = z i; ring
    have hsum := add_mem_polar_dilate owner (zero_le_maxZero ..) (sum_nonneg fun i _ => hd i)
      hww (deficit_mem_dilate owner d hd)
    rw [hwd] at hsum
    apply enlarge_polar_dilate owner (add_nonneg (zero_le_maxZero ..) (sum_nonneg fun i _ => hd i))
      _ hsum
    exact (add_le_add_left hmax _).trans hz

end AthanasiadisChapotonPolar
end

-- ===== from lean/Conjectures/AthanasiadisChapotonPolar.lean =====
section
/-! Athanasiadis–Chapoton Conjecture 6.2 for arbitrary finite preorders. -/

namespace AthanasiadisChapotonPolar

open Finset Set
open scoped Pointwise

variable {E P : Type*}

section Lattice

variable [Fintype E] [Fintype P] [PartialOrder P]

private theorem maxZero_intCast {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    maxZero s (fun i => (f i : ℝ)) = ((maxZero s f : ℤ) : ℝ) := by
  apply le_antisymm
  · refine maxZero_le_iff.mpr ⟨?_, ?_⟩
    · exact_mod_cast zero_le_maxZero s f
    · intro i hi
      exact_mod_cast le_maxZero f hi
  · rcases maxZero_eq_zero_or_attained s f with h | ⟨i, hi, h⟩
    · rw [h, Int.cast_zero]
      exact zero_le_maxZero ..
    · rw [← h]
      exact le_maxZero (fun j => (f j : ℝ)) hi

theorem gauge_intCast (owner : E → P) (z : E → ℤ) :
    gauge owner (fun i => (z i : ℝ)) = ((gauge owner z : ℤ) : ℝ) := by
  have hm : majorant owner (fun i => (z i : ℝ)) = fun c => ((majorant owner z c : ℤ) : ℝ) := by
    funext c
    exact maxZero_intCast _ _
  simp [gauge, hm, maxZero_intCast, Int.cast_sum]


private theorem height_intCast (b : P → ℤ) (c : P) :
    height (fun j => (b j : ℝ)) c = ((height b c : ℤ) : ℝ) := by
  classical
  simp only [height, chainMax, ← Int.cast_sum, maxZero_intCast]

/-- The same reversal formulas preserve the integer lattice inside real space. -/
theorem reversal_intCast (owner : E → P) (z : E → ℤ) (i : E) :
    reversal owner (fun j => (z j : ℝ)) i = ((reversal owner z i : ℤ) : ℝ) := by
  let zR := fun j => (z j : ℝ)
  let g := fun j => OrderDual.toDual (owner j)
  have hm : majorant owner zR = fun c => ((majorant owner z c : ℤ) : ℝ) := by
    funext c
    exact maxZero_intCast _ _
  have hw : (encode owner zR).weights = fun c => (((encode owner z).weights c : ℤ) : ℝ) := by
    funext c
    change majorant owner zR c - maxZero (strictlyAbove c) (majorant owner zR) =
      ((majorant owner z c - maxZero (strictlyAbove c) (majorant owner z) : ℤ) : ℝ)
    rw [hm, maxZero_intCast, Int.cast_sub]
  have hwd := congrArg (fun b : P → ℝ => fun c : Pᵒᵈ => b (OrderDual.ofDual c)) hw
  change height (P := Pᵒᵈ) (fun c => (encode owner zR).weights (OrderDual.ofDual c)) (g i) -
    (majorant owner zR (owner i) - zR i) =
    ((height (P := Pᵒᵈ) (fun c => (encode owner z).weights (OrderDual.ofDual c)) (g i) -
      (majorant owner z (owner i) - z i) : ℤ) : ℝ)
  rw [hwd, height_intCast (P := Pᵒᵈ), hm, Int.cast_sub, Int.cast_sub]

private theorem height_smul (b : P → ℝ) (c : P) {t : ℝ} (ht : 0 ≤ t) :
    height (fun j => t * b j) c = t * height b c := by
  classical
  unfold height chainMax
  simp_rw [← mul_sum]
  exact maxZero_smul _ _ ht

theorem reversal_smul (owner : E → P) (z : E → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    reversal owner (t • z) = t • reversal owner z := by
  let g := fun i => OrderDual.toDual (owner i)
  have hm : majorant owner (t • z) = fun c => t * majorant owner z c := by
    funext c
    exact maxZero_smul _ _ ht
  have hw : (fun c : Pᵒᵈ => (encode owner (t • z)).weights (OrderDual.ofDual c)) =
      (fun c : Pᵒᵈ => t * (encode owner z).weights (OrderDual.ofDual c)) := by
    funext c
    let j := OrderDual.ofDual c
    change majorant owner (t • z) j - maxZero (strictlyAbove j) (majorant owner (t • z)) =
      t * (majorant owner z j - maxZero (strictlyAbove j) (majorant owner z))
    rw [hm, maxZero_smul _ _ ht, mul_sub]
  funext i
  change height (P := Pᵒᵈ) (fun c => (encode owner (t • z)).weights (OrderDual.ofDual c)) (g i) -
    (majorant owner (t • z) (owner i) - t * z i) =
    t * (height (P := Pᵒᵈ) (fun c => (encode owner z).weights (OrderDual.ofDual c)) (g i) -
      (majorant owner z (owner i) - z i))
  rw [hw, height_smul (P := Pᵒᵈ) _ _ ht, hm]
  ring

private theorem continuous_maxZero {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => maxZero s (fun i => f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he (x : X) : maxZero ∅ (fun i => f i x) = 0 :=
      le_antisymm (maxZero_le_iff.mpr ⟨le_rfl, by simp⟩) (zero_le_maxZero ..)
    simp_rw [he]
    exact continuous_const
  | insert i s hi ih =>
    have he (x : X) : maxZero (insert i s) (fun j => f j x) =
        max (f i x) (maxZero s (fun j => f j x)) := by
      apply le_antisymm
      · refine maxZero_le_iff.mpr ⟨(zero_le_maxZero ..).trans (le_max_right ..), ?_⟩
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact le_max_left ..
        · exact (le_maxZero (fun j => f j x) hk).trans (le_max_right ..)
      · exact max_le (le_maxZero (fun j => f j x) (mem_insert_self _ _))
          (maxZero_mono_set (Finset.subset_insert _ _) _)
    simp_rw [he]
    exact (hf _ (mem_insert_self _ _)).max (ih fun j hj => hf _ (mem_insert_of_mem hj))

private theorem continuous_reversal (owner : E → P) :
    Continuous (reversal owner : (E → ℝ) → (E → ℝ)) := by
  have hm (c : P) : Continuous (fun z : E → ℝ => majorant owner z c) :=
    continuous_maxZero _ (fun j (z : E → ℝ) => z j) (fun j _ => continuous_apply j)
  have hb (c : P) : Continuous (fun z : E → ℝ => (encode owner z).weights c) :=
    (hm c).sub (continuous_maxZero _ (fun j z => majorant owner z j) (fun j _ => hm j))
  apply continuous_pi
  intro i
  change Continuous (fun z : E → ℝ =>
    height (P := Pᵒᵈ) (encode owner z).weights (OrderDual.toDual (owner i)) -
      (majorant owner z (owner i) - z i))
  apply Continuous.sub _ ((hm _).sub (continuous_apply _))
  unfold height chainMax
  exact continuous_maxZero _ _ (fun _ _ => continuous_finsetSum _ (fun j _ => hb j))

private noncomputable def reversalHomeomorph (owner : E → P) : (E → ℝ) ≃ₜ (E → ℝ) where
  toEquiv := reversal owner
  continuous_toFun := continuous_reversal owner
  continuous_invFun := continuous_reversal (fun i => OrderDual.toDual (owner i))

end Lattice

variable (E) [Preorder E]

/-- The literal negative basis and nonempty ideal-vector generators from the source. -/
noncomputable def originalGenerators : Set (E → ℝ) :=
  Set.range negativeUnit ∪ {v | ∃ I : Set E, IsLowerSet I ∧ I.Nonempty ∧ idealVector I = v}

/-- The polar preorder polytope, including the usual zero-dimensional convention. -/
noncomputable def preorderPolar : Set (E → ℝ) :=
  convexHull ℝ (insert 0 (originalGenerators E))

theorem preorderPolar_eq_original [Fintype E] [Nonempty E] :
    preorderPolar E = convexHull ℝ (originalGenerators E) := by
  classical
  have one_mem : idealVector (univ : Set E) ∈ originalGenerators E :=
    Or.inr ⟨univ, by simp [IsLowerSet], univ_nonempty, rfl⟩
  have h0 : (0 : E → ℝ) ∈ convexHull ℝ (originalGenerators E) := by
    let f : Option E → E → ℝ := fun i => i.elim (idealVector univ) negativeUnit
    let w : ℝ := (Fintype.card E + 1 : ℝ)⁻¹
    have hw : 0 < w := by dsimp [w]; positivity
    apply mem_convexHull_of_exists_fintype (fun _ : Option E => w) f (fun _ => hw.le)
    · simp [nsmul_eq_mul, w, show (Fintype.card E : ℝ) + 1 ≠ 0 by positivity]
    · intro i
      cases i with
      | none => exact one_mem
      | some i => exact Or.inl ⟨i, rfl⟩
    · funext j
      simp [Fintype.sum_option, f, idealVector, negativeUnit, Pi.smul_apply,
        mul_ite, eq_comm (a := j)]
  refine subset_antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
    (convexHull_mono (subset_insert _ _))
  intro x h
  rcases mem_insert_iff.mp h with rfl | hx
  · exact h0
  · exact subset_convexHull ℝ _ hx

private abbrev Classes := Antisymmetrization E (· ≤ ·)

private def classOf : E → Classes E := toAntisymmetrization (· ≤ ·)

private theorem preorderPolar_eq_hull {P : Type*} [PartialOrder P] (owner : E → P)
    (h : ∀ i j, owner i ≤ owner j ↔ i ≤ j) :
    preorderPolar E = polar owner := by
  unfold preorderPolar polar
  congr 1
  ext x
  simp only [originalGenerators, mem_insert_iff, mem_union, mem_ofPred_eq]
  constructor
  · rintro (rfl | hh | ⟨I, hI, _, rfl⟩)
    · exact Or.inr ⟨∅, by simp [IsIdeal], by ext i; simp [idealVector]⟩
    · exact Or.inl hh
    · refine Or.inr ⟨I, ?_, rfl⟩
      intro i j hle hj
      exact hI ((h i j).mp hle) hj
  · rintro (hh | ⟨I, hI, rfl⟩)
    · exact Or.inr (Or.inl hh)
    · by_cases hn : I.Nonempty
      · refine Or.inr (Or.inr ⟨I, ?_, hn, rfl⟩)
        intro i j hle hj
        exact hI ((h j i).mpr hle) hj
      · have hi : I = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
        left
        ext i
        simp [hi, idealVector]

/-- Integer lattice points of the dilated polytope. The scale is a natural number. -/
def LatticePoints (Q : Set (E → ℝ)) (m : ℕ) :=
  {z : E → ℤ // (fun i => (z i : ℝ)) ∈ (m : ℝ) • Q}

section General

variable [Fintype E]

@[instance_reducible] private noncomputable def classFintype : Fintype (Classes E) := by
  have : Finite (Classes E) := Finite.of_surjective (classOf E) (fun a =>
    ⟨ofAntisymmetrization (· ≤ ·) a, toAntisymmetrization_ofAntisymmetrization _ a⟩)
  exact Fintype.ofFinite _

omit [Preorder E] in
theorem latticePoints_finite {P : Type*} [Fintype P] [PartialOrder P]
    (owner : E → P) (m : ℕ) : Finite (LatticePoints E (polar owner) m) := by
  classical
  let bound : Finset ℤ := Finset.Icc (-(m : ℤ)) m
  have h (z : LatticePoints E (polar owner) m) : gauge owner z.val ≤ m := by
    have h := (mem_polar_dilate_iff owner (by positivity : (0 : ℝ) ≤ m) _).mp z.property
    rw [gauge_intCast] at h
    exact_mod_cast h
  have hbounds (z : LatticePoints E (polar owner) m) (i : E) : z.val i ∈ bound := by
    have hn (j : E) : 0 ≤ majorant owner z.val (owner j) - z.val j :=
      sub_nonneg.mpr (le_majorant owner z.val j)
    have hd : majorant owner z.val (owner i) - z.val i ≤
        ∑ j, (majorant owner z.val (owner j) - z.val j) :=
      single_le_sum (fun j _ => hn j) (mem_univ i)
    have hM : majorant owner z.val (owner i) ≤ maxZero univ (majorant owner z.val) :=
      le_maxZero _ (mem_univ _)
    have hsum := sum_nonneg (fun j (_ : j ∈ (univ : Finset E)) => hn j)
    have hb := h z
    unfold gauge at hb
    apply Finset.mem_Icc.mpr
    constructor
    · have hi := majorant_nonneg owner z.val (owner i)
      have htop := zero_le_maxZero (univ : Finset P) (majorant owner z.val)
      linarith only [hd, hb, hi, htop]
    · linarith only [hM, hb, hsum, le_majorant owner z.val i]
  apply Finite.of_injective (f := fun z : LatticePoints E (polar owner) m =>
    fun i : E => (⟨z.val i, hbounds z i⟩ : ↥bound))
  intro x y he
  exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun he i))

/-- The actual lattice-point bijection for a finite preorder and its reversal. -/
noncomputable def latticePointsEquiv (m : ℕ) :
    LatticePoints E (preorderPolar E) m ≃ LatticePoints E (preorderPolar Eᵒᵈ) m := by
  classical
  let f := classOf E
  let g := fun i : E => OrderDual.toDual (f i)
  have h₁ : preorderPolar E = polar f :=
    preorderPolar_eq_hull E f (fun _ _ => toAntisymmetrization_le_toAntisymmetrization_iff)
  have h₂ : preorderPolar Eᵒᵈ = polar g :=
    preorderPolar_eq_hull Eᵒᵈ g (fun _ _ => toAntisymmetrization_le_toAntisymmetrization_iff)
  let : Fintype (Classes E) := classFintype E
  rw [h₁, h₂]
  apply (reversal f : (E → ℤ) ≃ (E → ℤ)).subtypeEquiv
  intro z
  change (fun i => (z i : ℝ)) ∈ (m : ℝ) • polar f ↔
    (fun i => ((reversal f z) i : ℝ)) ∈ (m : ℝ) • polar g
  rw [mem_polar_dilate_iff _ (by positivity), mem_polar_dilate_iff _ (by positivity),
    gauge_intCast, gauge_intCast]
  change _ ↔ ((gauge (fun i => OrderDual.toDual (f i)) (reversal f z) : ℤ) : ℝ) ≤ _
  rw [gauge_reversal]

theorem preorder_latticePoints_finite (m : ℕ) : Finite (LatticePoints E (preorderPolar E) m) := by
  classical
  rw [preorderPolar_eq_hull E (classOf E) (fun _ _ => toAntisymmetrization_le_toAntisymmetrization_iff)]
  let : Fintype (Classes E) := classFintype E
  exact latticePoints_finite E (classOf E) m


/-- The real reversal map is a homeomorphism of the ambient coordinate space. -/
noncomputable def preorderReversal : (E → ℝ) ≃ₜ (E → ℝ) :=
  let : Fintype (Classes E) := classFintype E
  reversalHomeomorph (classOf E)

theorem preorderReversal_smul (z : E → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    preorderReversal E (t • z) = t • preorderReversal E z := by
  let : Fintype (Classes E) := classFintype E
  exact reversal_smul (classOf E) z ht

theorem preorderReversal_image_dilate {m : ℝ} (hm : 0 ≤ m) :
    preorderReversal E '' (m • preorderPolar E) = m • preorderPolar Eᵒᵈ := by
  let f := classOf E
  let g := fun i : E => OrderDual.toDual (f i)
  have h₁ : preorderPolar E = polar f :=
    preorderPolar_eq_hull E f (fun _ _ => toAntisymmetrization_le_toAntisymmetrization_iff)
  have h₂ : preorderPolar Eᵒᵈ = polar g :=
    preorderPolar_eq_hull Eᵒᵈ g (fun _ _ => toAntisymmetrization_le_toAntisymmetrization_iff)
  rw [h₁, h₂]
  let : Fintype (Classes E) := classFintype E
  have he (z : E → ℝ) : z ∈ m • polar f ↔ preorderReversal E z ∈ m • polar g := by
    rw [mem_polar_dilate_iff _ hm, mem_polar_dilate_iff _ hm]
    change _ ↔ gauge (fun i => OrderDual.toDual (f i)) (reversal f z) ≤ _
    rw [gauge_reversal]
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (he z).mp hz
  · intro hw
    refine ⟨(preorderReversal E).symm w, (he _).mpr ?_, (preorderReversal E).apply_symm_apply w⟩
    rw [Homeomorph.apply_symm_apply]
    exact hw

theorem latticePointCount_dual (m : ℕ) :
    Nat.card (LatticePoints E (preorderPolar E) m) =
      Nat.card (LatticePoints E (preorderPolar Eᵒᵈ) m) :=
  Nat.card_congr (latticePointsEquiv E m)

noncomputable def ehrhartSeries : PowerSeries ℤ :=
  PowerSeries.mk fun m => (Nat.card (LatticePoints E (preorderPolar E) m) : ℤ)

/-- Conjecture 6.2 in its equivalent Ehrhart-series formulation. -/
theorem ehrhartSeries_dual : ehrhartSeries E = ehrhartSeries Eᵒᵈ := by
  ext m
  simp only [ehrhartSeries, PowerSeries.coeff_mk]
  exact_mod_cast latticePointCount_dual E m

/-- Multiplying the common Ehrhart series by its dimension denominator also
gives equal numerator series. -/
theorem hStarSeries_dual :
    (1 - PowerSeries.X) ^ (Fintype.card E + 1) * ehrhartSeries E =
      (1 - PowerSeries.X) ^ (Fintype.card Eᵒᵈ + 1) * ehrhartSeries Eᵒᵈ := by
  rw [ehrhartSeries_dual E]
  rfl

end General
end AthanasiadisChapotonPolar
end

namespace AthanasiadisChapotonPolar

/-- Bridge: the source's preorder polar equals the platform's `polar` for the relation `≤`. -/
theorem preorderPolar_eq_platform (E : Type*) [Preorder E] :
    preorderPolar E =
      Prove2MeAthanasiadisChapotonPolar.polar (fun a b : E => a ≤ b) := by
  classical
  unfold preorderPolar Prove2MeAthanasiadisChapotonPolar.polar
  congr 1
  have hneg (i : E) : negativeUnit i = -Prove2MeAthanasiadisChapotonPolar.indicator {i} := by
    funext j
    simp only [negativeUnit, Prove2MeAthanasiadisChapotonPolar.indicator, Pi.neg_apply,
      Set.mem_singleton_iff]
    split_ifs <;> norm_num
  have hid (I : Set E) : idealVector I = Prove2MeAthanasiadisChapotonPolar.indicator I := by
    funext j
    simp [idealVector, Prove2MeAthanasiadisChapotonPolar.indicator]
  ext x
  simp only [originalGenerators, Set.mem_insert_iff, Set.mem_union, Set.mem_range,
    Set.mem_ofPred_eq]
  constructor
  · rintro (rfl | ⟨i, rfl⟩ | ⟨I, hI, _, rfl⟩)
    · refine Or.inr ⟨∅, fun _ _ _ h => h, ?_⟩
      rw [← hid]; funext j; simp [idealVector]
    · exact Or.inl ⟨i, (hneg i).symm⟩
    · exact Or.inr ⟨I, fun u v h hv => hI h hv, hid I⟩
  · rintro (⟨i, rfl⟩ | ⟨I, hI, rfl⟩)
    · exact Or.inr (Or.inl ⟨i, hneg i⟩)
    · by_cases hn : I.Nonempty
      · exact Or.inr (Or.inr ⟨I, fun a b h hb => hI b a h hb, hn, hid I⟩)
      · left
        rw [Set.not_nonempty_iff_eq_empty.mp hn, ← hid]
        funext j; simp [idealVector]

end AthanasiadisChapotonPolar

open Prove2MeAthanasiadisChapotonPolar

open scoped BigOperators Pointwise

theorem solution {V : Type*} [Fintype V] (r : V → V → Prop)
    (_href : ∀ u, r u u) (_htrans : ∀ u v w, r u v → r v w → r u w) :
    ∃ F : (V → ℝ) ≃ₜ (V → ℝ),
      (∀ (a : ℝ), 0 ≤ a → ∀ x : V → ℝ, F (a • x) = a • F x) ∧
      F '' polar r = polar (flip r) ∧
      F '' Set.range (intCast (V:=V)) = Set.range (intCast (V:=V)) := by
  classical
  letI : Preorder V :=
    { le := r, le_refl := _href, le_trans := _htrans }
  refine ⟨AthanasiadisChapotonPolar.preorderReversal V, ?_, ?_, ?_⟩
  · intro a ha x
    exact AthanasiadisChapotonPolar.preorderReversal_smul V x ha
  · have h := AthanasiadisChapotonPolar.preorderReversal_image_dilate V
      (m := 1) zero_le_one
    simp only [one_smul] at h
    rw [AthanasiadisChapotonPolar.preorderPolar_eq_platform V,
      AthanasiadisChapotonPolar.preorderPolar_eq_platform Vᵒᵈ] at h
    exact h
  · letI := AthanasiadisChapotonPolar.classFintype V
    have hint (z : V → ℤ) :
        AthanasiadisChapotonPolar.preorderReversal V (intCast z) =
          intCast (AthanasiadisChapotonPolar.reversal
            (AthanasiadisChapotonPolar.classOf V) z) := by
      funext i
      exact AthanasiadisChapotonPolar.reversal_intCast _ z i
    ext w
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨_, (hint z).symm⟩
    · rintro ⟨z, rfl⟩
      refine ⟨intCast ((AthanasiadisChapotonPolar.reversal
        (AthanasiadisChapotonPolar.classOf V)).symm z), ⟨_, rfl⟩, ?_⟩
      rw [hint, Equiv.apply_symm_apply]

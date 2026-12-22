import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Conjectures.DensityFolkmanCircuit
import Conjectures.DensityFolkmanColoringGraph
import Conjectures.DensityFolkmanColoringBuild

/-!
# Deletion-Resistance Preliminaries (`coloring.md` §4)

Provides the three combinatorial building blocks used to construct a pin-avoiding
independent set of size `N` in `FGraph S`:
1. `addrVal_inj` and `exists_sorted_outputs`: strictly increasing pairing of
   requests onto available butterfly output addresses.
2. `ColoringSetup.stage_matching_all`: stage-by-stage greedy matching of any
   `≤ H` requests to distinct usable senders using at most one sender per
   `(stage, bucket)`.
3. `ColoringSetup.exists_free_coord`: free-coordinate selection for every
   unrequested object avoiding all active polynomial coincidences and incident
   test indices.
-/

namespace DensityFolkman

open Finset

noncomputable section

/-! ## 1. Strictly increasing pairing onto `Addr t` -/

lemma addrVal_inj {t : ℕ} : Function.Injective (@addrVal t) := by
  intro a b heq
  by_contra hne
  have hex : ∃ i : Fin t, a i ≠ b i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  let S := (Finset.univ : Finset (Fin t)).filter (fun i => a i ≠ b i)
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hex; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let d := S.min' hSne
  have hd_ne : a d ≠ b d := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
  have hpref : ∀ i : Fin t, i < d → a i = b i := by
    intro i hi
    by_contra hne'
    exact not_lt_of_ge (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩)) hi
  cases ha : a d <;> cases hb : b d
  · exact hd_ne (ha.trans hb.symm)
  · have hlt := (addrVal_lt_iff_first_diff a b).mpr ⟨d, hpref, ha, hb⟩; omega
  · have hlt := (addrVal_lt_iff_first_diff b a).mpr ⟨d, fun i hi => (hpref i hi).symm, hb, ha⟩; omega
  · exact hd_ne (ha.trans hb.symm)

/-- Pair any `Req : Finset (Fin N)` strictly monotonically into any
`AllowedOut : Finset (Addr t)` of cardinality `≥ Req.card`. -/
lemma exists_sorted_outputs {N t : ℕ} (Req : Finset (Fin N)) (AllowedOut : Finset (Addr t))
    (hle : Req.card ≤ AllowedOut.card) :
    ∃ outOf : Fin N → Addr t,
      (∀ y ∈ Req, outOf y ∈ AllowedOut) ∧
      Set.InjOn outOf (Req : Set (Fin N)) ∧
      (∀ y₁ ∈ Req, ∀ y₂ ∈ Req, addrVal (outOf y₁) < addrVal (outOf y₂) → y₁.1 < y₂.1) := by
  classical
  suffices ∀ (m : ℕ) (R : Finset (Fin N)) (A : Finset (Addr t)),
      R.card = m → m ≤ A.card →
      ∃ outOf : Fin N → Addr t,
        (∀ y ∈ R, outOf y ∈ A) ∧
        Set.InjOn outOf (R : Set (Fin N)) ∧
        (∀ y₁ ∈ R, ∀ y₂ ∈ R, addrVal (outOf y₁) < addrVal (outOf y₂) → y₁.1 < y₂.1) from
    this Req.card Req AllowedOut rfl hle
  intro m
  induction m with
  | zero =>
    intro R A hR _
    have hRe : R = ∅ := Finset.card_eq_zero.mp hR
    subst hRe
    exact ⟨fun _ _ => false, by simp, by simp, by simp⟩
  | succ m ih =>
    intro R A hR hleA
    have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    let y0 : Fin N := R.min' hRne
    have hy0 : y0 ∈ R := Finset.min'_mem R hRne
    obtain ⟨a0, ha0, ha0_min⟩ := Finset.exists_min_image A addrVal hAne
    let R' := R.erase y0
    let A' := A.erase a0
    have hR' : R'.card = m := by rw [Finset.card_erase_of_mem hy0, hR]; omega
    have hA' : m ≤ A'.card := by rw [Finset.card_erase_of_mem ha0]; omega
    obtain ⟨out', hout'_mem, hout'_inj, hout'_mono⟩ := ih R' A' hR' hA'
    let outOf : Fin N → Addr t := fun y => if y = y0 then a0 else out' y
    refine ⟨outOf, ?_, ?_, ?_⟩
    · intro y hy
      by_cases he : y = y0
      · simp [outOf, he, ha0]
      · simp only [outOf, he, ↓reduceIte]
        exact Finset.erase_subset _ _ (hout'_mem y (Finset.mem_erase.mpr ⟨he, hy⟩))
    · intro y₁ hy₁ y₂ hy₂ heq
      by_cases h1 : y₁ = y0 <;> by_cases h2 : y₂ = y0
      · exact h1.trans h2.symm
      · simp only [outOf, h1, h2, ↓reduceIte] at heq
        have hmem := hout'_mem y₂ (Finset.mem_erase.mpr ⟨h2, hy₂⟩)
        exact absurd heq.symm (Finset.mem_erase.mp hmem).1
      · simp only [outOf, h1, h2, ↓reduceIte] at heq
        have hmem := hout'_mem y₁ (Finset.mem_erase.mpr ⟨h1, hy₁⟩)
        exact absurd heq (Finset.mem_erase.mp hmem).1
      · simp only [outOf, h1, h2, ↓reduceIte] at heq
        exact hout'_inj (Finset.mem_erase.mpr ⟨h1, hy₁⟩) (Finset.mem_erase.mpr ⟨h2, hy₂⟩) heq
    · intro y₁ hy₁ y₂ hy₂ hlt
      by_cases h1 : y₁ = y0 <;> by_cases h2 : y₂ = y0
      · simp [outOf, h1, h2] at hlt
      · have hle_y : y0 ≤ y₂ := Finset.min'_le R y₂ hy₂
        subst h1
        exact lt_of_le_of_ne hle_y (fun h => h2 (Fin.ext h.symm))
      · subst h2
        simp only [outOf, h1, ↓reduceIte] at hlt
        have hmem := Finset.erase_subset _ _ (hout'_mem y₁ (Finset.mem_erase.mpr ⟨h1, hy₁⟩))
        have hge := ha0_min (out' y₁) hmem
        omega
      · simp only [outOf, h1, h2, ↓reduceIte] at hlt
        exact hout'_mono y₁ (Finset.mem_erase.mpr ⟨h1, hy₁⟩) y₂ (Finset.mem_erase.mpr ⟨h2, hy₂⟩) hlt

namespace ColoringSetup

variable (S : ColoringSetup)

/-! ## 2. Stage-by-stage greedy matching across all stages (`coloring.md` §4) -/

/-- Match every request `y ∈ Req` (`Req.card ≤ S.H`) to a distinct usable sender
`sndOf y ∉ BadSnd` (`BadSnd.card ≤ 5 * S.H`), using at most ONE sender per
`(stage, bucket)` pair across all stages (`coloring.md` §4). -/
lemma stage_matching_all (Req : Finset (Fin S.N)) (hReq : Req.card ≤ S.H)
    (BadSnd : Finset S.Snd) (hBad : BadSnd.card ≤ 5 * S.H) :
    ∃ sndOf : Fin S.N → S.Snd,
      (∀ y ∈ Req, sndOf y ∉ BadSnd) ∧
      (∀ y ∈ Req, (S.stages (sndOf y).1).adj
        ⟨y.1 + 1, by have := y.2; have := S.h2N; omega⟩ (sndOf y).2.1) ∧
      Set.InjOn
        (fun y => (⟨(sndOf y).1, (sndOf y).2.1⟩ :
          Σ s : Fin S.numStages, Fin (S.stages s).numBuckets))
        (Req : Set (Fin S.N)) := by
  classical
  have hst0 : 0 < S.numStages := by rw [S.hnumStages]; omega
  let st0 : Fin S.numStages := ⟨0, hst0⟩
  let dummySnd : S.Snd := ⟨st0, ⟨0, (S.stages st0).buckets_pos⟩, ⟨0, S.stageCopies_pos st0⟩⟩
  suffices ∀ m (hm : m ≤ S.numStages),
      ∃ (Rem : Finset (Fin S.N)) (sndOf : Fin S.N → S.Snd),
        Rem ⊆ Req ∧
        Rem.card ≤ S.H / 2 ^ m ∧
        (∀ y ∈ Req \ Rem, (sndOf y).1.1 < m) ∧
        (∀ y ∈ Req \ Rem, sndOf y ∉ BadSnd) ∧
        (∀ y ∈ Req \ Rem, (S.stages (sndOf y).1).adj
          ⟨y.1 + 1, by have := y.2; have := S.h2N; omega⟩ (sndOf y).2.1) ∧
        Set.InjOn
          (fun y => (⟨(sndOf y).1, (sndOf y).2.1⟩ :
            Σ s : Fin S.numStages, Fin (S.stages s).numBuckets))
          ((Req \ Rem : Finset (Fin S.N)) : Set (Fin S.N)) by
    obtain ⟨Rem, sndOf, _, hRem_le, _, hgood, hadj, hinj⟩ := this S.numStages le_rfl
    have hpow_gt : S.H < 2 ^ S.numStages := by
      rw [S.hnumStages]; exact Nat.lt_pow_succ_log_self (by norm_num) S.H
    have hRem0 : Rem.card = 0 := by rw [Nat.div_eq_of_lt hpow_gt] at hRem_le; omega
    have hRem_empty : Rem = ∅ := Finset.card_eq_zero.mp hRem0
    subst hRem_empty
    simp only [Finset.sdiff_empty] at hgood hadj hinj
    exact ⟨sndOf, hgood, hadj, hinj⟩
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨Req, fun _ => dummySnd, Finset.Subset.refl _, by simpa using hReq,
      by simp, by simp, by simp, by simp⟩
  | succ m ih =>
    intro hm
    have hm_lt : m < S.numStages := by omega
    obtain ⟨Rem, sndPrev, hRem_sub, hRem_card, hlt_m, hgood_p, hadj_p, hinj_p⟩ := ih (by omega)
    let st : Fin S.numStages := ⟨m, hm_lt⟩
    let Gst := S.stages st
    let K := S.stageK st
    let BK := S.stageCopies st
    have hK_eq : K = S.H / 2 ^ m := rfl
    have hK_pos : 1 ≤ K := S.stageK_pos st
    have : Nonempty (Fin Gst.numBuckets) := ⟨⟨0, Gst.buckets_pos⟩⟩
    let Blocked : Finset (Fin Gst.numBuckets) := Finset.univ.filter (fun z =>
      ∀ cp : Fin BK, (⟨st, z, cp⟩ : S.Snd) ∈ BadSnd)
    have hBlocked_le : Blocked.card ≤ K / 20 := by
      have hsub : (Blocked ×ˢ (Finset.univ : Finset (Fin BK))).image
          (fun p => (⟨st, p.1, p.2⟩ : S.Snd)) ⊆ BadSnd := by
        intro s hs
        rcases Finset.mem_image.mp hs with ⟨⟨z, cp⟩, hp, rfl⟩
        exact (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2 cp
      have hinj_sb : Function.Injective (fun p : Fin Gst.numBuckets × Fin BK =>
          (⟨st, p.1, p.2⟩ : S.Snd)) := by
        rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl
      have hcard_prod : Blocked.card * BK ≤ 5 * S.H := by
        calc Blocked.card * BK
            = (Blocked ×ˢ (Finset.univ : Finset (Fin BK))).card := by simp
          _ = ((Blocked ×ˢ (Finset.univ : Finset (Fin BK))).image
                (fun p => (⟨st, p.1, p.2⟩ : S.Snd))).card :=
              (Finset.card_image_of_injective _ hinj_sb).symm
          _ ≤ BadSnd.card := Finset.card_le_card hsub
          _ ≤ 5 * S.H := hBad
      have h100H : 100 * S.H ≤ BK * K := by
        have h1 := Nat.div_add_mod (100 * S.H + K - 1) K
        have h2 := Nat.mod_lt (100 * S.H + K - 1) (by omega : 0 < K)
        have hBK_def : BK = (100 * S.H + K - 1) / K := rfl
        rw [Nat.mul_comm K] at h1
        rw [hBK_def]; omega
      have hmul : Blocked.card * (100 * S.H) ≤ (5 * S.H) * K := by
        calc Blocked.card * (100 * S.H) ≤ Blocked.card * (BK * K) := Nat.mul_le_mul_left _ h100H
          _ = (Blocked.card * BK) * K := by ring
          _ ≤ (5 * S.H) * K := Nat.mul_le_mul_right K hcard_prod
      have h20 : Blocked.card * 20 ≤ K := by
        have hHpos : 0 < 5 * S.H := by have := S.hH; omega
        have : (Blocked.card * 20) * (5 * S.H) ≤ K * (5 * S.H) := by linarith
        exact Nat.le_of_mul_le_mul_right this hHpos
      exact (Nat.le_div_iff_mul_le (by norm_num)).mpr h20
    let emb : Fin S.N → Fin (2 ^ S.L) := fun y => ⟨y.1 + 1, by have := y.2; have := S.h2N; omega⟩
    have hemb_inj : Function.Injective emb := fun a b h => Fin.ext (by
      have := congrArg Fin.val h; dsimp only [emb] at this; omega)
    let RemImg : Finset (Fin (2 ^ S.L)) := Rem.image emb
    have hRemImg_card : RemImg.card ≤ K := by
      rw [Finset.card_image_of_injective _ hemb_inj]; exact hRem_card
    have hcard_dec : ∀ (p : Fin Gst.numBuckets → Prop) (d₁ d₂ : DecidablePred p),
        (@Finset.filter _ p d₁ Finset.univ).card = (@Finset.filter _ p d₂ Finset.univ).card := by
      intro p d₁ d₂; cases Subsingleton.elim d₁ d₂; rfl
    obtain ⟨MatchedImg, assignB, _, hUnmat_le, hassign_inj, hassign_ok⟩ :=
      greedy_matching_stage K Gst.adj
        (fun T hT => le_trans (Gst.expand T hT) (le_of_eq (hcard_dec _ _ _)))
        RemImg hRemImg_card Blocked hBlocked_le
    let Matched : Finset (Fin S.N) := Rem.filter (fun y => emb y ∈ MatchedImg)
    let Rem' := Rem \ Matched
    have hRem'_card : Rem'.card ≤ S.H / 2 ^ (m + 1) := by
      have hbij : Rem'.card = (RemImg \ MatchedImg).card := by
        rw [← Finset.card_image_of_injective Rem' hemb_inj]
        congr 1; ext z
        simp only [Finset.mem_image, Rem', Matched, Finset.mem_sdiff, Finset.mem_filter, RemImg]
        constructor
        · rintro ⟨y, ⟨hyR, hnot⟩, rfl⟩
          exact ⟨⟨y, hyR, rfl⟩, fun h => hnot ⟨hyR, h⟩⟩
        · rintro ⟨⟨y, hyR, rfl⟩, hnot⟩
          exact ⟨y, ⟨hyR, fun h => hnot h.2⟩, rfl⟩
      rw [hbij]
      have hdiv2 : K / 2 = S.H / 2 ^ (m + 1) := by
        rw [hK_eq, Nat.div_div_eq_div_mul, pow_succ]
      exact hdiv2 ▸ hUnmat_le
    have hpick_cp : ∀ y ∈ Matched, ∃ cp : Fin BK, (⟨st, assignB (emb y), cp⟩ : S.Snd) ∉ BadSnd := by
      intro y hy
      have hyM : emb y ∈ MatchedImg := (Finset.mem_filter.mp hy).2
      have hnotB := (hassign_ok (emb y) hyM).1
      simp only [Blocked, Finset.mem_filter, Finset.mem_univ, true_and] at hnotB
      push Not at hnotB
      exact hnotB
    let sndNew : Fin S.N → S.Snd := fun y =>
      if h : y ∈ Matched then ⟨st, assignB (emb y), (hpick_cp y h).choose⟩ else sndPrev y
    have hsnd_prev : ∀ y, y ∉ Matched → sndNew y = sndPrev y := fun y h => by simp [sndNew, h]
    have hsnd_mat : ∀ y (h : y ∈ Matched),
        sndNew y = ⟨st, assignB (emb y), (hpick_cp y h).choose⟩ := fun y h => by simp [sndNew, h]
    have hRem'_sub : Rem' ⊆ Req := Finset.sdiff_subset.trans hRem_sub
    have hdiff_split : ∀ y, y ∈ Req \ Rem' ↔ (y ∈ Req \ Rem) ∨ (y ∈ Matched) := by
      intro y
      simp only [Rem', Matched, Finset.mem_sdiff, Finset.mem_filter]
      constructor
      · rintro ⟨hyR, hnot⟩
        by_cases hyRem : y ∈ Rem
        · by_cases hyM : emb y ∈ MatchedImg
          · exact Or.inr ⟨hyRem, hyM⟩
          · exact absurd ⟨hyRem, fun h => hyM h.2⟩ hnot
        · exact Or.inl ⟨hyR, hyRem⟩
      · rintro (⟨hyR, hnotRem⟩ | ⟨hyRem, hyM⟩)
        · exact ⟨hyR, fun h => hnotRem h.1⟩
        · exact ⟨hRem_sub hyRem, fun h => h.2 ⟨hyRem, hyM⟩⟩
    refine ⟨Rem', sndNew, hRem'_sub, hRem'_card, ?_, ?_, ?_, ?_⟩
    · intro y hy
      rcases (hdiff_split y).mp hy with hprev | hmat
      · have hnot : y ∉ Matched := fun h => (Finset.mem_sdiff.mp hprev).2 (Finset.mem_filter.mp h).1
        rw [hsnd_prev y hnot]
        have := hlt_m y hprev; omega
      · rw [hsnd_mat y hmat]; dsimp only [st]; omega
    · intro y hy
      rcases (hdiff_split y).mp hy with hprev | hmat
      · have hnot : y ∉ Matched := fun h => (Finset.mem_sdiff.mp hprev).2 (Finset.mem_filter.mp h).1
        rw [hsnd_prev y hnot]; exact hgood_p y hprev
      · rw [hsnd_mat y hmat]; exact (hpick_cp y hmat).choose_spec
    · intro y hy
      rcases (hdiff_split y).mp hy with hprev | hmat
      · have hnot : y ∉ Matched := fun h => (Finset.mem_sdiff.mp hprev).2 (Finset.mem_filter.mp h).1
        rw [hsnd_prev y hnot]; exact hadj_p y hprev
      · rw [hsnd_mat y hmat]
        exact (hassign_ok (emb y) (Finset.mem_filter.mp hmat).2).2
    · intro y₁ hy₁ y₂ hy₂ heq
      dsimp only at heq
      rcases (hdiff_split y₁).mp hy₁ with h1 | h1 <;> rcases (hdiff_split y₂).mp hy₂ with h2 | h2
      · have hn1 : y₁ ∉ Matched := fun h => (Finset.mem_sdiff.mp h1).2 (Finset.mem_filter.mp h).1
        have hn2 : y₂ ∉ Matched := fun h => (Finset.mem_sdiff.mp h2).2 (Finset.mem_filter.mp h).1
        rw [hsnd_prev y₁ hn1, hsnd_prev y₂ hn2] at heq
        exact hinj_p h1 h2 heq
      · exfalso
        have hn1 : y₁ ∉ Matched := fun h => (Finset.mem_sdiff.mp h1).2 (Finset.mem_filter.mp h).1
        rw [hsnd_prev y₁ hn1, hsnd_mat y₂ h2] at heq
        have hst_eq := congrArg
          (fun p : (Σ s : Fin S.numStages, Fin (S.stages s).numBuckets) => p.1.1) heq
        have hlt1 := hlt_m y₁ h1
        dsimp only [st] at hst_eq; omega
      · exfalso
        have hn2 : y₂ ∉ Matched := fun h => (Finset.mem_sdiff.mp h2).2 (Finset.mem_filter.mp h).1
        rw [hsnd_mat y₁ h1, hsnd_prev y₂ hn2] at heq
        have hst_eq := congrArg
          (fun p : (Σ s : Fin S.numStages, Fin (S.stages s).numBuckets) => p.1.1) heq
        have hlt2 := hlt_m y₂ h2
        dsimp only [st] at hst_eq; omega
      · rw [hsnd_mat y₁ h1, hsnd_mat y₂ h2] at heq
        simp only [Sigma.mk.injEq] at heq
        have hb_eq : assignB (emb y₁) = assignB (emb y₂) := eq_of_heq heq.2
        exact hemb_inj (hassign_inj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2 hb_eq)

/-! ## 3. Free-coordinate selection avoiding polynomial marks (`coloring.md` §4) -/

/-- For every unrequested object `y ∉ Req`, there exists a coordinate `c : Fin S.b`
that avoids ALL polynomial coincidences with active senders `sndOf x` (`x ∈ Req`)
AND avoids any test index `j` incident to `y` (`coloring.md` §4). -/
lemma exists_free_coord (Req : Finset (Fin S.N)) (sndOf : Fin S.N → S.Snd)
    (hsnd_inj : Set.InjOn
      (fun x => (⟨(sndOf x).1, (sndOf x).2.1⟩ :
        Σ s : Fin S.numStages, Fin (S.stages s).numBuckets))
      (Req : Set (Fin S.N)))
    (y : Fin S.N) (hy : y ∉ Req) :
    ∃ c : Fin S.b,
      (∀ x ∈ Req,
        (S.stages (sndOf x).1).adj ⟨y.1 + 1, by have := y.2; have := S.h2N; omega⟩ (sndOf x).2.1 →
        (binPoly S.p S.L (x.1 + 1)).eval ((c.1 + 1 : ℕ) : ZMod S.p) ≠
          (binPoly S.p S.L (y.1 + 1)).eval ((c.1 + 1 : ℕ) : ZMod S.p)) ∧
      (∀ (snd : S.Snd) (j : Fin S.b) (u : Fin (S.bS - 1)),
        y = S.sndUnitObj snd u →
        (SndSlot.polySum (L := S.L) (D := S.D) j (Fin.last S.L)).idx.1 = u.1 ∨
        (SndSlot.polySum (L := S.L) (D := S.D) j (Fin.last S.L)).idx.1 = u.1 + 1 →
        c ≠ j) := by
  classical
  let Marked : Finset (Fin S.b) :=
    (Finset.univ : Finset (Fin S.numStages)).biUnion fun st =>
      let ReqSt := Req.filter (fun x =>
        ∃ hst : (sndOf x).1 = st,
          (S.stages st).adj ⟨y.1 + 1, by have := y.2; have := S.h2N; omega⟩ (hst ▸ (sndOf x).2.1))
      ReqSt.biUnion fun x =>
        Finset.univ.filter (fun j : Fin S.b =>
          (binPoly S.p S.L (x.1 + 1)).eval ((j.1 + 1 : ℕ) : ZMod S.p) =
            (binPoly S.p S.L (y.1 + 1)).eval ((j.1 + 1 : ℕ) : ZMod S.p))
  have hMarked_le : Marked.card ≤ S.L * S.D * (S.L - 1) := by
    calc Marked.card
        ≤ ∑ st : Fin S.numStages,
            ((Req.filter (fun x =>
              ∃ hst : (sndOf x).1 = st,
                (S.stages st).adj ⟨y.1 + 1, by have := y.2; have := S.h2N; omega⟩
                  (hst ▸ (sndOf x).2.1))).biUnion fun x =>
              Finset.univ.filter (fun j : Fin S.b =>
                (binPoly S.p S.L (x.1 + 1)).eval ((j.1 + 1 : ℕ) : ZMod S.p) =
                  (binPoly S.p S.L (y.1 + 1)).eval ((j.1 + 1 : ℕ) : ZMod S.p))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ st : Fin S.numStages, S.D * (S.L - 1) := by
          refine Finset.sum_le_sum fun st _ => ?_
          let ReqSt := Req.filter (fun x =>
            ∃ hst : (sndOf x).1 = st,
              (S.stages st).adj ⟨y.1 + 1, by have := y.2; have := S.h2N; omega⟩
                (hst ▸ (sndOf x).2.1))
          have hReqSt_le : ReqSt.card ≤ S.D := by
            let yEmb : Fin (2 ^ S.L) := ⟨y.1 + 1, by have := y.2; have := S.h2N; omega⟩
            let f : Fin S.N → Fin (S.stages st).numBuckets := fun x =>
              if h : (sndOf x).1 = st then h ▸ (sndOf x).2.1 else ⟨0, (S.stages st).buckets_pos⟩
            have hle_nbrs : ReqSt.card ≤
                (Finset.univ.filter (fun z : Fin (S.stages st).numBuckets =>
                  (S.stages st).adj yEmb z)).card := by
              refine Finset.card_le_card_of_injOn f (fun x hx => ?_) (fun x₁ hx₁ x₂ hx₂ heq => ?_)
              · rcases (Finset.mem_filter.mp hx).2 with ⟨hst, hadj⟩
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                simpa [f, hst] using hadj
              · rcases (Finset.mem_filter.mp hx₁).2 with ⟨hst₁, _⟩
                rcases (Finset.mem_filter.mp hx₂).2 with ⟨hst₂, _⟩
                simp only [f, hst₁, hst₂, ↓reduceDIte] at heq
                apply hsnd_inj (Finset.mem_filter.mp hx₁).1 (Finset.mem_filter.mp hx₂).1
                dsimp only
                have h1 : (sndOf x₁).1 = (sndOf x₂).1 := hst₁.trans hst₂.symm
                have heq_cast : ∀ {a b : Fin S.numStages} (h : a = b)
                    (v : Fin (S.stages a).numBuckets), v ≍ (h ▸ v) := by
                  rintro a _ rfl v; rfl
                exact Sigma.ext h1
                  ((heq_cast hst₁ (sndOf x₁).2.1).trans
                    ((heq_of_eq heq).trans (heq_cast hst₂ (sndOf x₂).2.1).symm))
            exact le_trans hle_nbrs ((S.stages st).left_deg_le yEmb)
          calc (ReqSt.biUnion fun x => Finset.univ.filter (fun j : Fin S.b =>
                (binPoly S.p S.L (x.1 + 1)).eval ((j.1 + 1 : ℕ) : ZMod S.p) =
                  (binPoly S.p S.L (y.1 + 1)).eval ((j.1 + 1 : ℕ) : ZMod S.p))).card
              ≤ ∑ x ∈ ReqSt, (Finset.univ.filter (fun j : Fin S.b =>
                  (binPoly S.p S.L (x.1 + 1)).eval ((j.1 + 1 : ℕ) : ZMod S.p) =
                    (binPoly S.p S.L (y.1 + 1)).eval ((j.1 + 1 : ℕ) : ZMod S.p))).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _x ∈ ReqSt, (S.L - 1) := by
                refine Finset.sum_le_sum fun x hx => ?_
                have hxR : x ∈ Req := (Finset.mem_filter.mp hx).1
                have hne : x.1 + 1 ≠ y.1 + 1 := fun h =>
                  hy (by have hxy : x = y := Fin.ext (by omega); exact hxy ▸ hxR)
                exact card_binPoly_coincidences_le (by have := S.hL; omega) S.hp_gt
                  (by have := x.2; have := S.h2N; omega)
                  (by have := y.2; have := S.h2N; omega) hne
            _ = ReqSt.card * (S.L - 1) := by simp
            _ ≤ S.D * (S.L - 1) := Nat.mul_le_mul_right _ hReqSt_le
      _ = S.numStages * (S.D * (S.L - 1)) := by simp
      _ ≤ S.L * (S.D * (S.L - 1)) := Nat.mul_le_mul_right _ S.hnumStages_le
      _ = S.L * S.D * (S.L - 1) := by ring
  let IncTest : Finset (Fin S.b) := Finset.univ.filter (fun j : Fin S.b =>
    ∃ (snd : S.Snd) (u : Fin (S.bS - 1)),
      y = S.sndUnitObj snd u ∧
      ((SndSlot.polySum (L := S.L) (D := S.D) j (Fin.last S.L)).idx.1 = u.1 ∨
       (SndSlot.polySum (L := S.L) (D := S.D) j (Fin.last S.L)).idx.1 = u.1 + 1))
  have hIncTest_le : IncTest.card ≤ 2 := by
    by_cases hunit : ∃ (snd : S.Snd) (u : Fin (S.bS - 1)), y = S.sndUnitObj snd u
    · obtain ⟨snd₀, u₀, hy₀⟩ := hunit
      have hsub : IncTest.image (fun j =>
          (SndSlot.polySum (L := S.L) (D := S.D) j (Fin.last S.L)).idx.1) ⊆
          ({u₀.1, u₀.1 + 1} : Finset ℕ) := by
        intro n hn
        rcases Finset.mem_image.mp hn with ⟨j, hj, rfl⟩
        rcases (Finset.mem_filter.mp hj).2 with ⟨snd, u, hy_eq, hor⟩
        have hu_eq : u.1 = u₀.1 := by
          have hv : (S.sndUnitObj snd u).1 = (S.sndUnitObj snd₀ u₀).1 := by rw [← hy_eq, hy₀]
          simp only [sndUnitObj] at hv
          have hmod1 : ((S.sndNum snd).1 * (S.bS - 1) + u.1) % (S.bS - 1) = u.1 := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt u.2]
          have hmod2 : ((S.sndNum snd₀).1 * (S.bS - 1) + u₀.1) % (S.bS - 1) = u₀.1 := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt u₀.2]
          have heq' : (S.sndNum snd).1 * (S.bS - 1) + u.1 = (S.sndNum snd₀).1 * (S.bS - 1) + u₀.1 := by
            omega
          rw [← hmod1, ← hmod2, heq']
        rw [hu_eq] at hor
        rcases hor with h1 | h2
        · rw [h1]; exact Finset.mem_insert_self _ _
        · rw [h2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hinj_j : Function.Injective (fun j : Fin S.b =>
          (SndSlot.polySum (L := S.L) (D := S.D) j (Fin.last S.L)).idx.1) := by
        intro j₁ j₂ h
        have h1 := SndSlot.idx_injective (Fin.ext h)
        cases h1; rfl
      calc IncTest.card
          = (IncTest.image (fun j =>
              (SndSlot.polySum (L := S.L) (D := S.D) j (Fin.last S.L)).idx.1)).card :=
            (Finset.card_image_of_injective _ hinj_j).symm
        _ ≤ ({u₀.1, u₀.1 + 1} : Finset ℕ).card := Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
    · have hemp : IncTest = ∅ := by
        ext j; simp only [IncTest, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        rintro ⟨snd, u, hy_eq, _⟩; exact hunit ⟨snd, u, hy_eq⟩
      simp [hemp]
  have hlt_b : (Marked ∪ IncTest).card < S.b := by
    have hu := Finset.card_union_le Marked IncTest
    have hb := S.hb_eq
    have h1 : S.L * S.D * (S.L - 1) ≤ S.D * S.L ^ 2 := by
      calc S.L * S.D * (S.L - 1) = S.D * (S.L * (S.L - 1)) := by ring
        _ ≤ S.D * (S.L * S.L) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
        _ = S.D * S.L ^ 2 := by ring
    have h2 : 2 * S.D * S.L ^ 2 = 2 * (S.D * S.L ^ 2) := by ring
    omega
  have hne : ((Finset.univ : Finset (Fin S.b)) \ (Marked ∪ IncTest)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    rw [Finset.card_univ, Fintype.card_fin] at hle; omega
  obtain ⟨c, hc⟩ := hne
  have hnot := (Finset.mem_sdiff.mp hc).2
  rw [Finset.mem_union, not_or] at hnot
  refine ⟨c, ?_, ?_⟩
  · intro x hx hadj heq
    apply hnot.1
    refine Finset.mem_biUnion.mpr ⟨(sndOf x).1, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl, hadj⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩⟩
  · intro snd j u hy_eq hor hcj
    subst hcj
    exact hnot.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, snd, u, hy_eq, hor⟩)

end ColoringSetup

end

end DensityFolkman

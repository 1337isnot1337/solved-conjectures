import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Conjectures.DensityFolkmanDefs
import Conjectures.DensityFolkmanCircuit
import Conjectures.DensityFolkmanExpander
import Conjectures.DensityFolkmanLinesMain
import Conjectures.DensityFolkmanColoringGraph
import Conjectures.DensityFolkmanColoringBuild
import Conjectures.DensityFolkmanColoringSize
import Conjectures.DensityFolkmanColoringAlpha
import Conjectures.DensityFolkmanColoringHit

/-!
# Proof of the Coloring Lemma (`coloring.md` §§1–4)

Instantiates `ColoringSetup` for all sufficiently large `N` and combines
`hasIndepNum_FGraph`, `hasHittingAtLeast_FGraph`, `fColor_proper`,
`card_FColorIdx_le`, and `card_FVertex_le` to prove:
- `coloringLemma_of_sparseAssignment`: general reduction from any polynomial-size
  `SparseAssignmentGraph` family to `ColoringLemmaStatement`.
- `coloringLemma_of_tuz`: faithful Ta-Shma–Umans–Zuckerman (2007) reduction.
- `coloringLemma_unconditional`: completely unconditional proof discharging §1
  via `sparseAssignment_unconditional`.
-/

namespace DensityFolkman

open Finset SimpleGraph

noncomputable section

private lemma sq_le_two_pow (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h2k : 2 * k + 1 ≤ k ^ 2 := by nlinarith
    calc (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
      _ ≤ k ^ 2 + k ^ 2 := Nat.add_le_add_left h2k _
      _ = 2 * k ^ 2 := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := (pow_succ' 2 k).symm

private lemma four_mul_pow_le_two_pow (u L : ℕ) (hL : 4 * (u + 2) ^ 2 ≤ L) :
    4 * L ^ u ≤ 2 ^ L := by
  let q := L / (u + 2)
  have hq : 4 * (u + 2) ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  have hq4 : 4 ≤ q := by omega
  have hL_lt : L < (q + 1) * (u + 2) := by
    have h1 := Nat.div_add_mod L (u + 2)
    have h2 := Nat.mod_lt L (by omega : 0 < u + 2)
    dsimp only [q] at h1 ⊢; nlinarith
  have hL_le_q2 : L ≤ q ^ 2 := by
    have hmul : 4 * ((q + 1) * (u + 2)) ≤ (q + 1) * q := by
      calc 4 * ((q + 1) * (u + 2)) = (q + 1) * (4 * (u + 2)) := by ring
        _ ≤ (q + 1) * q := Nat.mul_le_mul_left _ hq
    have h4 : 4 * L < 4 * q ^ 2 := by nlinarith
    omega
  have hL_le_2q : L ≤ 2 ^ q := le_trans hL_le_q2 (sq_le_two_pow q hq4)
  have hLu : L ^ u ≤ 2 ^ (q * u) :=
    calc L ^ u ≤ (2 ^ q) ^ u := Nat.pow_le_pow_left hL_le_2q u
      _ = 2 ^ (q * u) := (pow_mul 2 q u).symm
  have h4_le : 4 ≤ 2 ^ q :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hqu1 : q * (u + 1) ≤ L :=
    calc q * (u + 1) ≤ q * (u + 2) := Nat.mul_le_mul_left q (by omega)
      _ = (u + 2) * q := Nat.mul_comm _ _
      _ ≤ L := Nat.mul_div_le L (u + 2)
  calc 4 * L ^ u ≤ 2 ^ q * 2 ^ (q * u) := Nat.mul_le_mul h4_le hLu
    _ = 2 ^ (q + q * u) := (pow_add 2 q (q * u)).symm
    _ = 2 ^ (q * (u + 1)) := by congr 1; ring
    _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hqu1

private lemma coeff_mul_pow_le (L k e : ℕ) (hk : k ≤ L) : k * L ^ e ≤ L ^ (e + 1) := by
  rw [pow_succ']
  exact Nat.mul_le_mul_right _ hk

/-- Polynomial vertex-count and palette-count bounds for an abstract `ColoringSetup`. -/
private lemma coloring_card_bounds (S : ColoringSetup) (d_D a : ℕ)
    (ha : 5 * d_D + 26 ≤ a)
    (hb_le : S.b ≤ S.L ^ (d_D + 4))
    (hp_le_pow : S.p ≤ S.L ^ (d_D + 5))
    (hbS_le : S.bS ≤ S.L ^ (d_D + 6))
    (hbRin_le : S.bRin ≤ S.L ^ 2)
    (hmaxR_le : max S.bRin S.bRout ≤ S.L ^ 3)
    (hSnd_le_N : Fintype.card S.Snd ≤ S.N)
    (hRly_le_N : Fintype.card S.Rly ≤ S.N) :
    Fintype.card S.FColorIdx ≤ S.L ^ a ∧ Fintype.card S.FVertex ≤ S.N * S.L ^ a := by
  have hL10 : 10 ≤ S.L := S.hL
  have hL_pos : 0 < S.L := by omega
  have htL : S.t ≤ S.L := S.htL
  have hL_pow_mono : ∀ {e₁ e₂ : ℕ}, e₁ ≤ e₂ → S.L ^ e₁ ≤ S.L ^ e₂ := fun h =>
    Nat.pow_le_pow_right hL_pos h
  have hb3_le : S.b ^ 3 ≤ S.L ^ (3 * d_D + 12) := by
    calc S.b ^ 3 ≤ (S.L ^ (d_D + 4)) ^ 3 := Nat.pow_le_pow_left hb_le 3
      _ = S.L ^ (3 * d_D + 12) := by rw [← pow_mul]; congr 1; ring
  have h3p_le : 3 * S.p + 4 * S.L + 8 ≤ S.L ^ (d_D + 6) := by
    have hL' : S.L ≤ S.L ^ (d_D + 5) := by simpa using hL_pow_mono (show 1 ≤ d_D + 5 by omega)
    have h8 : 8 ≤ S.L ^ (d_D + 5) := le_trans (by omega) hL'
    have h8L : 8 * S.L ^ (d_D + 5) ≤ S.L ^ (d_D + 6) := coeff_mul_pow_le S.L 8 (d_D + 5) (by omega)
    omega
  have h6R_le : 6 * S.R_net + S.L + 7 ≤ S.L ^ 3 := by dsimp only [ColoringParams.R_net]; nlinarith
  have hterm_snd : S.bS * (3 * S.p + 4 * S.L + 8) * S.b ^ 3 ≤ S.L ^ (5 * d_D + 24) := by
    calc S.bS * (3 * S.p + 4 * S.L + 8) * S.b ^ 3
        ≤ S.L ^ (d_D + 6) * S.L ^ (d_D + 6) * S.L ^ (3 * d_D + 12) :=
          Nat.mul_le_mul (Nat.mul_le_mul hbS_le h3p_le) hb3_le
      _ = S.L ^ (5 * d_D + 24) := by rw [← pow_add, ← pow_add]; congr 1; omega
  have hterm_rly : (2 * S.R_net + S.bRin + S.bRout) * (6 * S.R_net + S.L + 7) * S.b ^ 3 ≤
      S.L ^ (3 * d_D + 19) := by
    have hsumR : 2 * S.R_net + S.bRin + S.bRout ≤ S.L ^ 4 := by
      have hR2 : S.R_net ≤ S.L ^ 3 := by dsimp only [ColoringParams.R_net]; nlinarith
      have h4L : 4 * S.L ^ 3 ≤ S.L ^ 4 := coeff_mul_pow_le S.L 4 3 (by omega)
      have hbRin3 : S.bRin ≤ S.L ^ 3 := le_trans hbRin_le (hL_pow_mono (by omega))
      have hbRout3 : S.bRout ≤ S.L ^ 3 := le_trans (le_max_right _ _) hmaxR_le
      omega
    calc (2 * S.R_net + S.bRin + S.bRout) * (6 * S.R_net + S.L + 7) * S.b ^ 3
        ≤ S.L ^ 4 * S.L ^ 3 * S.L ^ (3 * d_D + 12) :=
          Nat.mul_le_mul (Nat.mul_le_mul hsumR h6R_le) hb3_le
      _ = S.L ^ (3 * d_D + 19) := by rw [← pow_add, ← pow_add]; congr 1; omega
  have hbSb : S.bS * S.b ≤ S.L ^ (5 * d_D + 24) := by
    calc S.bS * S.b ≤ S.L ^ (d_D + 6) * S.L ^ (d_D + 4) := Nat.mul_le_mul hbS_le hb_le
      _ = S.L ^ (2 * d_D + 10) := by rw [← pow_add]; congr 1; omega
      _ ≤ S.L ^ (5 * d_D + 24) := hL_pow_mono (by omega)
  have hmaxRb : max S.bRin S.bRout * S.b ≤ S.L ^ (3 * d_D + 19) := by
    calc max S.bRin S.bRout * S.b ≤ S.L ^ 3 * S.L ^ (d_D + 4) := Nat.mul_le_mul hmaxR_le hb_le
      _ = S.L ^ (d_D + 7) := by rw [← pow_add]; congr 1; omega
      _ ≤ S.L ^ (3 * d_D + 19) := hL_pow_mono (by omega)
  constructor
  · have h0 := S.card_FColorIdx_le
    have h1 : S.b ≤ S.L ^ (5 * d_D + 24) := le_trans hb_le (hL_pow_mono (by omega))
    have h3 : S.p * S.b ^ 3 ≤ S.L ^ (5 * d_D + 24) := by
      calc S.p * S.b ^ 3 ≤ S.L ^ (d_D + 5) * S.L ^ (3 * d_D + 12) := Nat.mul_le_mul hp_le_pow hb3_le
        _ = S.L ^ (4 * d_D + 17) := by rw [← pow_add]; congr 1; omega
        _ ≤ S.L ^ (5 * d_D + 24) := hL_pow_mono (by omega)
    have h5 : (2 * S.t + 1) * (max S.bRin S.bRout * S.b +
        (2 * S.R_net + S.bRin + S.bRout) * (6 * S.R_net + S.L + 7) * S.b ^ 3 +
        2 * S.t * S.L * S.b ^ 3) ≤ S.L ^ (5 * d_D + 24) := by
      have h2t1 : 2 * S.t + 1 ≤ S.L ^ 2 := by nlinarith
      have ha3 : 2 * S.t * S.L * S.b ^ 3 ≤ S.L ^ (3 * d_D + 19) := by
        have h2tL : 2 * S.t * S.L ≤ S.L ^ 3 := by nlinarith
        calc 2 * S.t * S.L * S.b ^ 3 ≤ S.L ^ 3 * S.L ^ (3 * d_D + 12) := Nat.mul_le_mul h2tL hb3_le
          _ = S.L ^ (3 * d_D + 15) := by rw [← pow_add]; congr 1; omega
          _ ≤ S.L ^ (3 * d_D + 19) := hL_pow_mono (by omega)
      have hsum3 : max S.bRin S.bRout * S.b +
          (2 * S.R_net + S.bRin + S.bRout) * (6 * S.R_net + S.L + 7) * S.b ^ 3 +
          2 * S.t * S.L * S.b ^ 3 ≤ S.L ^ (3 * d_D + 20) := by
        have h3L : 3 * S.L ^ (3 * d_D + 19) ≤ S.L ^ (3 * d_D + 20) :=
          coeff_mul_pow_le S.L 3 (3 * d_D + 19) (by omega)
        omega
      calc (2 * S.t + 1) * (max S.bRin S.bRout * S.b +
            (2 * S.R_net + S.bRin + S.bRout) * (6 * S.R_net + S.L + 7) * S.b ^ 3 +
            2 * S.t * S.L * S.b ^ 3)
          ≤ S.L ^ 2 * S.L ^ (3 * d_D + 20) := Nat.mul_le_mul h2t1 hsum3
        _ = S.L ^ (3 * d_D + 22) := by rw [← pow_add]; congr 1; omega
        _ ≤ S.L ^ (5 * d_D + 24) := hL_pow_mono (by omega)
    have h5L : 5 * S.L ^ (5 * d_D + 24) ≤ S.L ^ a :=
      le_trans (coeff_mul_pow_le S.L 5 (5 * d_D + 24) (by omega)) (hL_pow_mono (by omega))
    omega
  · have h0 := S.card_FVertex_le
    have hbasic_le : S.numBasic * S.b ≤ S.N * S.L ^ (5 * d_D + 25) :=
      Nat.mul_le_mul (Nat.sub_le _ _) (le_trans hb_le (hL_pow_mono (by omega)))
    have hsnd_f : S.bS * S.b + S.bS * (3 * S.p + 4 * S.L + 8) * S.b ^ 3 ≤ S.L ^ (5 * d_D + 25) := by
      have h2L : 2 * S.L ^ (5 * d_D + 24) ≤ S.L ^ (5 * d_D + 25) :=
        coeff_mul_pow_le S.L 2 (5 * d_D + 24) (by omega)
      omega
    have hrly_f : max S.bRin S.bRout * S.b + (S.bRin + S.bRout) * (6 * S.R_net + S.L + 7) * S.b ^ 3 ≤
        S.L ^ (5 * d_D + 25) := by
      have h2 : (S.bRin + S.bRout) * (6 * S.R_net + S.L + 7) * S.b ^ 3 ≤ S.L ^ (3 * d_D + 19) :=
        le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))) hterm_rly
      have h2L : 2 * S.L ^ (3 * d_D + 19) ≤ S.L ^ (5 * d_D + 25) :=
        le_trans (coeff_mul_pow_le S.L 2 (3 * d_D + 19) (by omega)) (hL_pow_mono (by omega))
      omega
    have h3L : 3 * S.L ^ (5 * d_D + 25) ≤ S.L ^ a :=
      le_trans (coeff_mul_pow_le S.L 3 (5 * d_D + 25) (by omega)) (hL_pow_mono (by omega))
    have h1 := Nat.mul_le_mul hSnd_le_N hsnd_f
    have h2 := Nat.mul_le_mul hRly_le_N hrly_f
    calc Fintype.card S.FVertex
        ≤ S.N * S.L ^ (5 * d_D + 25) + S.N * S.L ^ (5 * d_D + 25) + S.N * S.L ^ (5 * d_D + 25) := by
          omega
      _ = S.N * (3 * S.L ^ (5 * d_D + 25)) := by ring
      _ ≤ S.N * S.L ^ a := Nat.mul_le_mul_left S.N h3L

/-- Transfer `S.FGraph` and `S.fColor` onto `Fin V` and `Fin (S.L ^ a)`. -/
private lemma coloring_transfer_of_setup (S : ColoringSetup) (a : ℕ)
    (hcol_le : Fintype.card S.FColorIdx ≤ S.L ^ a)
    (hV_le : Fintype.card S.FVertex ≤ S.N * S.L ^ a)
    (hN_le_hit : S.N ≤ S.L ^ a * (S.H + 1)) :
    ∃ (V : ℕ) (F : SimpleGraph (Fin V)) (h : ℕ) (col : Fin V → Fin (S.L ^ a)),
      S.N ≤ V ∧ V ≤ S.N * S.L ^ a ∧
      HasIndepNum F S.N ∧
      S.N ≤ S.L ^ a * h ∧
      HasHittingAtLeast F S.N h ∧
      ∀ u v : Fin V, F.Adj u v → col u ≠ col v := by
  classical
  let V : ℕ := Fintype.card S.FVertex
  let eV : Fin V ≃ S.FVertex := (Fintype.equivFin S.FVertex).symm
  let eC : S.FColorIdx ≃ Fin (Fintype.card S.FColorIdx) := Fintype.equivFin S.FColorIdx
  let F : SimpleGraph (Fin V) := {
    Adj := fun u v => S.FGraph.Adj (eV u) (eV v)
    symm := ⟨fun _ _ h => (S.FGraph.adj_comm _ _).mp h⟩
    loopless := ⟨fun _ h => S.FGraph.ne_of_adj h rfl⟩
  }
  let col : Fin V → Fin (S.L ^ a) := fun u => Fin.castLE hcol_le (eC (S.fColor (eV u)))
  have himg_ind : ∀ I : Finset (Fin V),
      F.IsIndepSet (I : Set (Fin V)) ↔
        S.FGraph.IsIndepSet ((I.image eV : Finset S.FVertex) : Set S.FVertex) := by
    intro I; constructor
    · intro hI x hx y hy hxy hadj
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
      exact hI hu hv (fun h => hxy (congrArg eV h)) hadj
    · intro hI u hu v hv huv hadj
      exact hI (Finset.mem_image_of_mem eV hu) (Finset.mem_image_of_mem eV hv)
        (fun h => huv (eV.injective h)) hadj
  have hα_F : HasIndepNum F S.N := by
    obtain ⟨⟨I₀, hI₀, hI₀_card⟩, hmax⟩ := S.hasIndepNum_FGraph
    refine ⟨⟨I₀.image eV.symm, ?_, ?_⟩, ?_⟩
    · rw [himg_ind]
      have heq : (I₀.image eV.symm).image eV = I₀ := by ext v; simp [Finset.mem_image]
      rwa [heq]
    · rw [Finset.card_image_of_injective _ eV.symm.injective]; exact hI₀_card
    · intro I hI
      rw [← Finset.card_image_of_injective I eV.injective]
      exact hmax (I.image eV) ((himg_ind I).mp hI)
  have hhit_F : HasHittingAtLeast F S.N (S.H + 1) := by
    intro Pins hHit
    have hHit' : HittingSet S.FGraph S.N (Pins.image eV) := by
      intro I hI hcard
      have hI' : F.IsIndepSet ((I.image eV.symm : Finset (Fin V)) : Set (Fin V)) := by
        rw [himg_ind]
        have heq : (I.image eV.symm).image eV = I := by ext v; simp [Finset.mem_image]
        rwa [heq]
      have hcard' : (I.image eV.symm).card = S.N := by
        rw [Finset.card_image_of_injective _ eV.symm.injective]; exact hcard
      obtain ⟨u, hu⟩ := hHit (I.image eV.symm) hI' hcard'
      rcases Finset.mem_inter.mp hu with ⟨huI, huP⟩
      rcases Finset.mem_image.mp huI with ⟨v, hvI, rfl⟩
      exact ⟨v, Finset.mem_inter.mpr ⟨hvI, by simpa using Finset.mem_image_of_mem eV huP⟩⟩
    have hcard_le := S.hasHittingAtLeast_FGraph (Pins.image eV) hHit'
    rwa [Finset.card_image_of_injective _ eV.injective] at hcard_le
  have hproper_F : ∀ u v : Fin V, F.Adj u v → col u ≠ col v := by
    intro u v hadj heq
    have h1 : eC (S.fColor (eV u)) = eC (S.fColor (eV v)) := Fin.castLE_injective hcol_le heq
    exact S.fColor_proper hadj (eC.injective h1)
  exact ⟨V, F, S.H + 1, col, S.N_le_card_FVertex, hV_le, hα_F, hN_le_hit, hhit_F, hproper_F⟩

/-- Assemble `ColoringSetup` from an opaque `ColoringParams` and transfer all bounds. -/
private lemma coloring_of_params (P : ColoringParams) (d_D a : ℕ)
    (ha : 5 * d_D + 26 ≤ a)
    (hU_lt : P.totalUnits < P.N)
    (hSnd_le_2t : Fintype.card P.Snd ≤ 2 ^ P.t)
    (h100H_le_2t : 100 * P.H ≤ 2 ^ P.t)
    (hb_le : P.b ≤ P.L ^ (d_D + 4))
    (hp_le_pow : P.p ≤ P.L ^ (d_D + 5))
    (hbS_le : P.bS ≤ P.L ^ (d_D + 6))
    (hbRin_le : P.bRin ≤ P.L ^ 2)
    (hmaxR_le : max P.bRin P.bRout ≤ P.L ^ 3)
    (hSnd_le_N : Fintype.card P.Snd ≤ P.N)
    (hRly_le_N : Fintype.card P.Rly ≤ P.N)
    (hN_le_hit : P.N ≤ P.L ^ a * (P.H + 1)) :
    ∃ (V : ℕ) (F : SimpleGraph (Fin V)) (h : ℕ) (col : Fin V → Fin (P.L ^ a)),
      P.N ≤ V ∧ V ≤ P.N * P.L ^ a ∧
      HasIndepNum F P.N ∧
      P.N ≤ P.L ^ a * h ∧
      HasHittingAtLeast F P.N h ∧
      ∀ u v : Fin V, F.Adj u v → col u ≠ col v := by
  let eAddr : Fin (2 ^ P.t) ≃ Addr P.t := (Fintype.equivFinOfCardEq (card_addr P.t)).symm
  let eSnd : P.Snd ≃ Fin (Fintype.card P.Snd) := Fintype.equivFin P.Snd
  let S : ColoringSetup := {
    toColoringParams := P
    hU_lt := hU_lt
    hSnd_le := hSnd_le_2t
    h100H_le := h100H_le_2t
    privIn := fun s => eAddr (Fin.castLE hSnd_le_2t (eSnd s))
    privIn_inj := eAddr.injective.comp ((Fin.castLE_injective hSnd_le_2t).comp eSnd.injective)
    sndNum := eSnd
    rlyUnitNum := Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  }
  obtain ⟨hcol_le, hV_le⟩ := coloring_card_bounds S d_D a ha
    hb_le hp_le_pow hbS_le hbRin_le hmaxR_le hSnd_le_N hRly_le_N
  exact coloring_transfer_of_setup S a hcol_le hV_le hN_le_hit

/-- General form of `coloring.md`: any polynomial-size sparse assignment graph family
yields `ColoringLemmaStatement` (for all sufficiently large `N`, there is a graph `F`
on `V` vertices with `N ≤ V ≤ N * L^a`, `α(F) = N`, `h(F) ≥ N / L^a`, and
`χ(F) ≤ L^a`, where `L = ⌈log₂(2N + 1)⌉`). -/
theorem coloringLemma_of_sparseAssignment
    (hSA_ex : ∃ (c_D d_D : ℕ), 1 ≤ c_D ∧ 1 ≤ d_D ∧
      ∀ (L K : ℕ), 2 ≤ L → 1 ≤ K → K ≤ 2 ^ L →
        Nonempty (SparseAssignmentGraph L K (c_D * L ^ d_D) (c_D * L ^ d_D))) :
    ColoringLemmaStatement := by
  classical
  obtain ⟨c_D, d_D, hc_D, hd_D, hSA⟩ := hSA_ex
  let u : ℕ := 2 * d_D + 20
  let a : ℕ := 5 * d_D + 50
  let L₀ : ℕ := max (1000 * c_D + 100) (4 * (u + 2) ^ 2 + 20)
  let N₀ : ℕ := 2 ^ (L₀ + 2)
  have hN₀_ge2 : 2 ≤ N₀ := le_trans (by norm_num : 2 ≤ 2 ^ 1)
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  refine ⟨a, N₀, by dsimp only [a]; omega, hN₀_ge2, ?_⟩
  intro N hN
  let L : ℕ := Nat.clog 2 (2 * N + 1)
  have hN2 : 2 ≤ N := le_trans hN₀_ge2 hN
  have h2N : 2 * N < 2 ^ L := by
    have := Nat.le_pow_clog (by norm_num : 1 < 2) (2 * N + 1)
    dsimp only [L]; omega
  have hL_ge_L₀ : L₀ ≤ L := by
    have hpow : 2 ^ L₀ < 2 * N + 1 := by
      have h1 : 2 ^ L₀ ≤ 2 ^ (L₀ + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : N₀ ≤ N := hN
      dsimp only [N₀] at h2; omega
    have hlt : L₀ < L := by
      by_contra hle; push Not at hle
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hle
      omega
    omega
  have hL10 : 10 ≤ L := le_trans (by omega) (le_trans (le_max_left _ _) hL_ge_L₀)
  have hcD_le_L : c_D ≤ L := le_trans (by omega) (le_trans (le_max_left _ _) hL_ge_L₀)
  have hL_u2 : 4 * (u + 2) ^ 2 ≤ L := le_trans (by omega) (le_trans (le_max_right _ _) hL_ge_L₀)
  have hL_pos : 0 < L := by omega
  have h2L_le_4N : 2 ^ L ≤ 4 * N := by
    have hpred : 2 ^ (L - 1) < 2 * N + 1 :=
      Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
    have hsplit : 2 ^ L = 2 * 2 ^ (L - 1) := by
      conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
    omega
  have hLu_le_N : L ^ u ≤ N := by
    have h1 := four_mul_pow_le_two_pow u L hL_u2
    omega
  let D : ℕ := c_D * L ^ d_D
  let H : ℕ := N / L ^ u
  let b : ℕ := 2 * D * L ^ 2 + 10
  have hD_pos : 1 ≤ D := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero (by positivity))
  have hH_pos : 1 ≤ H := Nat.div_pos hLu_le_N (by positivity)
  have hH_le_N : H ≤ N := Nat.div_le_self N (L ^ u)
  obtain ⟨p, hp_prime, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul b (by omega)
  let numStages : ℕ := Nat.log 2 H + 1
  have hnumStages_le : numStages ≤ L := by
    have hH_lt : H < 2 ^ (L - 1) := by
      have hsplit : 2 ^ L = 2 * 2 ^ (L - 1) := by
        conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
      omega
    have hlog_lt : Nat.log 2 H < L - 1 := Nat.log_lt_of_lt_pow (by omega) hH_lt
    dsimp only [numStages]; omega
  have hstage_ex : ∀ s : Fin numStages,
      Nonempty (SparseAssignmentGraph L (H / 2 ^ s.1) D D) := fun s => by
    have hs_le : s.1 ≤ Nat.log 2 H := by have := s.2; dsimp only [numStages] at this; omega
    have hpow_le : 2 ^ s.1 ≤ H := le_trans (Nat.pow_le_pow_right (by norm_num) hs_le)
      (Nat.pow_log_le_self 2 (by omega))
    exact hSA L (H / 2 ^ s.1) (by omega) (Nat.div_pos hpow_le (by positivity))
      (le_trans (Nat.div_le_self _ _) (by omega))
  let stages : ∀ s : Fin numStages, SparseAssignmentGraph L (H / 2 ^ s.1) D D :=
    fun s => (hstage_ex s).some
  have hD_le : D ≤ L ^ (d_D + 1) := coeff_mul_pow_le L c_D d_D hcD_le_L
  have hL_pow_mono : ∀ {e₁ e₂ : ℕ}, e₁ ≤ e₂ → L ^ e₁ ≤ L ^ e₂ := fun h =>
    Nat.pow_le_pow_right hL_pos h
  have hb_le : b ≤ L ^ (d_D + 4) := by
    have h1 : 2 * D * L ^ 2 ≤ 2 * L ^ (d_D + 3) := by
      have : L ^ (d_D + 1) * L ^ 2 = L ^ (d_D + 3) := by rw [← pow_add]
      calc 2 * D * L ^ 2 = 2 * (D * L ^ 2) := by ring
        _ ≤ 2 * (L ^ (d_D + 1) * L ^ 2) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hD_le)
        _ = 2 * L ^ (d_D + 3) := by rw [this]
    have h2 : 10 ≤ L ^ (d_D + 3) :=
      le_trans hL10 (by simpa using hL_pow_mono (show 1 ≤ d_D + 3 by omega))
    have h3 : 3 * L ^ (d_D + 3) ≤ L ^ (d_D + 4) := coeff_mul_pow_le L 3 (d_D + 3) (by omega)
    dsimp only [b]; omega
  have hp_le_pow : p ≤ L ^ (d_D + 5) :=
    le_trans hp_le (le_trans (Nat.mul_le_mul_left 2 hb_le) (coeff_mul_pow_le L 2 (d_D + 4) (by omega)))
  let stageK_fn (s : Fin numStages) : ℕ := H / 2 ^ s.1
  let stageCopies_fn (s : Fin numStages) : ℕ := (100 * H + stageK_fn s - 1) / stageK_fn s
  let SndCard : ℕ := ∑ s : Fin numStages, (stages s).numBuckets * stageCopies_fn s
  have hSndCard_le : SndCard ≤ L ^ (d_D + 5) * H := by
    have hstage_le : ∀ s : Fin numStages,
        (stages s).numBuckets * stageCopies_fn s ≤ 101 * D * H := fun s => by
      have hs_le : s.1 ≤ Nat.log 2 H := by have := s.2; dsimp only [numStages] at this; omega
      have hK_pos : 1 ≤ stageK_fn s := Nat.div_pos
        (le_trans (Nat.pow_le_pow_right (by norm_num) hs_le) (Nat.pow_log_le_self 2 (by omega)))
        (by positivity)
      have hK_le : stageK_fn s ≤ H := Nat.div_le_self H _
      have hcp_mul : stageCopies_fn s * stageK_fn s ≤ 101 * H := by
        have h1 : stageK_fn s * stageCopies_fn s ≤ 100 * H + stageK_fn s - 1 :=
          Nat.mul_div_le (100 * H + stageK_fn s - 1) (stageK_fn s)
        rw [Nat.mul_comm] at h1; omega
      calc (stages s).numBuckets * stageCopies_fn s
          ≤ (stageK_fn s * D) * stageCopies_fn s :=
            Nat.mul_le_mul_right _ (stages s).buckets_le
        _ = D * (stageCopies_fn s * stageK_fn s) := by ring
        _ ≤ D * (101 * H) := Nat.mul_le_mul_left D hcp_mul
        _ = 101 * D * H := by ring
    have h101 : 101 * L ^ (d_D + 2) ≤ L ^ (d_D + 5) := by
      have h1000 : 101 ≤ L ^ 3 := by
        calc 101 ≤ 10 ^ 3 := by norm_num
          _ ≤ L ^ 3 := Nat.pow_le_pow_left hL10 3
      calc 101 * L ^ (d_D + 2) ≤ L ^ 3 * L ^ (d_D + 2) := Nat.mul_le_mul_right _ h1000
        _ = L ^ (d_D + 5) := by rw [← pow_add]; congr 1; omega
    calc SndCard ≤ ∑ _s : Fin numStages, 101 * D * H := Finset.sum_le_sum fun s _ => hstage_le s
      _ = numStages * (101 * D * H) := by simp
      _ ≤ L * (101 * L ^ (d_D + 1) * H) :=
          Nat.mul_le_mul hnumStages_le (Nat.mul_le_mul_right H (Nat.mul_le_mul_left 101 hD_le))
      _ = (101 * (L * L ^ (d_D + 1))) * H := by ring
      _ = (101 * L ^ (d_D + 2)) * H := by rw [← pow_succ']
      _ ≤ L ^ (d_D + 5) * H := Nat.mul_le_mul_right H h101
  let M₀ : ℕ := max SndCard (100 * H)
  have hM₀_le : M₀ ≤ L ^ (d_D + 5) * H := by
    refine max_le hSndCard_le ?_
    have h100 : 100 ≤ L ^ (d_D + 5) := by
      calc 100 = 10 ^ 2 := by norm_num
        _ ≤ L ^ 2 := Nat.pow_le_pow_left hL10 2
        _ ≤ L ^ (d_D + 5) := hL_pow_mono (by omega)
    exact Nat.mul_le_mul_right H h100
  have hM₀_le_N : M₀ ≤ N := by
    calc M₀ ≤ L ^ (d_D + 5) * H := hM₀_le
      _ ≤ L ^ u * H := Nat.mul_le_mul_right H (hL_pow_mono (by dsimp only [u]; omega))
      _ ≤ N := Nat.mul_div_le N (L ^ u)
  let t : ℕ := Nat.clog 2 M₀
  have ht1 : 1 ≤ t := by
    have hM2 : 2 ≤ M₀ := le_trans (by omega : 2 ≤ 100 * H) (le_max_right _ _)
    exact Nat.clog_pos (by norm_num) (by omega)
  have htL : t ≤ L := (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by omega)
  have h2t_ge : M₀ ≤ 2 ^ t := Nat.le_pow_clog (by norm_num) M₀
  have h2t_le : 2 ^ t ≤ 2 * M₀ := by
    have hpred : 2 ^ (t - 1) < M₀ := Nat.pow_pred_clog_lt_self (by norm_num) (by
      have : 100 * H ≤ M₀ := le_max_right _ _; omega)
    have hsplit : 2 ^ t = 2 * 2 ^ (t - 1) := by
      conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
    omega
  let P : ColoringParams := {
    N := N
    L := L
    D := D
    H := H
    b := b
    p := p
    hp := ⟨hp_prime⟩
    numStages := numStages
    hN := hN2
    hL := hL10
    h2N := h2N
    hD := hD_pos
    hH := hH_pos
    hH_le := hH_le_N
    hb_eq := rfl
    hp_gt := hp_gt
    hp_le := hp_le
    hnumStages := rfl
    hnumStages_le := hnumStages_le
    stages := stages
    t := t
    ht1 := ht1
    htL := htL
  }
  have hcard_Snd_eq : Fintype.card P.Snd = SndCard := by
    simp only [ColoringParams.Snd, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
    rfl
  have hcard_Snd_le : Fintype.card P.Snd ≤ L ^ (d_D + 5) * H := by
    rw [hcard_Snd_eq]; exact hSndCard_le
  have hSnd_le_2t : Fintype.card P.Snd ≤ 2 ^ P.t := by
    rw [hcard_Snd_eq]; exact le_trans (le_max_left _ _) h2t_ge
  have h100H_le_2t : 100 * P.H ≤ 2 ^ P.t := le_trans (le_max_right _ _) h2t_ge
  have hbS_le : P.bS ≤ L ^ (d_D + 6) := by
    have h1 : 4 + L + 2 * D ≤ 4 * L ^ (d_D + 5) := by
      have hL' : L ≤ L ^ (d_D + 5) := by simpa using hL_pow_mono (show 1 ≤ d_D + 5 by omega)
      have h4 : 4 ≤ L ^ (d_D + 5) := le_trans (by omega) hL'
      have hD' : D ≤ L ^ (d_D + 5) := le_trans hD_le (hL_pow_mono (by omega))
      omega
    have h2 : b * (2 * L + 1) ≤ 3 * L ^ (d_D + 5) := by
      calc b * (2 * L + 1) ≤ L ^ (d_D + 4) * (3 * L) := Nat.mul_le_mul hb_le (by omega)
        _ = 3 * (L * L ^ (d_D + 4)) := by ring
        _ = 3 * L ^ (d_D + 5) := by rw [← pow_succ']
    have h3 : 7 * L ^ (d_D + 5) ≤ L ^ (d_D + 6) := coeff_mul_pow_le L 7 (d_D + 5) (by omega)
    dsimp only [ColoringParams.bS, P]; omega
  have hbRin_le : P.bRin ≤ L ^ 2 := by
    have h3 : 3 * L ≤ L * L := Nat.mul_le_mul_right L (by omega)
    dsimp only [ColoringParams.bRin, P]; rw [sq]; omega
  have hbRout_le : P.bRout ≤ L ^ 3 := by
    have h1 : t * (2 * L + 1) ≤ L * (3 * L) := Nat.mul_le_mul htL (by omega)
    have h2 : L + L * (3 * L) ≤ 4 * L ^ 2 := by
      have : L ≤ L ^ 2 := by simpa using hL_pow_mono (show 1 ≤ 2 by omega)
      have : L * (3 * L) = 3 * L ^ 2 := by ring
      omega
    have h3 : 4 * L ^ 2 ≤ L ^ 3 := coeff_mul_pow_le L 4 2 (by omega)
    dsimp only [ColoringParams.bRout, P]; omega
  have hmaxR_le : max P.bRin P.bRout ≤ L ^ 3 :=
    max_le (le_trans hbRin_le (hL_pow_mono (by omega))) hbRout_le
  have hcard_Rly_le : Fintype.card P.Rly ≤ L ^ (d_D + 10) * H := by
    have hsub : Fintype.card P.Rly ≤ Fintype.card (Fin (2 * P.t + 1) × Addr P.t × Fin P.R_net) :=
      Fintype.card_subtype_le _
    simp only [Fintype.card_prod, Fintype.card_fin, card_addr] at hsub
    have h2t_pow : 2 ^ P.t ≤ L ^ (d_D + 6) * H := by
      calc 2 ^ t ≤ 2 * M₀ := h2t_le
        _ ≤ 2 * (L ^ (d_D + 5) * H) := Nat.mul_le_mul_left 2 hM₀_le
        _ = (2 * L ^ (d_D + 5)) * H := by ring
        _ ≤ L ^ (d_D + 6) * H :=
            Nat.mul_le_mul_right H (coeff_mul_pow_le L 2 (d_D + 5) (by omega))
    calc Fintype.card P.Rly
        ≤ (2 * P.t + 1) * (2 ^ P.t * P.R_net) := hsub
      _ ≤ (3 * L) * ((L ^ (d_D + 6) * H) * L ^ 2) :=
          Nat.mul_le_mul (by dsimp only [P]; omega) (Nat.mul_le_mul h2t_pow le_rfl)
      _ = (3 * (L * (L ^ (d_D + 6) * L ^ 2))) * H := by ring
      _ = (3 * L ^ (d_D + 9)) * H := by
          congr 1; congr 1
          calc L * (L ^ (d_D + 6) * L ^ 2) = L ^ 1 * (L ^ (d_D + 6) * L ^ 2) := by rw [pow_one]
            _ = L ^ (d_D + 9) := by rw [← pow_add, ← pow_add]; congr 1; omega
      _ ≤ L ^ (d_D + 10) * H := Nat.mul_le_mul_right H (coeff_mul_pow_le L 3 (d_D + 9) (by omega))
  have hU_lt : P.totalUnits < P.N := by
    have hU1 : Fintype.card P.Snd * (P.bS - 1) ≤ L ^ (2 * d_D + 11) * H := by
      calc Fintype.card P.Snd * (P.bS - 1)
          ≤ (L ^ (d_D + 5) * H) * L ^ (d_D + 6) :=
            Nat.mul_le_mul hcard_Snd_le (le_trans (Nat.sub_le _ _) hbS_le)
        _ = (L ^ (d_D + 5) * L ^ (d_D + 6)) * H := by ring
        _ = L ^ (2 * d_D + 11) * H := by rw [← pow_add]; congr 1; congr 1; omega
    have hU2 : ∑ r : P.Rly, P.rlySlots r ≤ L ^ (2 * d_D + 12) * H := by
      calc ∑ r : P.Rly, P.rlySlots r
          ≤ ∑ _r : P.Rly, max P.bRin P.bRout := Finset.sum_le_sum fun r _ => by
            dsimp only [ColoringParams.rlySlots]; split_ifs
            · exact le_max_right _ _
            · exact le_max_left _ _
        _ = Fintype.card P.Rly * max P.bRin P.bRout := by simp
        _ ≤ (L ^ (d_D + 10) * H) * L ^ 3 := Nat.mul_le_mul hcard_Rly_le hmaxR_le
        _ = (L ^ (d_D + 10) * L ^ 3) * H := by ring
        _ = L ^ (d_D + 13) * H := by rw [← pow_add]
        _ ≤ L ^ (2 * d_D + 12) * H := Nat.mul_le_mul_right H (hL_pow_mono (by omega))
    have hU_le : P.totalUnits ≤ L ^ (2 * d_D + 13) * H := by
      have h1 : L ^ (2 * d_D + 11) ≤ L ^ (2 * d_D + 12) := hL_pow_mono (by omega)
      have h2 : 2 * L ^ (2 * d_D + 12) ≤ L ^ (2 * d_D + 13) :=
        coeff_mul_pow_le L 2 (2 * d_D + 12) (by omega)
      dsimp only [ColoringParams.totalUnits]
      calc Fintype.card P.Snd * (P.bS - 1) + ∑ r : P.Rly, P.rlySlots r
          ≤ L ^ (2 * d_D + 11) * H + L ^ (2 * d_D + 12) * H := Nat.add_le_add hU1 hU2
        _ ≤ L ^ (2 * d_D + 12) * H + L ^ (2 * d_D + 12) * H :=
            Nat.add_le_add_right (Nat.mul_le_mul_right H h1) _
        _ = (2 * L ^ (2 * d_D + 12)) * H := by ring
        _ ≤ L ^ (2 * d_D + 13) * H := Nat.mul_le_mul_right H h2
    have hlt_pow : L ^ (2 * d_D + 13) < L ^ u :=
      Nat.pow_lt_pow_right (by omega) (by dsimp only [u]; omega)
    calc P.totalUnits ≤ L ^ (2 * d_D + 13) * H := hU_le
      _ < L ^ u * H := Nat.mul_lt_mul_of_pos_right hlt_pow hH_pos
      _ ≤ N := Nat.mul_div_le N (L ^ u)
  have hSnd_le_N : Fintype.card P.Snd ≤ N := le_trans hcard_Snd_le (by
    calc L ^ (d_D + 5) * H ≤ L ^ u * H :=
          Nat.mul_le_mul_right H (hL_pow_mono (by dsimp only [u]; omega))
      _ ≤ N := Nat.mul_div_le N (L ^ u))
  have hRly_le_N : Fintype.card P.Rly ≤ N := le_trans hcard_Rly_le (by
    calc L ^ (d_D + 10) * H ≤ L ^ u * H :=
          Nat.mul_le_mul_right H (hL_pow_mono (by dsimp only [u]; omega))
      _ ≤ N := Nat.mul_div_le N (L ^ u))
  have hN_le_hit : P.N ≤ P.L ^ a * (P.H + 1) := by
    have hdiv := Nat.div_add_mod N (L ^ u)
    have hmod := Nat.mod_lt N (by positivity : 0 < L ^ u)
    have h1 : N ≤ L ^ u * (H + 1) := by dsimp only [H]; rw [mul_add, mul_one]; omega
    exact le_trans h1 (Nat.mul_le_mul_right _ (hL_pow_mono (by dsimp only [u, a]; omega)))
  exact coloring_of_params P d_D a (by dsimp only [a]; omega)
    hU_lt hSnd_le_2t h100H_le_2t hb_le hp_le_pow hbS_le hbRin_le hmaxR_le
    hSnd_le_N hRly_le_N hN_le_hit

/-- Main Theorem of `coloring.md` (TUZ-based form faithful to `coloring.md` §1). -/
theorem coloringLemma_of_tuz (htuz : TUZDisperserHypothesis) :
    ColoringLemmaStatement :=
  coloringLemma_of_sparseAssignment (sparseAssignment_of_tuz htuz)

/-- Main Theorem of `coloring.md` (**unconditional**, discharging §1 via
`sparseAssignment_unconditional` using `(2L)`-wise independent polynomial hashes
and `O(L^3)`-gate Horner circuits). -/
theorem coloringLemma_unconditional : ColoringLemmaStatement :=
  coloringLemma_of_sparseAssignment sparseAssignment_unconditional

end

end DensityFolkman

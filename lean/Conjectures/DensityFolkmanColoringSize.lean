import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Conjectures.DensityFolkmanDefs
import Conjectures.DensityFolkmanColoringGraph
import Conjectures.DensityFolkmanColoringBuild

/-!
# Cardinality, Palette Bound, Base Independent Set, and Object Bijection (`coloring.md` §§3–4)

Proves unconditionally for any `S : ColoringSetup`:
1. `Fintype S.FVertex` and `Fintype S.FColorIdx` with explicit polynomial upper
   bounds `card_FVertex_le` and `card_FColorIdx_le` (`coloring.md` §3).
2. `exists_base_indep_card_N` and `N_le_card_FVertex` (`N ≤ |V(FGraph S)|`).
3. Explicit bijection (`objMap`, `objMap_bijective`) between `Fin S.N` and the
   disjoint union of basic cliques, sender ordinary units, and relay ordinary units.
-/

namespace DensityFolkman

open Finset SimpleGraph

noncomputable section

private def sndLblEmbed (L p : ℕ) :
    SndLbl L p →
      ((Unit ⊕ Bool) ⊕ (Fin L ⊕ Option (Fin L))) ⊕
      (((Bool × Fin L) ⊕ (Bool × Bool)) ⊕ (ZMod p ⊕ (ZMod p × Bool)))
  | .unit          => Sum.inl (Sum.inl (Sum.inl ()))
  | .bit v         => Sum.inl (Sum.inl (Sum.inr v))
  | .pos k         => Sum.inl (Sum.inr (Sum.inl k))
  | .optPos k      => Sum.inl (Sum.inr (Sum.inr k))
  | .dirPos d k    => Sum.inr (Sum.inl (Sum.inl (d, k)))
  | .gatePair a b  => Sum.inr (Sum.inl (Sum.inr (a, b)))
  | .fieldVal v    => Sum.inr (Sum.inr (Sum.inl v))
  | .stepPair v b  => Sum.inr (Sum.inr (Sum.inr (v, b)))

private lemma sndLblEmbed_inj (L p : ℕ) : Function.Injective (sndLblEmbed L p) := by
  intro a b h
  cases a <;> cases b <;> simp_all [sndLblEmbed]

instance instFintypeSndLbl (L p : ℕ) [NeZero p] : Fintype (SndLbl L p) :=
  @Fintype.ofFinite (SndLbl L p) (Finite.of_injective _ (sndLblEmbed_inj L p))

lemma card_sndLbl_le (L p : ℕ) [NeZero p] :
    Fintype.card (SndLbl L p) ≤ 3 * p + 4 * L + 8 := by
  have h := Fintype.card_le_of_injective _ (sndLblEmbed_inj L p)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_bool,
    Fintype.card_fin, Fintype.card_option, ZMod.card] at h
  omega

private def rlyLblEmbed (L R_net : ℕ) :
    RlyLbl L R_net →
      (Bool ⊕ (Bool × Fin R_net)) ⊕
      (((Bool × Fin R_net) × Bool) ⊕ (Option (Fin L) ⊕ (Bool × Bool)))
  | .bit v         => Sum.inl (Sum.inl v)
  | .port f c      => Sum.inl (Sum.inr (f, c))
  | .fwd f c b     => Sum.inr (Sum.inl ((f, c), b))
  | .optPos k      => Sum.inr (Sum.inr (Sum.inl k))
  | .bitPair bm bc => Sum.inr (Sum.inr (Sum.inr (bm, bc)))

private lemma rlyLblEmbed_inj (L R_net : ℕ) : Function.Injective (rlyLblEmbed L R_net) := by
  intro a b h
  cases a <;> cases b <;> simp_all [rlyLblEmbed]

instance instFintypeRlyLbl (L R_net : ℕ) : Fintype (RlyLbl L R_net) :=
  @Fintype.ofFinite (RlyLbl L R_net) (Finite.of_injective _ (rlyLblEmbed_inj L R_net))

lemma card_rlyLbl_le (L R_net : ℕ) :
    Fintype.card (RlyLbl L R_net) ≤ 6 * R_net + L + 7 := by
  have h := Fintype.card_le_of_injective _ (rlyLblEmbed_inj L R_net)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_option] at h
  omega

namespace ColoringSetup

variable (S : ColoringSetup)

private def fVertexEmbed :
    S.FVertex →
      ((Fin S.numBasic × Fin S.b) ⊕
       (S.Snd × Fin (S.bS - 1) × Fin S.b) ⊕
       (Σ r : S.Rly, Fin (S.rlySlots r) × Fin S.b)) ⊕
      ((S.Snd × SndSlot S.L S.D S.b × SndLbl S.L S.p × Fin S.b × Fin S.b × Fin S.b) ⊕
       (S.Rly × RlyInSlot S.L × RlyLbl S.L S.R_net × Fin S.b × Fin S.b × Fin S.b) ⊕
       (S.Rly × RlyOutSlot S.t S.L × RlyLbl S.L S.R_net × Fin S.b × Fin S.b))
  | .basic u c                     => Sum.inl (Sum.inl (u, c))
  | .sndOrd snd j c                => Sum.inl (Sum.inr (Sum.inl (snd, j, c)))
  | .rlyOrd r j c                  => Sum.inl (Sum.inr (Sum.inr ⟨r, j, c⟩))
  | .sndAct snd sl l c₁ c₂ cD _ _  => Sum.inr (Sum.inl (snd, sl, l, c₁, c₂, cD))
  | .rlyInAct r _ sl l c₁ c₂ cD _ _ _ => Sum.inr (Sum.inr (Sum.inl (r, sl, l, c₁, c₂, cD)))
  | .rlyOutAct r _ sl l c₁ c₂ _ _  => Sum.inr (Sum.inr (Sum.inr (r, sl, l, c₁, c₂)))

private lemma fVertexEmbed_inj : Function.Injective S.fVertexEmbed := by
  intro u v h
  cases u <;> cases v <;> simp only [fVertexEmbed, Sum.inl.injEq, Sum.inr.injEq,
    Prod.mk.injEq, reduceCtorEq] at h
  · rcases h with ⟨rfl, rfl⟩; rfl
  · rcases h with ⟨rfl, rfl, rfl⟩; rfl
  · cases h; rfl
  · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
  · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
  · rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl

instance instFintypeFVertex : Fintype S.FVertex :=
  @Fintype.ofFinite S.FVertex (Finite.of_injective _ S.fVertexEmbed_inj)

private def fColorEmbed :
    S.FColorIdx →
      ((Fin S.b ⊕ (Fin (S.bS - 1) × Fin S.b)) ⊕
       ((Fin S.b × ZMod S.p × Fin S.b × Fin S.b) ⊕
        (SndSlot S.L S.D S.b × SndLbl S.L S.p × Fin S.b × Fin S.b × Fin S.b))) ⊕
      (((Fin (2 * S.t + 1) × Fin (max S.bRin S.bRout) × Fin S.b) ⊕
        (Fin (2 * S.t + 1) × Bool × Fin S.R_net × RlyLbl S.L S.R_net × Fin S.b × Fin S.b × Fin S.b)) ⊕
       ((Fin (2 * S.t + 1) × RlyInSlot S.L × RlyLbl S.L S.R_net × Fin S.b × Fin S.b) ⊕
        ((Fin S.t × Fin S.L × Bool × Fin S.b × Fin S.b) ⊕
         (RlyOutSlot S.t S.L × RlyLbl S.L S.R_net × Fin S.b × Fin S.b))))
  | .basic c                           => Sum.inl (Sum.inl (Sum.inl c))
  | .sndOrd j c                        => Sum.inl (Sum.inl (Sum.inr (j, c)))
  | .sndTest j v c₁ c₂                 => Sum.inl (Sum.inr (Sum.inl (j, v, c₁, c₂)))
  | .sndAct sl l c₁ c₂ cD              => Sum.inl (Sum.inr (Sum.inr (sl, l, c₁, c₂, cD)))
  | .rlyOrd col j c                    => Sum.inr (Sum.inl (Sum.inl (col, j, c)))
  | .rlyPort col pb cp l c₁ c₂ cD      => Sum.inr (Sum.inl (Sum.inr (col, pb, cp, l, c₁, c₂, cD)))
  | .rlyInAct col sl l c₁ c₂           => Sum.inr (Sum.inr (Sum.inl (col, sl, l, c₁, c₂)))
  | .rlyOutCut d k b c₁ c₂             => Sum.inr (Sum.inr (Sum.inr (Sum.inl (d, k, b, c₁, c₂))))
  | .rlyOutAct sl l c₁ c₂              => Sum.inr (Sum.inr (Sum.inr (Sum.inr (sl, l, c₁, c₂))))

private lemma fColorEmbed_inj : Function.Injective S.fColorEmbed := by
  intro a b h
  cases a <;> cases b <;> simp_all [fColorEmbed]

instance instFintypeFColorIdx : Fintype S.FColorIdx :=
  @Fintype.ofFinite S.FColorIdx (Finite.of_injective _ S.fColorEmbed_inj)

/-- Explicit polynomial upper bound on `|V(FGraph S)|` (`coloring.md` §3). -/
lemma card_FVertex_le :
    Fintype.card S.FVertex ≤
      S.numBasic * S.b +
      Fintype.card S.Snd * (S.bS * S.b + S.bS * (3 * S.p + 4 * S.L + 8) * S.b ^ 3) +
      Fintype.card S.Rly * ((max S.bRin S.bRout) * S.b +
        (S.bRin + S.bRout) * (6 * S.R_net + S.L + 7) * S.b ^ 3) := by
  have h := Fintype.card_le_of_injective _ S.fVertexEmbed_inj
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin] at h
  have hSnd_eq : (∑ x : Fin S.numStages, (S.stages x).numBuckets * S.stageCopies x) =
      Fintype.card S.Snd := by
    simp [ColoringParams.Snd]
  rw [hSnd_eq] at h
  have hSL : Fintype.card (SndSlot S.L S.D S.b) = S.bS := by
    rw [Fintype.card_congr (sndSlotEquiv S.L S.D S.b), Fintype.card_fin]; rfl
  have hRI : Fintype.card (RlyInSlot S.L) = S.bRin := by
    rw [Fintype.card_congr (rlyInSlotEquiv S.L), Fintype.card_fin]; rfl
  have hRO : Fintype.card (RlyOutSlot S.t S.L) = S.bRout := by
    rw [Fintype.card_congr (rlyOutSlotEquiv S.t S.L), Fintype.card_fin]; rfl
  have hSndLbl := card_sndLbl_le S.L S.p
  have hRlyLbl := card_rlyLbl_le S.L S.R_net
  have hrlyOrd : ∑ r : S.Rly, S.rlySlots r * S.b ≤ Fintype.card S.Rly * (max S.bRin S.bRout * S.b) := by
    calc ∑ r : S.Rly, S.rlySlots r * S.b
        ≤ ∑ _r : S.Rly, max S.bRin S.bRout * S.b := by
          refine Finset.sum_le_sum fun r _ => Nat.mul_le_mul_right S.b ?_
          dsimp only [ColoringParams.rlySlots]; split_ifs
          · exact le_max_right _ _
          · exact le_max_left _ _
      _ = Fintype.card S.Rly * (max S.bRin S.bRout * S.b) := by simp
  have hb_pos : 1 ≤ S.b := by have := S.hb_eq; omega
  have hb2_le_b3 : S.b * S.b ≤ S.b ^ 3 := by
    calc S.b * S.b = S.b * S.b * 1 := (mul_one _).symm
      _ ≤ S.b * S.b * S.b := Nat.mul_le_mul_left _ hb_pos
      _ = S.b ^ 3 := by ring
  have h1 : Fintype.card S.Snd * ((S.bS - 1) * S.b) ≤ Fintype.card S.Snd * (S.bS * S.b) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have h2 : Fintype.card S.Snd * (Fintype.card (SndSlot S.L S.D S.b) *
      (Fintype.card (SndLbl S.L S.p) * (S.b * (S.b * S.b)))) ≤
      Fintype.card S.Snd * (S.bS * (3 * S.p + 4 * S.L + 8) * S.b ^ 3) := by
    rw [hSL, show S.b * (S.b * S.b) = S.b ^ 3 by ring]
    calc Fintype.card S.Snd * (S.bS * (Fintype.card (SndLbl S.L S.p) * S.b ^ 3))
        = Fintype.card S.Snd * (S.bS * Fintype.card (SndLbl S.L S.p) * S.b ^ 3) := by ring
      _ ≤ Fintype.card S.Snd * (S.bS * (3 * S.p + 4 * S.L + 8) * S.b ^ 3) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hSndLbl))
  have h3 : Fintype.card S.Rly * (Fintype.card (RlyInSlot S.L) *
      (Fintype.card (RlyLbl S.L S.R_net) * (S.b * (S.b * S.b)))) ≤
      Fintype.card S.Rly * (S.bRin * (6 * S.R_net + S.L + 7) * S.b ^ 3) := by
    rw [hRI, show S.b * (S.b * S.b) = S.b ^ 3 by ring]
    calc Fintype.card S.Rly * (S.bRin * (Fintype.card (RlyLbl S.L S.R_net) * S.b ^ 3))
        = Fintype.card S.Rly * (S.bRin * Fintype.card (RlyLbl S.L S.R_net) * S.b ^ 3) := by ring
      _ ≤ Fintype.card S.Rly * (S.bRin * (6 * S.R_net + S.L + 7) * S.b ^ 3) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hRlyLbl))
  have h4 : Fintype.card S.Rly * (Fintype.card (RlyOutSlot S.t S.L) *
      (Fintype.card (RlyLbl S.L S.R_net) * (S.b * S.b))) ≤
      Fintype.card S.Rly * (S.bRout * (6 * S.R_net + S.L + 7) * S.b ^ 3) := by
    rw [hRO]
    calc Fintype.card S.Rly * (S.bRout * (Fintype.card (RlyLbl S.L S.R_net) * (S.b * S.b)))
        = Fintype.card S.Rly * (S.bRout * Fintype.card (RlyLbl S.L S.R_net) * (S.b * S.b)) := by ring
      _ ≤ Fintype.card S.Rly * (S.bRout * (6 * S.R_net + S.L + 7) * S.b ^ 3) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hRlyLbl) hb2_le_b3)
  linarith

/-- Explicit polynomial upper bound on `Fintype.card S.FColorIdx` (`coloring.md` §3). -/
lemma card_FColorIdx_le :
    Fintype.card S.FColorIdx ≤
      S.b + S.bS * S.b + S.p * S.b ^ 3 +
      S.bS * (3 * S.p + 4 * S.L + 8) * S.b ^ 3 +
      (2 * S.t + 1) * (max S.bRin S.bRout * S.b +
        (2 * S.R_net + S.bRin + S.bRout) * (6 * S.R_net + S.L + 7) * S.b ^ 3 +
        2 * S.t * S.L * S.b ^ 3) := by
  have h := Fintype.card_le_of_injective _ S.fColorEmbed_inj
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    ZMod.card] at h
  have hSL : Fintype.card (SndSlot S.L S.D S.b) = S.bS := by
    rw [Fintype.card_congr (sndSlotEquiv S.L S.D S.b), Fintype.card_fin]; rfl
  have hRI : Fintype.card (RlyInSlot S.L) = S.bRin := by
    rw [Fintype.card_congr (rlyInSlotEquiv S.L), Fintype.card_fin]; rfl
  have hRO : Fintype.card (RlyOutSlot S.t S.L) = S.bRout := by
    rw [Fintype.card_congr (rlyOutSlotEquiv S.t S.L), Fintype.card_fin]; rfl
  have hSndLbl := card_sndLbl_le S.L S.p
  have hRlyLbl := card_rlyLbl_le S.L S.R_net
  have hb_pos : 1 ≤ S.b := by have := S.hb_eq; omega
  have hb2_le : S.b * S.b ≤ S.b ^ 3 := by
    calc S.b * S.b = S.b * S.b * 1 := (mul_one _).symm
      _ ≤ S.b * S.b * S.b := Nat.mul_le_mul_left _ hb_pos
      _ = S.b ^ 3 := by ring
  have h1 : (S.bS - 1) * S.b ≤ S.bS * S.b := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have h2 : S.b * (S.p * (S.b * S.b)) = S.p * S.b ^ 3 := by ring
  have h3 : Fintype.card (SndSlot S.L S.D S.b) *
      (Fintype.card (SndLbl S.L S.p) * (S.b * (S.b * S.b))) ≤
      S.bS * (3 * S.p + 4 * S.L + 8) * S.b ^ 3 := by
    rw [hSL, show S.b * (S.b * S.b) = S.b ^ 3 by ring]
    calc S.bS * (Fintype.card (SndLbl S.L S.p) * S.b ^ 3)
        = S.bS * Fintype.card (SndLbl S.L S.p) * S.b ^ 3 := by ring
      _ ≤ S.bS * (3 * S.p + 4 * S.L + 8) * S.b ^ 3 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hSndLbl)
  have h4 : (2 * S.t + 1) * (2 * (S.R_net * (Fintype.card (RlyLbl S.L S.R_net) *
      (S.b * (S.b * S.b))))) ≤
      (2 * S.t + 1) * (2 * S.R_net * (6 * S.R_net + S.L + 7) * S.b ^ 3) := by
    rw [show S.b * (S.b * S.b) = S.b ^ 3 by ring]
    apply Nat.mul_le_mul_left
    calc 2 * (S.R_net * (Fintype.card (RlyLbl S.L S.R_net) * S.b ^ 3))
        = 2 * S.R_net * Fintype.card (RlyLbl S.L S.R_net) * S.b ^ 3 := by ring
      _ ≤ 2 * S.R_net * (6 * S.R_net + S.L + 7) * S.b ^ 3 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hRlyLbl)
  have h5 : (2 * S.t + 1) * (Fintype.card (RlyInSlot S.L) *
      (Fintype.card (RlyLbl S.L S.R_net) * (S.b * S.b))) ≤
      (2 * S.t + 1) * (S.bRin * (6 * S.R_net + S.L + 7) * S.b ^ 3) := by
    rw [hRI]
    apply Nat.mul_le_mul_left
    calc S.bRin * (Fintype.card (RlyLbl S.L S.R_net) * (S.b * S.b))
        = S.bRin * Fintype.card (RlyLbl S.L S.R_net) * (S.b * S.b) := by ring
      _ ≤ S.bRin * (6 * S.R_net + S.L + 7) * S.b ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hRlyLbl) hb2_le
  have h6 : S.t * (S.L * (2 * (S.b * S.b))) ≤ (2 * S.t + 1) * (2 * S.t * S.L * S.b ^ 3) := by
    have h2t1 : 1 ≤ 2 * S.t + 1 := by omega
    calc S.t * (S.L * (2 * (S.b * S.b)))
        = 1 * (2 * S.t * S.L * (S.b * S.b)) := by ring
      _ ≤ (2 * S.t + 1) * (2 * S.t * S.L * S.b ^ 3) :=
          Nat.mul_le_mul h2t1 (Nat.mul_le_mul_left _ hb2_le)
  have h7 : Fintype.card (RlyOutSlot S.t S.L) *
      (Fintype.card (RlyLbl S.L S.R_net) * (S.b * S.b)) ≤
      (2 * S.t + 1) * (S.bRout * (6 * S.R_net + S.L + 7) * S.b ^ 3) := by
    rw [hRO]
    have h2t1 : 1 ≤ 2 * S.t + 1 := by omega
    calc S.bRout * (Fintype.card (RlyLbl S.L S.R_net) * (S.b * S.b))
        = 1 * (S.bRout * Fintype.card (RlyLbl S.L S.R_net) * (S.b * S.b)) := by ring
      _ ≤ (2 * S.t + 1) * (S.bRout * (6 * S.R_net + S.L + 7) * S.b ^ 3) :=
          Nat.mul_le_mul h2t1 (Nat.mul_le_mul (Nat.mul_le_mul_left _ hRlyLbl) hb2_le)
  linarith

/-- Base independent set of exact cardinality `S.N` (ordinary mode everywhere + one
vertex per basic clique). -/
theorem exists_base_indep_card_N :
    ∃ I : Finset S.FVertex, S.FGraph.IsIndepSet (I : Set S.FVertex) ∧ I.card = S.N := by
  classical
  have hb_pos : 0 < S.b := by have := S.hb_eq; omega
  let c0 : Fin S.b := ⟨0, hb_pos⟩
  let I₁ : Finset S.FVertex := (Finset.univ : Finset (Fin S.numBasic)).image (fun u => .basic u c0)
  let I₂ : Finset S.FVertex := (Finset.univ : Finset (S.Snd × Fin (S.bS - 1))).image
    (fun p => .sndOrd p.1 p.2 c0)
  let I₃ : Finset S.FVertex := (Finset.univ : Finset (Σ r : S.Rly, Fin (S.rlySlots r))).image
    (fun p => .rlyOrd p.1 p.2 c0)
  refine ⟨I₁ ∪ (I₂ ∪ I₃), ?_, ?_⟩
  · intro u hu v hv hne hadj
    have hmem : ∀ w ∈ I₁ ∪ (I₂ ∪ I₃),
        (∃ a, w = .basic a c0) ∨ (∃ s j, w = .sndOrd s j c0) ∨ (∃ r j, w = .rlyOrd r j c0) := by
      intro w hw
      rcases Finset.mem_union.mp hw with h1 | h23
      · rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩; exact Or.inl ⟨a, rfl⟩
      · rcases Finset.mem_union.mp h23 with h2 | h3
        · rcases Finset.mem_image.mp h2 with ⟨p, _, rfl⟩; exact Or.inr (Or.inl ⟨p.1, p.2, rfl⟩)
        · rcases Finset.mem_image.mp h3 with ⟨p, _, rfl⟩; exact Or.inr (Or.inr ⟨p.1, p.2, rfl⟩)
    rcases hmem u hu with ⟨a₁, rfl⟩ | ⟨s₁, j₁, rfl⟩ | ⟨r₁, j₁, rfl⟩ <;>
      rcases hmem v hv with ⟨a₂, rfl⟩ | ⟨s₂, j₂, rfl⟩ | ⟨r₂, j₂, rfl⟩
    · rcases hadj with ⟨_, h | h⟩ <;> (simp only [rawEdge] at h; subst h; exact hne rfl)
    · rcases hadj with ⟨_, h | h⟩ <;> simp [rawEdge] at h
    · rcases hadj with ⟨_, h | h⟩ <;> simp [rawEdge] at h
    · rcases hadj with ⟨_, h | h⟩ <;> simp [rawEdge] at h
    · rcases hadj with ⟨_, h | h⟩ <;> (rcases h with ⟨rfl, rfl⟩; exact hne rfl)
    · rcases hadj with ⟨_, h | h⟩ <;> simp [rawEdge] at h
    · rcases hadj with ⟨_, h | h⟩ <;> simp [rawEdge] at h
    · rcases hadj with ⟨_, h | h⟩ <;> simp [rawEdge] at h
    · rcases hadj with ⟨_, h | h⟩ <;> (rcases h with ⟨rfl, hj⟩; cases Fin.ext hj; exact hne rfl)
  · have hd23 : Disjoint I₂ I₃ := by
      rw [Finset.disjoint_left]; intro w h2 h3
      rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h3 with ⟨_, _, h⟩; cases h
    have hd1 : Disjoint I₁ (I₂ ∪ I₃) := by
      rw [Finset.disjoint_left]; intro w h1 h23
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_union.mp h23 with h2 | h3
      · rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
      · rcases Finset.mem_image.mp h3 with ⟨_, _, h⟩; cases h
    rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd23]
    have hc1 : I₁.card = S.numBasic := by
      rw [Finset.card_image_of_injective _ (fun a b h => by cases h; rfl),
        Finset.card_univ, Fintype.card_fin]
    have hc2 : I₂.card = Fintype.card S.Snd * (S.bS - 1) := by
      rw [Finset.card_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl),
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    have hc3 : I₃.card = ∑ r : S.Rly, S.rlySlots r := by
      rw [Finset.card_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl),
        Finset.card_univ, Fintype.card_sigma]
      simp
    rw [hc1, hc2, hc3]
    have htot : S.numBasic + (Fintype.card S.Snd * (S.bS - 1) + ∑ r : S.Rly, S.rlySlots r) =
        S.numBasic + S.totalUnits := rfl
    rw [htot]
    exact Nat.sub_add_cancel (le_of_lt S.hU_lt)

lemma N_le_card_FVertex : S.N ≤ Fintype.card S.FVertex := by
  obtain ⟨I, _, hcard⟩ := S.exists_base_indep_card_N
  exact hcard ▸ Finset.card_le_univ I

/-- Explicit object-index map from basic cliques + sender units + relay units to `Fin S.N`. -/
def objMap :
    Fin S.numBasic ⊕ (S.Snd × Fin (S.bS - 1)) ⊕ (Σ r : S.Rly, Fin (S.rlySlots r)) → Fin S.N
  | Sum.inl u           => S.basicObj u
  | Sum.inr (Sum.inl p) => S.sndUnitObj p.1 p.2
  | Sum.inr (Sum.inr p) => S.rlyUnitObj p.1 p.2

lemma objMap_bijective : Function.Bijective S.objMap := by
  constructor
  · intro a b heq
    have hv := congrArg Fin.val heq
    rcases a with u₁ | ⟨s₁, j₁⟩ | ⟨r₁, j₁⟩ <;> rcases b with u₂ | ⟨s₂, j₂⟩ | ⟨r₂, j₂⟩
    all_goals simp only [objMap, basicObj, sndUnitObj, rlyUnitObj] at hv
    · exact congrArg Sum.inl (Fin.ext hv)
    · omega
    · omega
    · omega
    · have hbS : 1 ≤ S.bS - 1 := by dsimp only [ColoringParams.bS]; omega
      have hq : (S.sndNum s₁).1 = (S.sndNum s₂).1 := by
        have h1 : ((S.sndNum s₁).1 * (S.bS - 1) + j₁.1) / (S.bS - 1) = (S.sndNum s₁).1 := by
          rw [Nat.mul_comm, Nat.mul_add_div hbS, Nat.div_eq_of_lt j₁.2, add_zero]
        have h2 : ((S.sndNum s₂).1 * (S.bS - 1) + j₂.1) / (S.bS - 1) = (S.sndNum s₂).1 := by
          rw [Nat.mul_comm, Nat.mul_add_div hbS, Nat.div_eq_of_lt j₂.2, add_zero]
        have : (S.sndNum s₁).1 * (S.bS - 1) + j₁.1 = (S.sndNum s₂).1 * (S.bS - 1) + j₂.1 := by omega
        rw [← h1, ← h2, this]
      have hs_eq : s₁ = s₂ := S.sndNum.injective (Fin.ext hq)
      have hj_eq : j₁ = j₂ := Fin.ext (by rw [hq] at hv; omega)
      exact congrArg (Sum.inr ∘ Sum.inl) (Prod.ext hs_eq hj_eq)
    · have h1 : (S.sndNum s₁).1 + 1 ≤ Fintype.card S.Snd := (S.sndNum s₁).2
      have h2 : j₁.1 + 1 ≤ S.bS - 1 := j₁.2
      nlinarith
    · omega
    · have h1 : (S.sndNum s₂).1 + 1 ≤ Fintype.card S.Snd := (S.sndNum s₂).2
      have h2 : j₂.1 + 1 ≤ S.bS - 1 := j₂.2
      nlinarith
    · have hnr : S.rlyUnitNum ⟨r₁, j₁⟩ = S.rlyUnitNum ⟨r₂, j₂⟩ := Fin.ext (by omega)
      exact congrArg (Sum.inr ∘ Sum.inr) (S.rlyUnitNum.injective hnr)
  · intro y
    by_cases h1 : y.1 < S.numBasic
    · exact ⟨Sum.inl ⟨y.1, h1⟩, Fin.ext rfl⟩
    · by_cases h2 : y.1 < S.numBasic + Fintype.card S.Snd * (S.bS - 1)
      · have hbS : 0 < S.bS - 1 := by dsimp only [ColoringParams.bS]; omega
        let m := y.1 - S.numBasic
        have hq : m / (S.bS - 1) < Fintype.card S.Snd := Nat.div_lt_of_lt_mul (by
          have : m < Fintype.card S.Snd * (S.bS - 1) := by omega
          rwa [Nat.mul_comm] at this)
        let snd := S.sndNum.symm ⟨m / (S.bS - 1), hq⟩
        let j : Fin (S.bS - 1) := ⟨m % (S.bS - 1), Nat.mod_lt m hbS⟩
        refine ⟨Sum.inr (Sum.inl (snd, j)), Fin.ext ?_⟩
        simp only [objMap, sndUnitObj, snd, Equiv.apply_symm_apply, j]
        have hdm := Nat.div_add_mod m (S.bS - 1)
        rw [Nat.mul_comm] at hdm; omega
      · let m := y.1 - (S.numBasic + Fintype.card S.Snd * (S.bS - 1))
        have hm_lt : m < ∑ r : S.Rly, S.rlySlots r := by
          have hy := y.2
          have htot : S.numBasic + (Fintype.card S.Snd * (S.bS - 1) +
              ∑ r : S.Rly, S.rlySlots r) = S.N := Nat.sub_add_cancel (le_of_lt S.hU_lt)
          omega
        let p := S.rlyUnitNum.symm ⟨m, hm_lt⟩
        refine ⟨Sum.inr (Sum.inr p), Fin.ext ?_⟩
        simp only [objMap, rlyUnitObj, Sigma.eta, p, Equiv.apply_symm_apply]; omega

end ColoringSetup

end

end DensityFolkman

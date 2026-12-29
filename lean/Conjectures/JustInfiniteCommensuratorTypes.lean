import Conjectures.JustInfiniteCommensuratorTypes.TheoremOne
import Conjectures.JustInfiniteCommensuratorTypes.TheoremTwo

/-!
# Commensurators of hereditarily just infinite profinite groups

This is the formalization of `results/just-infinite-commensurator-types/PROOF.md`, which answers
Questions 4, 5 and 6 of Barnea, Ershov and Weigel, *Abstract commensurators of profinite groups*.

* `Basic`: the definitions (`Onc`, `virtualCenter`, the three types, envelopes) and proofs of
  Propositions 5.1 and 5.5 and Theorem 5.4 of that paper.
* `Wreath`, `Tower`, `LemmaOne`: towers of finite groups, their limit groups, Lemmas 1 and 2.
* `TowerOne`, `Linear`, `TheoremOne`: `theorem_one` (Theorem 1), `question_five_no` and
  `question_six_no`.
* `TowerTwo`, `Factors`, `LemmaFour`, `TheoremTwo`: the tower with coordinates, Lemmas 3 and 4,
  `theorem_two` (Theorem 2 and Question 4) and `question_four_envelope`. Below, `exists_acts_of_le`
  states Lemma 4 with the range of the written proof.

No published theorem is assumed.
-/

namespace JustInfiniteCommensuratorTypes

/-! ### Lemma 4 for automorphisms of `B_m` -/

open SemidirectProduct Topology FreeProPPerfectAutomorphisms
  FreeProPPerfectAutomorphisms.LocalIso FreeProPCommensuratorRank Pointwise

namespace Tower

variable {𝒯 : Tower}

/-- Lemma 3 in `Comm G`: the class of an isomorphism `φ` between open subgroups of `G = B_0` that
both contain `B_m` normalizes `B_j` for all `j ≥ m`. -/
theorem conj_smul_im (hc : ∀ j l, j ≤ l → Nat.card (𝒯.P j) < Nat.card (𝒯.S l)) (φ : LocalIso 𝒯.G)
    {m : ℕ} (hm : ∀ g : 𝒯.G, (g : 𝒯.M) ∈ 𝒯.B m → g ∈ φ.src)
    (hm' : ∀ g : 𝒯.G, (g : 𝒯.M) ∈ 𝒯.B m → g ∈ φ.tgt) {j : ℕ} (hj : m ≤ j) :
    MulAut.conj (commOf φ) • im (𝒯.B j) = im (𝒯.B j) := by
  have key : ∀ ψ : LocalIso 𝒯.G, (∀ g : 𝒯.G, (g : 𝒯.M) ∈ 𝒯.B m → g ∈ ψ.src) →
      ∀ g : 𝒯.G, (g : 𝒯.M) ∈ 𝒯.B j → ∃ v : 𝒯.G, ψ.Rel g v ∧ (v : 𝒯.M) ∈ 𝒯.B j :=
    fun ψ h g hg => by
      obtain ⟨v, hv⟩ := exists_rel ψ (h g (B_anti hj hg))
      exact ⟨v, hv, rel_mem hc ψ h hj hv hg⟩
  refine le_antisymm (smul_im_le fun b hb => ?_) ?_
  · obtain ⟨v, hv, hvB⟩ := key φ hm ⟨b, B_anti (Nat.zero_le j) hb⟩ hb
    refine ⟨v, hvB, ?_⟩
    have := conj_emb φ hv
    rwa [← toComm_coe, ← toComm_coe] at this
  · rintro _ ⟨b, hb, rfl⟩
    obtain ⟨v, hv, hvB⟩ := key φ.inv hm' ⟨b, B_anti (Nat.zero_le j) hb⟩ hb
    refine ⟨_, ⟨v, hvB, rfl⟩, ?_⟩
    have := conj_emb φ (inv_rel.1 hv)
    rwa [← toComm_coe, ← toComm_coe] at this

end Tower

/-- **Lemma 4** as in the written proof, for all `j ≥ m`: if `φ` is an isomorphism between open
subgroups of `G = B_0` that both contain `B_m`, for example an automorphism of `B_m`, then it
permutes the factors of `T_j` like an element of `P_j`. -/
theorem exists_acts_of_le (φ : LocalIso towerTwo.G) {m : ℕ}
    (hm : ∀ g : towerTwo.G, (g : towerTwo.M) ∈ towerTwo.B m → g ∈ φ.src)
    (hm' : ∀ g : towerTwo.G, (g : towerTwo.M) ∈ towerTwo.B m → g ∈ φ.tgt) {j : ℕ} (hj : m ≤ j) :
    ∃ p, towerTwo.Acts j (commOf φ) p :=
  have h : ∀ k, j ≤ k → _ := fun _ hk =>
    Tower.conj_smul_im (fun _ _ => card_P_lt_card_S) φ hm hm' (hj.trans hk)
  exists_acts_of (h j le_rfl) (h _ (by omega)) (h _ (by omega))

end JustInfiniteCommensuratorTypes

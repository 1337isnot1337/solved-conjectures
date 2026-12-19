module

public import Conjectures.MajorityRegular.Basic
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Powerset

/-!
# A uniform layer between nested sets

If R ⊆ I ⊆ R ∪ D, simultaneous permutations of the three sets preserve
both inclusions and send I uniformly over its layer. This finite sum
argument requires no random variables or conditional measures.
-/

@[expose] public section

namespace RegularMajority
noncomputable section
open Finset Equiv
open scoped Classical
variable {V : Type*} {T : Finset V} {s d : ℕ}

def act (T : Finset V) (σ : Perm T) : Perm V :=
  σ.extendDomain (p := (· ∈ T)) (Equiv.refl _)

lemma act_at (σ : Perm T) {v : V} (hv : v ∈ T) :
    act T σ v = (σ ⟨v,hv⟩ : V) :=
  σ.extendDomain_apply_subtype (p := (· ∈ T)) (Equiv.refl _) hv

lemma act_T (σ : Perm T) : T.map (act T σ).toEmbedding = T := by
  refine eq_of_subset_of_card_le ?_ (by simp)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  rw [Equiv.coe_toEmbedding, act_at σ hx]
  exact (σ ⟨x,hx⟩).2

lemma act_sub (σ : Perm T) (U : Finset V) :
    U.map (act T σ).toEmbedding ⊆ T ↔ U ⊆ T := by
  conv_lhs => rhs; rw [← act_T σ]
  exact map_subset_map

lemma act_layer (σ : Perm T) (I : Finset V) :
    I.map (act T σ).toEmbedding ∈ T.powersetCard s ↔ I ∈ T.powersetCard s := by
  rw [mem_powersetCard, mem_powersetCard, card_map, act_sub]

lemma act_between {I J : Finset V} (hi : I ∈ T.powersetCard s) (hj : J ∈ T.powersetCard s) :
    ∃ τ : Perm T, I.map (act T τ).toEmbedding = J := by
  obtain ⟨his,hic⟩ := mem_powersetCard.mp hi
  obtain ⟨hjs,hjc⟩ := mem_powersetCard.mp hj
  let e := I.equivOfCardEq (hic.trans hjc.symm)
  let f : I → T := fun x => ⟨x, his x.2⟩
  let g : I → T := fun x => ⟨e x, hjs (e x).2⟩
  obtain ⟨τ,hτ⟩ := Perm.exists_extending_pair f g
    (fun _ _ h => Subtype.ext (congrArg (fun t : T => (t : V)) h))
    (fun _ _ h => e.injective (Subtype.ext (congrArg (fun t : T => (t : V)) h)))
  refine ⟨τ, eq_of_subset_of_card_le ?_ (by simp [hic, hjc])⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  rw [Equiv.coe_toEmbedding, act_at τ (his hx)]
  change (τ (f ⟨x,hx⟩) : V) ∈ J
  rw [hτ]
  exact (e ⟨x,hx⟩).2

lemma sum_act (σ : Perm T) (B : Finset V → ℝ) (s : ℕ) :
    ∑ I ∈ T.powersetCard s, B (I.map (act T σ).toEmbedding) =
      ∑ I ∈ T.powersetCard s, B I := by
  apply sum_equiv (act T σ).finsetCongr (fun i => (act_layer σ i).symm)
  exact fun _ _ => rfl

lemma shuffle {I : Finset V} (hi : I ∈ T.powersetCard s) (B : Finset V → ℝ) :
    (Fintype.card (Perm T) : ℝ) * (∑ J ∈ T.powersetCard s, B J) =
      (T.card.choose s : ℝ) * ∑ σ : Perm T, B (I.map (act T σ).toEmbedding) := by
  have same (J : Finset V) (hj : J ∈ T.powersetCard s) :
      (∑ σ : Perm T, B (J.map (act T σ).toEmbedding)) =
        ∑ σ : Perm T, B (I.map (act T σ).toEmbedding) := by
    obtain ⟨τ,hτ⟩ := act_between hi hj
    apply Fintype.sum_equiv (Equiv.mulRight τ)
    intro σ
    rw [← hτ, map_map]
    have h : (act T τ).toEmbedding.trans (act T σ).toEmbedding =
        (act T ((Equiv.mulRight τ) σ)).toEmbedding := by
      change ((act T τ).trans (act T σ)).toEmbedding = _
      unfold act
      rw [Perm.extendDomain_trans]
      rfl
    rw [h]
  calc
    _ = ∑ _ : Perm T, ∑ J ∈ T.powersetCard s, B J := by simp
    _ = ∑ σ : Perm T, ∑ J ∈ T.powersetCard s, B (J.map (act T σ).toEmbedding) :=
      sum_congr rfl (fun σ _ => (sum_act σ B s).symm)
    _ = ∑ _J ∈ T.powersetCard s, ∑ σ : Perm T, B (I.map (act T σ).toEmbedding) := by
      rw [sum_comm]
      exact sum_congr rfl same
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_powersetCard]

def crosses (s : ℕ) (R D : Finset V) : Prop := R.card ≤ s ∧ s ≤ (R ∪ D).card

lemma sum_act_two (T : Finset V) (d : ℕ) (σ : Perm T) (G : Finset V → Finset V → ℝ) :
    ∑ D ∈ T.powersetCard d, ∑ R ∈ T.powerset,
      G (D.map (act T σ).toEmbedding) (R.map (act T σ).toEmbedding) =
    ∑ D ∈ T.powersetCard d, ∑ R ∈ T.powerset, G D R := by
  apply sum_equiv (act T σ).finsetCongr (fun i => (act_layer σ i).symm)
  intro i _
  apply sum_equiv (act T σ).finsetCongr
  · intro R
    rw [mem_powerset, mem_powerset, Equiv.finsetCongr_apply, act_sub]
  exact fun _ _ => rfl

/-- Average a simultaneous relabeling of a marked set and a hit set. -/
theorem compare_weighted (T : Finset V) (s d : ℕ) (B : Finset V → ℝ)
    (W : Finset V → Finset V → ℝ)
    (G : Finset V → Finset V → ℝ) (hn : ∀ D R, 0 ≤ G D R)
    (hw : ∀ (σ : Perm T) D R,
      W (D.map (act T σ).toEmbedding) (R.map (act T σ).toEmbedding) = W D R)
    (h : ∀ D ∈ T.powersetCard d, ∀ R ∈ T.powerset,
      ∀ I ∈ T.powersetCard s, R ⊆ I → I ⊆ R ∪ D → W D R * B I ≤ G D R) :
    (∑ D ∈ T.powersetCard d, ∑ R ∈ T.powerset, if crosses s R D then W D R else 0) *
      (∑ I ∈ T.powersetCard s, B I) ≤
    (T.card.choose s : ℝ) * (∑ D ∈ T.powersetCard d, ∑ R ∈ T.powerset, G D R) := by
  let N : ℝ := Fintype.card (Perm T)
  have hp : 0 < N := by unfold N; exact_mod_cast Fintype.card_pos
  let F := fun D R : Finset V => ∑ σ : Perm T,
    G (D.map (act T σ).toEmbedding) (R.map (act T σ).toEmbedding)
  have total : (∑ D ∈ T.powersetCard d, ∑ R ∈ T.powerset, F D R) =
      N * (∑ D ∈ T.powersetCard d, ∑ R ∈ T.powerset, G D R) := by
    unfold F
    simp_rw [sum_comm (s := T.powerset) (t := (univ : Finset (Perm T)))]
    rw [sum_comm]
    simp_rw [sum_act_two]
    simp [N]
  apply le_of_mul_le_mul_left _ hp
  rw [mul_left_comm N _ (∑ _ ∈ T.powersetCard s, _), mul_left_comm N
    (T.card.choose s : ℝ), ← total, sum_mul, mul_sum (a := (T.card.choose s : ℝ))]
  apply sum_le_sum
  intro D hd
  rw [sum_mul, mul_sum (a := (T.card.choose s : ℝ))]
  apply sum_le_sum
  intro R hr
  split
  next hcross =>
    obtain ⟨I,hri,hid,hic⟩ := exists_subsuperset_card_eq
      (subset_union_left (s₂ := D) (s₁ := R)) hcross.1 hcross.2
    have hi : I ∈ T.powersetCard s := mem_powersetCard.mpr
      ⟨hid.trans (union_subset (mem_powerset.mp hr) (mem_powersetCard.mp hd).1),hic⟩
    unfold N
    rw [shuffle hi B, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_sum]
    apply sum_le_sum
    intro σ _
    rw [← hw σ D R]
    apply h _ ((act_layer σ _).mpr hd) _
      (mem_powerset.mpr ((act_sub σ R).mpr (mem_powerset.mp hr))) _ ((act_layer σ I).mpr hi)
      (map_subset_map.mpr hri)
    rw [← map_union]
    exact map_subset_map.mpr hid
  next =>
    rw [zero_mul]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => hn _ _)

end
end RegularMajority

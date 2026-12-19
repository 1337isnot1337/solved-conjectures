module

public import Conjectures.MajorityTournament.Budget
public import Conjectures.MajorityTournament.Rows
public import Conjectures.MajorityTournament.TransferSum
public import Conjectures.MajorityTournament.WeightFacts

/-!
# The first 28 weighted triples

In the cyclic case the final vertex of a triple is tied. This selects
the one row for which the certificate only checks the tied case. The
sum of the two types of adjustment covers half the directed weight
total and the fixed per-row offsets.
-/

@[expose] public section

noncomputable section
namespace MajorityTournament.Charge
open Finset

private theorem both_ok {x c : ℕ} (h : both x c = true) (t : Bool) :
    runRow x c t = true := by
  obtain ⟨hf,ht⟩ := Bool.and_eq_true_iff.mp h
  cases t
  · exact hf
  exact ht

private def adjusted (m : ℕ) (G : ℕ → ℕ → Prop) (x : ℕ) : ℕ :=
  earlyCost m G x +
    (prize weights G x + offsetCharge transfers x (deg (range (3*m)) G x) (isTie G x))

private theorem adjusted_block {m i : ℕ} {G : ℕ → ℕ → Prop}
    (ho : Ordered (3*m) G) (hm : 160 ≤ m) (hi : i < 28)
    (row : ∀ x, x < 84 → internal G x ≤ 2 → runRow x (internal G x) (isTie G x) = true →
      adjusted m G x ≤ 1000000 + ceiling x (internal G x)) :
    (∑ r : Color, adjusted m G (3*i+r.val)) ≤ 3000000 + blockCeiling i := by
  have one (x c : ℕ) (hx : x < 84) (hc : c ≤ 2) (e : internal G x = c)
      (ok : runRow x c (isTie G x) = true) : adjusted m G x ≤ 1000000 + ceiling x c := by
    subst c
    exact row x hx hc ok
  have cases := ordered_block ho (by omega : i < m)
  dsimp only at cases
  have e0 : internal G (3*i) = (slots G (3*i) i).card := by
    rw [internal,show 3*i/3 = i by omega]
  have e1 : internal G (3*i+1) = (slots G (3*i+1) i).card := by
    rw [internal,show (3*i+1)/3 = i by omega]
  have e2 : internal G (3*i+2) = (slots G (3*i+2) i).card := by
    rw [internal,show (3*i+2)/3 = i by omega]
  have checks := verified_rows i (Nat.zero_le i) hi
  simp only [runBlock,Bool.and_eq_true] at checks
  obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩ := checks
  rw [Fin.sum_univ_three]
  change adjusted m G (3*i) + adjusted m G (3*i+1) + adjusted m G (3*i+2) ≤ _
  unfold blockCeiling
  rcases cases with ⟨h0,h1,h2⟩ | ⟨h0,h1,h2,tied⟩
  · have a := one (3*i) 0 (by omega) (by decide) (e0.trans h0) (both_ok ha _)
    have b := one (3*i+1) 1 (by omega) (by decide) (e1.trans h1) (both_ok hb _)
    have c := one (3*i+2) 2 (by omega) (by decide) (e2.trans h2) (both_ok hc _)
    omega
  have a := one (3*i) 1 (by omega) (by decide) (e0.trans h0) (both_ok hd _)
  have b := one (3*i+1) 1 (by omega) (by decide) (e1.trans h1) (both_ok hb _)
  have c := one (3*i+2) 1 (by omega) (by decide) (e2.trans h2) (by rwa [tied])
  omega

theorem head_total {m : ℕ} {G : ℕ → ℕ → Prop} (ho : Ordered (3*m) G) (hm : 160 ≤ m)
    (head_row : ∀ x, x < 84 → internal G x ≤ 2 →
      runRow x (internal G x) (isTie G x) = true →
      earlyCost m G x + (prize weights G x +
        offsetCharge transfers x (deg (range (3*m)) G x) (isTie G x)) ≤
        1000000 + ceiling x (internal G x)) :
    (∑ x ∈ range 84, earlyCost m G x) ≤ 18044749 := by
  have sum : (∑ x ∈ range 84, adjusted m G x) ≤
      ∑ i ∈ range 28, (3000000 + blockCeiling i) := by
    rw [show 84 = 3*28 by rfl,sum_triples,
      Fin.sum_univ_eq_sum_range (fun i => ∑ r : Color, adjusted m G (3*i+r.val))]
    exact sum_le_sum fun i hi => adjusted_block ho hm (mem_range.mp hi) head_row
  unfold adjusted at sum
  rw [sum_add_distrib,sum_add_distrib (s := range 28),sum_const,card_range,
      smul_eq_mul,ceiling_total] at sum
  have covered := adjustments ho hm weights_ok
  rw [weight_total] at covered
  omega

end MajorityTournament.Charge

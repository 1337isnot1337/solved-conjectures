import Conjectures.ErdosFaudreeOrdmanDeficit
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Algebra.Field.ZMod

/-! Round down at a single sufficiently large prime. The unused
capacity can be filled by pairs at an additive cost bounded by the
sum of the deficits plus the floor errors. -/

namespace ErdosFaudreeOrdmanRectangle.Lift
open Finset Filter ErdosFaudreeOrdmanCliqueRatio
open scoped Classical
noncomputable section

variable {I V A : Type} [Fintype V] [LinearOrder V] [Fintype A]

theorem balance (R : V → V → Prop) (sym : ∀ i j, R i j → R j i)
    (K : A → Finset V) (valid : ∀ a, ∀ i ∈ K a, ∀ j ∈ K a, i ≠ j → R i j)
    (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) (h : V → ℝ) (box : ∀ i, h i ∈ Set.Icc (0:ℝ) 1)
    (load : ∀ i j, i ≠ j → R i j → (∑ a ∈ fibre K i j, w a) ∈ Set.Icc (h i * h j) 1)
    {t : ℝ} (lt : (∑ a, w a) + ((Fintype.card V:ℝ)^2 - (∑ i, h i)^2) < t) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (_ : Sym2 V ↪ ZMod p)
      (B : Type) (_ : Fintype B) (L : B → Finset V),
      (∀ a, ∀ i ∈ L a, ∀ j ∈ L a, i ≠ j → R i j) ∧
      (∀ i j, i ≠ j → R i j → (fibre L i j).card = p) ∧
      (Fintype.card B:ℝ) < p*t := by
  let D := (Fintype.card V:ℝ)^2 - (∑ i, h i)^2
  let E := (Fintype.card V:ℝ)^2 * Fintype.card A
  have gap : 0 < t - ((∑ a, w a) + D) := sub_pos.mpr lt
  obtain ⟨n,hn⟩ := exists_nat_gt (E / (t - ((∑ a, w a) + D)))
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (max n (Fintype.card (Sym2 V)))
  obtain ⟨pn,pv⟩ := max_le_iff.mp hp
  have loss := (div_lt_iff₀ gap).mp (hn.trans_le (by exact_mod_cast pn : (n:ℝ) ≤ p))
  let inst : Fact p.Prime := ⟨prime⟩
  obtain ⟨node⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Sym2 V) ≤ Fintype.card (ZMod p) from by rw [ZMod.card]; exact pv)
  obtain ⟨B,fb,L,good,size,eq⟩ := fill R sym K (round w p) p valid
    (fun i j ne r => rounded_le K w p hw i j (load i j ne r).2)
  refine ⟨p,inst,node,B,fb,L,good,size,?_⟩
  rw [eq,Nat.cast_add,Nat.cast_sum,Nat.cast_sum]
  apply (add_le_add (floor_sum w p hw univ).1 (total_loss R K w p hw h box load)).trans_lt
  unfold D E at loss
  linarith

theorem weighted_transfer [Nontrivial V] (R : I → I → Prop) (sym : ∀ i j, R i j → R j i)
    (g : V → I) (K : A → Finset V)
    (valid : ∀ a, ∀ i ∈ K a, ∀ j ∈ K a, i ≠ j → R (g i) (g j))
    (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) (h : V → ℝ) (box : ∀ i, h i ∈ Set.Icc (0:ℝ) 1)
    (load : ∀ i j, i ≠ j → R (g i) (g j) → (∑ a ∈ fibre K i j, w a) ∈ Set.Icc (h i * h j) 1)
    {d : ℕ} (hd : 0 < d) {z : ℝ}
    (lt : (∑ a, w a) + ((Fintype.card V:ℝ)^2 - (∑ i, h i)^2) < z * d^2) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (f : Fin n → I),
      (∀ i j, i ≠ j → (G.Adj i j ↔ R (f i) (f j))) →
      (∀ i, d * (bucket f i).card ≤ n * (bucket g i).card) → (cp G:ℝ) < z*n^2 := by
  obtain ⟨p,prime,node,B,fb,L,ok,sz,cost⟩ := balance (fun i j => R (g i) (g j))
    (fun _ _ => sym _ _) K valid w hw h box load lt
  apply transfer R node L g ok _ hd
  · rw [ZMod.card]
    have pos : 0 < p := prime.out.pos
    rw [div_lt_iff₀ (by positivity)]
    linarith
  intro i j ne r
  rw [ZMod.card]
  exact sz i j ne r

end
end ErdosFaudreeOrdmanRectangle.Lift

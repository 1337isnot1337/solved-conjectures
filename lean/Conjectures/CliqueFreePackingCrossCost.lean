import Conjectures.CliqueFreePackingCrossEstimate

/-!
# Testing a price system on disjoint sets

Use multipliers above one on the first set and zero on the
second. The prices already include the corresponding weights.
We sum over ordered pairs and divide by two for the dual cost.
Deleted edges can still contribute to the internal cost.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

namespace Sparse

structure Price (I : Type) where
  entropy : I → ℝ
  support : I → ℝ
  pair : I → I → ℝ

variable {I : Type} {H F : SimpleGraph I} {S D U : Finset I} {q m n : I → ℝ}
    {h η M : ℝ} {r : ℕ} {P : Price I}

def Price.singles (P : Price I) (S : Finset I) (m : I → ℝ) :=
  ∑ i ∈ S, (P.entropy i*charge (m i) + P.support i)

def Price.pairs (P : Price I) (S D : Finset I) (m : I → ℝ) :=
  ∑ i ∈ S, ∑ j ∈ D, P.pair i j*(m i-1)*(m j-1)

def Price.tested (P : Price I) (U : Finset I) (M : ℝ) :=
  ∀ J ⊆ U, ∀ m : I → ℝ, (∀ i ∈ J, 0 ≤ m i ∧ m i ≤ M) →
    0 ≤ P.singles J m + P.pairs J J m/2

def Price.capped (P : Price I) (q : I → ℝ) (η : ℝ) (i : I) :=
  P.entropy i ≤ η*q i ∧ P.support i ≤ η*q i

def Price.between (P : Price I) (H F : SimpleGraph I) (q : I → ℝ) (i j : I) :=
  (if F.Adj i j then q i*q j else 0) ≤ P.pair i j ∧
    P.pair i j ≤ if H.Adj i j then 4*q i*q j else 0

theorem Price.split (P : Price I) (dis : Disjoint S D) (m : I → ℝ) :
    P.singles (S ∪ D) m + P.pairs (S ∪ D) (S ∪ D) m/2 =
      P.singles S m + P.singles D m +
        (P.pairs S S m + P.pairs S D m + P.pairs D S m + P.pairs D D m)/2 := by
  simp only [singles,pairs,sum_union dis,sum_add_distrib]
  ring

theorem Price.restrict (test : P.tested U M) (sub : S ⊆ U) : P.tested S M :=
  fun J hj => test J (hj.trans sub)

private theorem high_charge {a b : ℝ} (ha : 0 ≤ a) (hb : 1+a ≤ exp b) :
    charge (1+a) ≤ b*a := by
  have pos : 0 < 1+a := by positivity
  have bound := log_le_sub_one_of_pos pos
  have hb' := log_le_log pos hb
  rw [log_exp] at hb'
  unfold charge
  linarith [mul_le_mul_of_nonneg_right hb' ha]

private theorem high_single (hq : ∀ i ∈ S, 0 < q i) (hh : 32 ≤ h) (he : 0 ≤ η)
    (cap : ∀ i ∈ S, P.capped q η i)
    (hn : ∀ i ∈ S, 0 ≤ n i ∧ n i ≤ ceiling r (exp (-16*h)))
    (hm : ∀ i ∈ S, m i = 1+exp (8*h)*n i) :
    P.singles S m ≤ η*(∑ i ∈ S, q i) + ∑ i ∈ S, exp (8*h)*(factor r*η*h*q i)*n i := by
  rw [Price.singles,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have ha := (hn i hi).1
  have qi := hq i hi
  rw [hm i hi]
  have b := high_charge (by positivity) (controlled hh (hn i hi).2)
  have t := mul_le_mul_of_nonneg_right (cap i hi).1
    (charge_nonneg (show 0 ≤ 1 + exp (8*h)*n i by positivity))
  linarith only [t,mul_le_mul_of_nonneg_left b (mul_nonneg he qi.le),(cap i hi).2]

private theorem low_single (cap : ∀ i ∈ D, P.capped q 2 i)
    (hm : ∀ i ∈ D, m i = 0) : P.singles D m ≤ 4*(∑ i ∈ D, q i) := by
  rw [Price.singles,mul_sum]
  refine sum_le_sum fun i hi => ?_
  simp [hm i hi,charge]
  linarith only [(cap i hi).1,(cap i hi).2]

private theorem high_pair (up : ∀ i ∈ S, ∀ j ∈ S, P.between H F q i j)
    (hn : ∀ i ∈ S, 0 ≤ n i) (hm : ∀ i ∈ S, m i = 1+exp (8*h)*n i) :
    P.pairs S S m ≤ 4*exp (8*h)^2*edges H q S S n := by
  rw [Price.pairs,edges,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [hm i hi,hm j hj,add_sub_cancel_left,add_sub_cancel_left]
  have ni := hn i hi
  have nj := hn j hj
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (up i hi j hj).2 (by positivity)) (by positivity)).trans (le_of_eq ?_)
  split <;> ring

private theorem low_pair (hq : ∀ i ∈ D, 0 < q i)
    (up : ∀ i ∈ D, ∀ j ∈ D, P.between H F q i j)
    (hm : ∀ i ∈ D, m i = 0) :
    P.pairs D D m ≤ 4*(∑ i ∈ D, q i)^2 := by
  rw [Price.pairs,sq,← mul_assoc,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun j hj => ?_
  simp only [hm i hi,hm j hj,zero_sub,mul_neg_one,neg_neg]
  have qi := hq i hi
  have qj := hq j hj
  refine (up i hi j hj).2.trans ?_
  split
  · exact le_of_eq (by ring)
  positivity

private theorem mixed (up : ∀ i ∈ S, ∀ j ∈ D, P.between H F q i j ∧ P.between H F q j i)
    (hn : ∀ i ∈ S, 0 ≤ n i) (hm : ∀ i ∈ S, m i = 1+exp (8*h)*n i)
    (hm' : ∀ i ∈ D, m i = 0) :
    P.pairs S D m + P.pairs D S m ≤
      -2*∑ i ∈ S, exp (8*h)*row F q D i*n i := by
  rw [Price.pairs,Price.pairs,sum_comm (s:=D),← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [row,mul_sum,sum_mul,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have b := (up i hi j hj).1.1
  have b' := (up i hi j hj).2.1
  rw [SimpleGraph.adj_comm,mul_comm (q j)] at b'
  rw [hm i hi,hm' j hj]
  have c := mul_nonneg (exp_pos (8*h)).le (hn i hi)
  linarith only [mul_le_mul_of_nonneg_right b c,mul_le_mul_of_nonneg_right b' c]

theorem disjoint_tests (dis : Disjoint S D) (hq : ∀ i ∈ S ∪ D, 0 < q i)
    (hh : 32 ≤ h) (he : 0 ≤ η)
    (cap : ∀ i ∈ S, P.capped q η i) (cap' : ∀ i ∈ D, P.capped q 2 i)
    (up : ∀ i ∈ S ∪ D, ∀ j ∈ S ∪ D, P.between H F q i j)
    (lim : exp (factor r*h) ≤ M) (test : P.tested (S ∪ D) M) :
    Tests H q (linearPrice F q D r η h) S (ceiling r (exp (-16*h)))
      (budget η (∑ i ∈ S, q i) (∑ i ∈ D, q i)) (4*exp (8*h)^2) := by
  intro n hn
  let m i := if i ∈ S then 1+exp (8*h)*n i else 0
  have left : ∀ i ∈ S, m i = 1+exp (8*h)*n i := fun i hi => ite_eq_left hi
  have right : ∀ i ∈ D, m i = 0 := fun i hi =>
    ite_eq_right (fun hs => disjoint_left.mp dis hs hi)
  have admissible : ∀ i ∈ S ∪ D, 0 ≤ m i ∧ m i ≤ M := by
    intro i hi
    rcases mem_union.mp hi with hi|hi
    · rw [left i hi]
      have := (hn i hi).1
      exact ⟨by positivity,(controlled hh (hn i hi).2).trans lim⟩
    rw [right i hi]
    exact ⟨le_rfl,(exp_pos _).le.trans lim⟩
  have dual := test _ (Subset.refl _) m admissible
  rw [Price.split P dis] at dual
  have ns := fun i hi => (hn i hi).1
  have hs := high_single (fun i hi => hq i (mem_union_left D hi)) hh he cap hn left
  have hd := low_single cap' right
  have es := high_pair (fun i hi j hj => up i (mem_union_left D hi) j (mem_union_left D hj)) ns left
  have ed := low_pair (fun i hi => hq i (mem_union_right S hi))
    (fun i hi j hj => up i (mem_union_right S hi) j (mem_union_right S hj)) right
  have em := mixed (F:=F) (q:=q) (P:=P) (S:=S) (D:=D)
    (fun i hi j hj => ⟨up i (mem_union_left D hi) j (mem_union_right S hj),
      up j (mem_union_right S hj) i (mem_union_left D hi)⟩) ns left right
  have en : 0 ≤ edges H q S S n := by
    refine sum_nonneg fun i hi => sum_nonneg fun j hj => ?_
    have qi := hq i (mem_union_left D hi)
    have qj := hq j (mem_union_left D hj)
    have ni := ns i hi
    have nj := ns j hj
    split
    · positivity
    exact le_rfl
  simp only [linearPrice,mul_sub,sub_mul,sum_sub_distrib,budget]
  linarith only [dual,hs,hd,es,ed,em,mul_nonneg (sq_nonneg (exp (8*h))) en]

end Sparse

end
end CliqueFreePacking.Drift

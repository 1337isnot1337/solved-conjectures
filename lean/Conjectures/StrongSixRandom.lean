import Conjectures.StrongSixCarry
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-!
# Choosing the table for the strong six-cycle construction

Translate the free auxiliary entries by representatives of the image
of the tail projection. For the simultaneous bounds, sum exponential
moments over the finite space of all tables with a separate row choice
at each parameter.
-/

namespace StrongSixShift
open Finset Matrix Real
open scoped Classical
noncomputable section

variable {H K U F : Type} {A b h p : ℕ}

section Tail

variable [Field F] [Fintype U]

/-- The contribution of an auxiliary row to the projection. -/
def tailMap (L : Matrix K (Blocks H h ⊕ U) F) (x : U → F) (k : K) :=
  ∑ u, L k (.inr u) * x u

def tailImage [Fintype F] (L : Matrix K (Blocks H h ⊕ U) F) :=
  univ.image (tailMap L)

variable [Fintype H]

private theorem translate (L : Matrix K (Blocks H h ⊕ U) F)
    (z : H → Fin A) (q : RowChoice H U F b h) (x : U → F) :
    L *ᵥ slopeRow z (q.1,q.2 + x) = L *ᵥ slopeRow z q + tailMap L x := by
  funext k
  simp only [mulVec,dotProduct,Fintype.sum_sum_type,slopeRow,slopeTable,Sum.elim_inl,
    Sum.elim_inr,Pi.add_apply,mul_add,sum_add_distrib,tailMap,add_assoc]

/-- For a fixed parameter the fraction hitting any target is at most
the reciprocal of the cardinality of the image of the auxiliary map. -/
theorem tail_probability [Fintype F] [DecidableEq H]
    (L : Matrix K (Blocks H h ⊕ U) F) (z : H → Fin A) (w : K → F) (b : ℕ) :
    (univ.filter fun q : RowChoice H U F b h => L *ᵥ slopeRow z q = w).card *
      (tailImage L).card ≤ Fintype.card (RowChoice H U F b h) := by
  let G := univ.filter fun q : RowChoice H U F b h => L *ᵥ slopeRow z q = w
  have rep (y : K → F) : ∃ x, y ∈ tailImage L → tailMap L x = y := by
    by_cases hy : y ∈ tailImage L
    · obtain ⟨x,_,he⟩ := mem_image.mp hy
      exact ⟨x,fun _ => he⟩
    exact ⟨0,fun h => (hy h).elim⟩
  choose x hx using rep
  let f (a : RowChoice H U F b h × (K → F)) : RowChoice H U F b h :=
    (a.1.1,a.1.2 + x a.2)
  have value (a) (ha : a ∈ G ×ˢ tailImage L) : L *ᵥ slopeRow z (f a) = w + a.2 := by
    obtain ⟨hq,hy⟩ := mem_product.mp ha
    exact (translate L z a.1 (x a.2)).trans (congrArg₂ (· + ·) (mem_filter.mp hq).2 (hx _ hy))
  rw [← card_product,← card_univ]
  apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
  rintro ⟨q,y⟩ hq ⟨r,t⟩ hr he
  have eq := value _ hq
  rw [he,value _ hr] at eq
  have hty : t = y := add_left_cancel eq
  subst t
  have heq : (q.1,q.2 + x y) = (r.1,r.2 + x y) := he
  obtain ⟨hq1,hq2⟩ := Prod.mk.inj heq
  exact Prod.ext (Prod.ext hq1 (add_right_cancel hq2)) rfl

end Tail

section Tables
variable {Z X T : Type} [Fintype X] [Fintype Z] [DecidableEq Z]

private theorem exp_cost (E : X → Prop) {θ : ℝ}
    (small : 4*((univ.filter E).card : ℝ) ≤ Fintype.card X * θ) :
    ∑ x, exp (if E x then 1 else 0) ≤ Fintype.card X * exp (θ/2) := by
  have he : exp 1 ≤ 3 := by
    have h : exp (1/8) ≤ 1 / (1 - 1/8) :=
      exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    calc
      exp 1 = exp (1/8)^8 := by rw [← exp_nat_mul]; norm_num
      _ ≤ (1 / (1 - 1/8))^8 := pow_le_pow_left₀ (exp_pos _).le h _
      _ ≤ 3 := by norm_num
  calc
    _ ≤ ∑ x : X, (1 + if E x then (2 : ℝ) else 0) := sum_le_sum fun x _ => by
      split
      · linarith
      · simp
    _ = Fintype.card X + ((univ.filter E).card : ℝ)*2 := by
      rw [sum_add_distrib,← sum_filter]
      simp
    _ ≤ Fintype.card X * (θ/2 + 1) := by linarith
    _ ≤ Fintype.card X * exp (θ/2) :=
      mul_le_mul_of_nonneg_left (add_one_le_exp _) (Nat.cast_nonneg _)

/-- Number of parameters for which a table passes a specified test. -/
def hits (E : Z → X → Prop) (q : Z → X) :=
  (univ.filter fun z => E z (q z)).card

private theorem exp_hits (E : Z → X → Prop) {θ : ℝ}
    (small : ∀ z, 4*((univ.filter (E z)).card : ℝ) ≤ Fintype.card X * θ) :
    ∑ q, exp (hits E q) ≤ Fintype.card (Z → X) * exp (Fintype.card Z * θ / 2) := by
  let g (z : Z) (x : X) := exp (if E z x then 1 else 0)
  have law (q : Z → X) : exp (hits E q) = ∏ z, g z (q z) := by
    unfold g
    rw [← exp_sum]
    simp [hits,sum_boole]
  simp_rw [law]
  rw [← Fintype.prod_sum g]
  calc
    _ ≤ ∏ _z : Z, (Fintype.card X * exp (θ/2)) := by
      apply prod_le_prod₀
      · exact fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le
      · exact fun z _ => exp_cost (E z) (small z)
    _ = _ := by
      rw [prod_const,card_univ,mul_pow,Fintype.card_fun,Nat.cast_pow,← exp_nat_mul,mul_div_assoc]

private theorem exp_budget (E : Z → X → Prop) {θ : ℝ} {n : ℕ}
    (small : ∀ z, 4*((univ.filter (E z)).card : ℝ) ≤ Fintype.card X * θ)
    (many : (n : ℝ) ≤ exp (Fintype.card Z * θ / 2)) :
    (n : ℝ) * ∑ q, exp (hits E q - Fintype.card Z * θ) ≤ Fintype.card (Z → X) := by
  simp_rw [exp_sub,div_eq_mul_inv]
  rw [← sum_mul,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  refine (mul_le_mul many (exp_hits E small) (sum_nonneg fun _ _ => (exp_pos _).le)
    (exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,← exp_add,add_halves]

/-- Simultaneous selection for a finite collection of tests on the rows
of a table. Each test may have its own frequency threshold. -/
theorem simultaneous [Nonempty X] (S : Finset T) (E : T → Z → X → Prop) (θ : T → ℝ)
    (small : ∀ t ∈ S, ∀ z, 4*((univ.filter (E t z)).card : ℝ) ≤ Fintype.card X * θ t)
    (many : ∀ t ∈ S, (S.card : ℝ) ≤ exp (Fintype.card Z * θ t / 2)) :
    ∃ q : Z → X, ∀ t ∈ S, (hits (E t) q : ℝ) ≤ Fintype.card Z * θ t := by
  by_contra! bad
  let cost (q : Z → X) (t : T) := exp (hits (E t) q - Fintype.card Z * θ t)
  have over (q) : 1 < ∑ t ∈ S, cost q t := by
    obtain ⟨t,ht,h⟩ := bad q
    refine lt_of_lt_of_le ?_ (single_le_sum (f := cost q) (fun u _ => (exp_pos _).le) ht)
    exact one_lt_exp_iff.mpr (sub_pos.mpr h)
  have hs : (0:ℝ) < S.card := by
    obtain ⟨t,ht,_⟩ := bad (Classical.arbitrary (Z → X))
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨_,ht⟩)
  have lower : (Fintype.card (Z → X) : ℝ) < ∑ q, ∑ t ∈ S, cost q t := by
    simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one] using
      sum_lt_sum_of_nonempty univ_nonempty (fun q _ => over q)
  apply (mul_lt_mul_of_pos_left lower hs).not_ge
  rw [sum_comm,mul_sum]
  calc
    _ ≤ ∑ _t ∈ S, (Fintype.card (Z → X) : ℝ) :=
      sum_le_sum fun t ht => exp_budget _ (small t ht) (many t ht)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

end Tables

private theorem scale_count {x d m q : ℕ} {a θ : ℝ} (ha : 0 ≤ a)
    (hd : 0 < d) (h : x*d ≤ m*q) (hθ : a*m ≤ d*θ) :
    a*x ≤ q*θ := by
  have h' : (x : ℝ)*d ≤ (m : ℝ)*q := by exact_mod_cast h
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < d from Nat.cast_pos.mpr hd)
  calc
    a*x*d = a*((x : ℝ)*d) := mul_assoc _ _ _
    _ ≤ a*((m : ℝ)*q) := mul_le_mul_of_nonneg_left h' ha
    _ = (q : ℝ)*(a*m) := by ring
    _ ≤ (q : ℝ)*(d*θ) := mul_le_mul_of_nonneg_left hθ (Nat.cast_nonneg _)
    _ = (q*θ)*d := by ring

variable [Field F] [Fintype U] [Fintype F]

def zeroTail (L : Matrix K (Blocks H h ⊕ U) F) : Prop := ∀ k u, L k (.inr u) = 0

theorem tailImage_large {L : Matrix K (Blocks H h ⊕ U) F} (hl : ¬ zeroTail L) :
    Fintype.card F ≤ (tailImage L).card := by
  unfold zeroTail at hl
  push Not at hl
  obtain ⟨k,u,hu⟩ := hl
  let v (t : F) (y : U) := if y = u then t else 0
  have eval (t : F) : tailMap L (v t) k = L k (.inr u)*t := by
    simp [tailMap,v,mul_ite]
  rw [← card_univ]
  refine card_le_card_of_injOn (fun t => tailMap L (v t))
    (fun t _ => mem_image.mpr ⟨_,mem_univ _,rfl⟩) ?_
  intro t _ t' _ eq
  have he := congrFun eq k
  dsimp only at he
  rw [eval,eval] at he
  exact mul_left_cancel₀ hu he

/-- A rank-j auxiliary map has image of size p^j over a field of order p,
giving the threshold p^(-j/2). The threshold for rank zero is ρ. -/
def rate (ρ : ℝ) (L : Matrix K (Blocks H h ⊕ U) F) :=
  if zeroTail L then ρ else 1 / Real.sqrt (tailImage L).card

private theorem rate_aux {L : Matrix K (Blocks H h ⊕ U) F} (hl : ¬ zeroTail L)
    (hf : 16 ≤ Fintype.card F) (ρ : ℝ) :
    4 ≤ ((tailImage L).card : ℝ) * rate ρ L := by
  have hi : (16:ℝ) ≤ (tailImage L).card := by exact_mod_cast hf.trans (tailImage_large hl)
  have hr : 4 ≤ Real.sqrt (tailImage L).card :=
    Real.le_sqrt_of_sq_le (by rw [show (4:ℝ)^2 = 16 by norm_num]; exact hi)
  rw [rate,ite_eq_right hl,← mul_div_assoc,mul_one,le_div_iff₀ (by linarith)]
  exact (mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt (Nat.cast_nonneg _))

attribute [-instance] Fintype.decidablePiFintype in
set_option maxHeartbeats 500000 in
/-- One table works for every nonzero projection and target. The
uniform size assumption uses the number of possible tests and the
smallest threshold from the two cases of the projection estimate. -/
theorem choose_table (K H U F : Type) [Field F] [Fintype F] [CharP F p]
    [Fintype K] [Fintype H] [DecidableEq H] [Nonempty H] [Fintype U]
    (hf : 16 ≤ Fintype.card F) (ρ : ℝ) (hA : 0 < A) (ha : A ≤ p)
    (hb : 0 < b) (hbp : b ≤ p) (hh : 0 < h)
    (hcoord : 2 ≤ A*ρ) (hcarry : 4 ≤ b*ρ)
    (fit : ∀ z : H → Fin A, ∀ j, 0 ≤ encoded (coordinates z) j ∧
      encoded (coordinates z) j < (b : ℤ)^blockLength h j)
    (size : (Fintype.card F : ℝ) ^
        (Fintype.card K * Fintype.card (Blocks H h ⊕ U) + Fintype.card K) ≤
      exp ((Fintype.card (H → Fin A) : ℝ) *
        min ρ (1 / Real.sqrt ((Fintype.card F : ℝ)^Fintype.card K)) / 2)) :
    ∃ (c : Carries H A b h) (aux : (H → Fin A) → U → F),
      ∀ L : Matrix K (Blocks H h ⊕ U) F, L ≠ 0 → ∀ w : K → F,
        ((univ.filter fun z => L *ᵥ slopeTable c aux z = w).card : ℝ) ≤
          Fintype.card (H → Fin A) * rate ρ L := by
  let T := Matrix K (Blocks H h ⊕ U) F × (K → F)
  let S := (univ : Finset T).filter fun t =>
    t.1 ≠ 0 ∧ ¬(zeroTail t.1 ∧ KillsCarries b t.1)
  let E (t : T) (z : H → Fin A) (q : RowChoice H U F b h) := t.1 *ᵥ slopeRow z q = t.2
  let θ (t : T) := rate ρ t.1
  have small (t) (ht : t ∈ S) (z) :
      4*((univ.filter (E t z)).card : ℝ) ≤ Fintype.card (RowChoice H U F b h) * θ t := by
    by_cases hl : zeroTail t.1
    · have hn : ¬ KillsCarries b t.1 := fun hk => (mem_filter.mp ht).2.2 ⟨hl,hk⟩
      have hprob := carry_probability hbp t.1 hn z t.2
      apply scale_count (m := 1) (by norm_num) hb (by rw [one_mul]; exact hprob)
      simpa only [θ,rate,ite_eq_left hl,Nat.cast_one,mul_one] using hcarry
    have hpos : 0 < (tailImage t.1).card := (by omega : 0 < Fintype.card F).trans_le
      (tailImage_large hl)
    apply scale_count (m := 1) (by norm_num) hpos
      (by rw [one_mul]; exact tail_probability t.1 z t.2 b)
    simpa only [Nat.cast_one,mul_one] using rate_aux hl hf ρ
  have tests : (S.card : ℝ) ≤ (Fintype.card F : ℝ) ^
      (Fintype.card K * Fintype.card (Blocks H h ⊕ U) + Fintype.card K) := by
    apply (Nat.cast_le.mpr S.card_le_univ).trans_eq
    change (Fintype.card ((K → (Blocks H h ⊕ U) → F) × (K → F)) : ℝ) = _
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_fun,
      ← pow_mul,mul_comm (Fintype.card (Blocks H h ⊕ U)),← pow_add,Nat.cast_pow]
  have many (t) (_ : t ∈ S) :
      (S.card : ℝ) ≤ exp (Fintype.card (H → Fin A) * θ t / 2) := by
    refine tests.trans (size.trans (exp_le_exp.mpr ?_))
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    unfold θ rate
    split
    · exact min_le_left _ _
    · next hn =>
      have hp : (0:ℝ) < (tailImage t.1).card :=
        Nat.cast_pos.mpr ((by omega : 0 < Fintype.card F).trans_le (tailImage_large hn))
      have le := (tailImage t.1).card_le_univ
      rw [Fintype.card_fun] at le
      refine (min_le_right _ _).trans (one_div_le_one_div_of_le (Real.sqrt_pos_of_pos hp)
        (Real.sqrt_le_sqrt ?_))
      exact_mod_cast le
  let : Nonempty (RowChoice H U F b h) := ⟨(fun _ _ => ⟨0,hb⟩,fun _ => 0)⟩
  obtain ⟨q,hq⟩ := simultaneous S E θ small many
  let c := fun z => (q z).1
  let aux := fun z => (q z).2
  refine ⟨c,aux,?_⟩
  intro L hL w
  by_cases det : zeroTail L ∧ KillsCarries b L
  · have hfix := fixed_projection c aux hb hh ha fit L hL det.1 det.2 w
    have bound := scale_count (a := 1) (θ := ρ) (by norm_num) hA hfix (by simpa using hcoord)
    simpa only [rate,ite_eq_left det.1,one_mul] using bound
  exact hq (L,w) (mem_filter.mpr ⟨mem_univ _,hL,det⟩)

end
end StrongSixShift

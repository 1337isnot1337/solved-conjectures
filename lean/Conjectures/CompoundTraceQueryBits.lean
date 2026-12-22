import Conjectures.CompoundTraceMain
import Mathlib.Data.Rat.Lemmas

namespace CompoundTrace
open Finset
noncomputable section

variable {I : Type} [DecidableEq I] [Fintype I] {Q : I → I → ℚ} {b t : ℕ}

omit [DecidableEq I] in
private theorem digit_le (Q : I → I → ℚ) (i j : I) :
    max (Q i j).num.natAbs.size (Q i j).den.size ≤ digits Q :=
  le_trans (le_sup (f:=fun j => max (Q i j).num.natAbs.size (Q i j).den.size) (mem_univ j))
    (le_sup (f:=fun i => univ.sup fun j => max (Q i j).num.natAbs.size (Q i j).den.size) (mem_univ i))

/-- The numerator and denominator may first be bounded before cancellation. -/
private def Encoded (x : ℚ) (b : ℕ) : Prop :=
  ∃ u v : ℕ, 0 < v ∧ u ≤ 2 ^ b ∧ v ≤ 2 ^ b ∧ x = (u : ℚ) / v

private theorem Encoded.size {x : ℚ} (h : Encoded x b) :
    max x.num.natAbs.size x.den.size ≤ b+1 := by
  obtain ⟨u,v,hv,hu,hv',he⟩ := h
  rw [Rat.natCast_div_eq_divInt] at he
  obtain ⟨c,hc,hd⟩ := Rat.num_den_mk (by positivity : (v:ℤ) ≠ 0) he
  have hn := congrArg Int.natAbs hc
  have hm := congrArg Int.natAbs hd
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at hn hm
  have hp : 0 < c.natAbs := Nat.pos_of_ne_zero (by intro hz; rw [hz,zero_mul] at hm; omega)
  have h1 := (Nat.le_mul_of_pos_left x.num.natAbs hp).trans (hn.ge.trans hu)
  have h2 := (Nat.le_mul_of_pos_left x.den hp).trans (hm.ge.trans hv')
  rw [← Nat.size_pow]
  exact max_le (Nat.size_le_size h1) (Nat.size_le_size h2)

private theorem Encoded.mul {x y : ℚ} {m : ℕ} (h : Encoded x b) (g : Encoded y m) :
    Encoded (x*y) (b+m) := by
  obtain ⟨u,v,hv,hu,hv',rfl⟩ := h
  obtain ⟨a,c,hc,ha,hc',rfl⟩ := g
  refine ⟨u*a,v*c,mul_pos hv hc,?_,?_,?_⟩
  · rw [pow_add]; exact Nat.mul_le_mul hu ha
  · rw [pow_add]; exact Nat.mul_le_mul hv' hc'
  · simp only [Nat.cast_mul,div_mul_div_comm]

private theorem Encoded.add_one {x : ℚ} (h : Encoded x b) : Encoded (x+1) (b+1) := by
  obtain ⟨u,v,hv,hu,hv',rfl⟩ := h
  refine ⟨u+v,v,hv,?_,?_,?_⟩
  · rw [pow_succ]; omega
  · rw [pow_succ]; omega
  · rw [Nat.cast_add,add_div,div_self (by positivity : (v:ℚ) ≠ 0)]

private theorem scalar_bits {n : ℕ} (ht : 0 < t) (a : Grid n b t) :
    Encoded (scalar n b t a) (3 * steps n b t * (t+1).size) := by
  have he : 1 + 1 / (t:ℚ) = ((t+1:ℕ):ℚ) / t := by
    rw [Nat.cast_add,Nat.cast_one,add_div,div_self (by positivity : (t:ℚ) ≠ 0)]
  have bound (u v : ℕ) (hu : u ≤ t+1) (hv : v ≤ t+1) :
      u ^ a.val * v ^ steps n b t ≤ 2 ^ (3 * steps n b t * (t+1).size) := by
    have h := (Nat.lt_size_self (t+1)).le
    calc
      _ ≤ (2 ^ (t+1).size) ^ a.val * (2 ^ (t+1).size) ^ steps n b t :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (hu.trans h) _) (Nat.pow_le_pow_left (hv.trans h) _)
      _ ≤ _ := by
        rw [← pow_add, ← pow_mul, mul_comm (3 * steps n b t)]
        exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by have := a.isLt; omega))
  refine ⟨(t+1)^a.val * t^steps n b t,t^a.val * (t+1)^steps n b t,by positivity,
    bound _ _ le_rfl (Nat.le_succ _),bound _ _ (Nat.le_succ _) le_rfl,?_⟩
  rw [scalar,he,div_pow,div_pow,div_div_div_eq]
  simp only [Nat.cast_mul,Nat.cast_pow]

omit [DecidableEq I] in
private theorem closing_wire (D : Network I) (i j : D.V) :
    closed D i j = D.entry i j ∨ closed D i j = D.entry i j + 1 := by
  unfold closed
  by_cases h : ∃ k, (i,j) = (D.first k,D.last k)
  · obtain ⟨k,hk⟩ := h
    right
    rw [sum_eq_single k,ite_eq_left hk]
    · intro l _ hl
      exact ite_eq_right (fun he => hl (D.first.injective (congrArg Prod.fst (he.symm.trans hk))))
    · simp
  left
  push Not at h
  simp [h]

/-- The binary length of each reduced numerator and denominator in a permanent
query. The grid point uses at most three times the half-width in powers of
t and t+1. Closing the chain adds at most one to an entry. -/
theorem query_digits (hQ : ∀ i j, 0 ≤ Q i j) (ht : 0 < t)
    (a : Tests I (digits Q) t) :
    digits (closed (query Q (digits Q) t a)) ≤
      digits Q + 3 * steps (Fintype.card I) (digits Q) t * (t+1).size + 2 := by
  let D := query Q (digits Q) t a
  let B := digits Q + 3 * steps (Fintype.card I) (digits Q) t * (t+1).size
  have hs : Sized (lift (input Q (digits Q) t a)) (lift D.entry) :=
    (assemble (input Q (digits Q) t a) ht).2.1
  have hentry (i j : D.V) : Encoded (D.entry i j) B := by
    have hp : 1 ≤ 2 ^ B := Nat.succ_le_of_lt (by positivity : (0:ℕ) < 2 ^ B)
    rcases hs i j with hz | ho | ⟨k,l,he⟩
    · have hz' : D.entry i j = 0 := by exact_mod_cast (show (D.entry i j:ℝ) = 0 from hz)
      exact ⟨0,1,by decide, Nat.zero_le _,hp,by simp [hz']⟩
    · have ho' : D.entry i j = 1 := by exact_mod_cast (show (D.entry i j:ℝ) = 1 from ho)
      exact ⟨1,1,by decide,hp,hp,by simp [ho']⟩
    have he' : D.entry i j = input Q (digits Q) t a k l :=
      by exact_mod_cast (show (D.entry i j:ℝ) = (input Q (digits Q) t a k l:ℝ) from he)
    have hx : Encoded (Q k l) (digits Q) := by
      have hsize := digit_le Q k l
      refine ⟨(Q k l).num.natAbs,(Q k l).den,(Q k l).den_pos,
        (Nat.size_le.mp ((le_max_left _ _).trans hsize)).le,
        (Nat.size_le.mp ((le_max_right _ _).trans hsize)).le,?_⟩
      have hnum : ((Q k l).num.natAbs : ℚ) = ((Q k l).num : ℚ) := by
        rw [← Int.cast_natCast,Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (hQ k l))]
      rw [hnum,Rat.num_div_den]
    rw [he',input,mul_comm]
    exact hx.mul (scalar_bits ht a)
  refine Finset.sup_le fun i _ => Finset.sup_le fun j _ => ?_
  change max (closed D i j).num.natAbs.size (closed D i j).den.size ≤ B + 2
  rcases closing_wire D i j with h|h
  · rw [h]
    exact (hentry i j).size.trans (Nat.le_succ _)
  rw [h]
  exact (hentry i j).add_one.size

theorem request_digits (hQ : ∀ i j, 0 ≤ Q i j) (ε : ℚ) (a : Schedule Q ε) :
    let n := Fintype.card I
    let t := duration n ε
    digits (closed (request Q ε a)) ≤ digits Q + 3 * steps n (digits Q) t * (t+1).size + 2 :=
  query_digits hQ (duration_pos _ _) a

end
end CompoundTrace

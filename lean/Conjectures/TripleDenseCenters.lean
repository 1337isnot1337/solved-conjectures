import Conjectures.TripleDenseCount
import Conjectures.TripleDenseBall
import Mathlib.Data.Nat.Choose.Bounds

open Finset

namespace PackingBoundedCodegree
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Explicit room for the count, the separated placement and the switch. -/
structure DenseRoom (n D d t r : ℕ) : Prop where
  hr : 0 < r
  triples : t*r^3 ≤ n
  many : 12*d*n ≤ r*(n-D)
  balls : r*(1+d+d*d) < n
  slack : 2*(r+2) < n-D

theorem DenseRoom.few {n D d t r : ℕ} (w : DenseRoom n D d t r)
    (F : SimpleGraph V) [DecidableRel F.Adj] (hn : Fintype.card V = n)
    (hc : TripleCodegreeLE F t) (S : Finset V)
    (high : ∀ x ∈ S, (n-D)/4 < d*F.degree x) : S.card < r := by
  by_contra h
  obtain ⟨C,sub,size⟩ := exists_subset_card_eq (not_lt.mp h)
  have up : ∑ x ∈ C, F.degree x ≤ 3*n := by
    apply (triple_sum_degree F hc C).trans
    rw [hn,size]
    have z := (Nat.mul_le_mul_left t (Nat.choose_le_pow r 3)).trans w.triples
    omega
  have sum : r*(n-D+1) ≤ 4*d*∑ x ∈ C, F.degree x := by
    rw [← size,mul_sum,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x hx
    have l := high x (sub hx)
    rw [mul_assoc]
    omega
  have bad : r*(n-D+1) ≤ r*(n-D) := by
    apply sum.trans
    apply (Nat.mul_le_mul_left (4*d) up).trans
    rw [show 4*d*(3*n) = 12*d*n by ring]
    exact w.many
  rw [mul_add,mul_one] at bad
  have := w.hr
  omega

theorem DenseRoom.packs {D d t r : ℕ} (w : DenseRoom (Fintype.card V) D d t r)
    (F H : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel H.Adj] (hd : 1 ≤ d)
    (hf : ∀ x, F.degree x ≤ D) (hh : ∀ x, H.degree x ≤ d)
    (hc : TripleCodegreeLE F t) : Packs F H := by
  let A := (Fintype.card V-D)/4
  let S := univ.filter (fun x => A < d*F.degree x)
  have count : S.card < r := w.few F rfl hc S (fun _ hx => (mem_filter.mp hx).2)
  obtain ⟨σ,sep⟩ := separated_exists H hh S
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ count.le) w.balls)
  apply packs_of_fixed F H S σ d A D hd hh
  · exact fun x hx y hy e => (sep x hx y hy e.ne).1
  · exact fun x hx => le_of_not_gt (fun z => hx (mem_filter.mpr ⟨mem_univ _,z⟩))
  · exact fun x _ => sep.load F hf x
  have := w.slack
  unfold A
  omega
end
end PackingBoundedCodegree

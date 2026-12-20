import Conjectures.UlamOddHighKernel
import Conjectures.UlamOddHighKernelLoss
import Conjectures.UlamOddHighSetup

/-! Retain a sunflower of heavy d-sets. The residual link at each petal has two simultaneous lower bounds, one for matching and one for alignment. -/

namespace Ulam.Odd.High
open Finset Filter
open scoped Classical
noncomputable section

open Ulam.Duo Real
variable {n m d r j k i h b : ℕ} {A B J : System (Fin n)}
  {S T I U : Finset (Fin n)} {x : Fin n} {t z C N : ℝ}

open Align

structure Stock (d j : ℕ) (t : ℝ) (R : System (Fin n)) : Prop where
  uniform : Uniform (d+1) R
  absolute : (n:ℝ)^d*t^(d+1) ≤ 4*((arity d:ℝ)*height n t)^d*R.card
  relative : (n:ℝ)^d*t^(d+1) ≤ 16*(j:ℝ)^2*R.card

theorem index (s : Level d n t) (a : Uniform (arity d) A) (b : Uniform (arity d) B)
    (pos : 0 < B.card) (same : A.card = B.card) (mass : (n:ℝ)^d*t^(d+1) = B.card)
    (no : ¬ Hit A B h) (low : h ≤ height n t)
    (eq : sizes A (arity d) h = range d) (miss : ∀ i < d, i ∉ sizes B (arity d) h) :
    ∃ j : ℕ, 0 < j ∧ ∃ I : Finset (Fin n), I.card < d ∧ ∃ M : System (Fin n),
      Uniform (d-I.card) M ∧ Matching M ∧ 0 < M.card ∧ M.card ≤ height n t ∧
      (M.card = height n t ∨ j ≤ (d*M.card)^d) ∧
      ∀ T ∈ M, ∀ W : Finset (Fin n), W.card ≤ 2*(arity d*height n t) → Disjoint T W →
        ∃ R ⊆ around (avoid (around B I) W) T, Stock d j t R := by
  obtain ⟨P,p,live,pay⟩ := heavy b pos miss
  have hd := s.hd
  have high : 0 < height n t := by exact_mod_cast s.ph
  obtain ⟨I,len,M,sub,mat,pm,cap,alt⟩ := flower (by omega) p live high
  refine ⟨P.card,live,I,len,M,(fun _ he => p.around I _ (sub he)),mat,pm,cap,alt,?_⟩
  intro T tm W fw sep
  obtain ⟨dis,c⟩ := mem_around.mp (sub tm)
  let S := T ∪ I
  have st : S.card = d := p _ c
  obtain ⟨first,second⟩ := pay S c
  have half := target_left a b same pos no (by simp [eq]) low
    (by simpa using s.target mass) st first fw
  let R := avoid (around B S) W
  refine ⟨R,?_,?_,?_,?_⟩
  · apply avoid_outside sep
    unfold R S
    rw [around_union dis.symm]
  · have u := b.around S
    rw [st,show arity d-d = d+1 by unfold arity; omega] at u
    exact fun _ he => u _ (avoid_sub _ _ he)
  · rw [mass]
    have calcA : B.card ≤ 4*(arity d*height n t)^d*R.card := calc
      _ ≤ 2*(arity d*h)^d*codegree B S := first
      _ ≤ 2*(arity d*height n t)^d*(2*R.card) := by gcongr
      _ = _ := by ring
    exact_mod_cast calcA
  · rw [mass]
    have calcB := second.trans (Nat.mul_le_mul_left _ half)
    have lim : B.card ≤ 16*P.card^2*R.card := calcB.trans_eq (by unfold R; ring)
    exact_mod_cast lim

end
end Ulam.Odd.High

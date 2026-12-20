import Conjectures.UlamManyPad

/-! Successive alignment on the support scale, rounding the common size down before invoking the finite permutation average. -/

namespace Ulam.Many
open Finset Filter
open scoped Classical
noncomputable section

open Function Real Examples
variable {k n m : ℕ} {H : Fin k → System (Fin n)}
  {A B' F : System (Fin n)} {x t z : ℝ}


open Duo
variable {u v r : ℝ} {R Q : System (Fin n)}

def Linked (H : Fin k → System (Fin n)) (F : System (Fin n)) (j : Fin k) :=
  ∃ y, ∃ σ, Carries σ F (link (H j) y)

theorem Linked.mono {j : Fin k} (h : Linked H F j) (sub : Q ⊆ F) : Linked H Q j := by
  obtain ⟨y,σ,ok⟩ := h
  exact ⟨y,σ,fun e he => ok e (sub he)⟩

theorem meet_link (q : Duo.Pairs Q) (r : Duo.Pairs R)
    (small : ((supp Q).card:ℝ) ≤ u) (few : ((supp R).card:ℝ) ≤ u)
    (pos : 0 < u) (many : u^2*v ≤ R.card) :
    ∃ D ⊆ Q, (∃ p, Carries p D R) ∧ Q.card*v ≤ D.card := by
  obtain ⟨D,sub,into,cnt⟩ := close_overlap q r (Nat.le_floor small) (Nat.le_floor few)
  have full : (Q.card:ℝ)*R.card ≤ (D.card:ℝ)*(⌊u⌋₊:ℝ)^2 := by exact_mod_cast cnt
  have cap := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le pos.le) 2
  refine ⟨D,sub,into,(mul_le_mul_iff_left₀ (show 0 < u^2 by positivity)).mp ?_⟩
  linarith only [full,mul_le_mul_of_nonneg_left many (Nat.cast_nonneg (α:=ℝ) Q.card),
    mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg (α:=ℝ) D.card)]

theorem restrict_links (q : Duo.Pairs Q) (small : ((supp Q).card:ℝ) ≤ u)
    (pos : 0 < u) (pv : 0 ≤ v) (S : Finset (Fin k))
    (targets : ∀ j ∈ S, ∃ y, ∃ R ⊆ link (H j) y, Duo.Pairs R ∧
      ((supp R).card:ℝ) ≤ u ∧ u^2*v ≤ R.card) :
    ∃ F ⊆ Q, (∀ j ∈ S, Linked H F j) ∧ Q.card*v^S.card ≤ F.card := by
  induction S using Finset.induction_on with
  | empty => exact ⟨Q,Subset.rfl,by simp,by simp⟩
  | @insert i S free ih =>
    obtain ⟨F,fs,all,cnt⟩ := ih (fun j hj => targets _ (mem_insert_of_mem hj))
    obtain ⟨y,R,sub,r,few,many⟩ := targets _ (mem_insert_self i S)
    have inc : supp F ⊆ supp Q := by
      intro x hx
      obtain ⟨e,he,xe⟩ := mem_biUnion.mp hx
      exact cover (fs he) xe
    have size := (Nat.cast_le.mpr (card_le_card inc)).trans small
    obtain ⟨D,ds,⟨p,ok⟩,large⟩ := meet_link (fun _ he => q _ (fs he)) r size few pos many
    refine ⟨D,ds.trans fs,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | old
      · exact ⟨y,p,fun e he => sub (ok e he)⟩
      exact (all j old).mono ds
    rw [card_insert_of_notMem free,pow_succ,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right cnt pv).trans large

end
end Ulam.Many

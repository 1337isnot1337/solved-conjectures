import Conjectures.GrekosGrowthQuotient

/-! Label each occurrence, even if two of the terms in the sum are
equal. If every row has an unused position, these positions give a
place forbidden to every labelled occurrence. -/

namespace GrekosOrderGrowth.RowDevice
open Finset
noncomputable section

variable {I : Type} {a : Scheme I} {F m H R r : ℕ}
    {L : List (Choice a)} {P : Set ℕ}

abbrev Position (a : Scheme I) := (i : I) × Fin (a.len i)

def Label (a : Scheme I) (F : ℕ) (L : List (Choice a)) (m H x : ℕ) :
    Option (Position a) → Prop
  | none => x < H
  | some j => Matches a F L m H x j.1 j.2

private theorem labelled {x : ℕ} (h : x < H ∨ x ∈ tail a P F L m H R) :
    ∃ j, Label a F L m H x j := by
  rcases h with hx|⟨_,_,hx|⟨i,j,hx⟩⟩
  · exact ⟨none,hx⟩
  · exact ⟨none,hx⟩
  exact ⟨some ⟨i,j⟩,hx⟩

theorem force (hf : r+2 ≤ F) (hh : 0 < H) (all : ∀ u, u ∈ L)
    (x : Fin r → ℕ) (hx : ∀ t, x t < H ∨ x t ∈ tail a P F L m H R)
    (sum : ∑ t, x t = target H F L.length) :
    ∃ i, ∃ f : Fin (a.len i) ↪ Fin r, ∀ j, x (f j) ≡ a.value i j [MOD m] := by
  classical
  choose tag ok using fun t => labelled (hx t)
  have full : ∃ i, ∀ j, ∃ t, tag t = some ⟨i,j⟩ := by
    by_contra! no
    choose u hu using no
    obtain ⟨A,B,e⟩ := List.mem_iff_append.mp (all u)
    have hF : 0 < F := by omega
    have hd : A.length < L.length := by rw [e,List.length_append,List.length_cons]; omega
    refine obstruction hf hh hd x sum fun t => ?_
    have ht := ok t
    cases he : tag t with
    | none =>
      rw [he] at ht
      have hb : H ≤ H*F^A.length := Nat.le_mul_of_pos_right _ (by positivity)
      exact ⟨x t,lt_of_lt_of_le ht hb,Nat.ModEq.rfl⟩
    | some j =>
      obtain ⟨i,j⟩ := j
      rw [he] at ht
      change Matches a F L m H (x t) i j at ht
      exact ht.low e (fun eq => hu i t (by rw [he,eq]))
  obtain ⟨i,hi⟩ := full
  choose f eq using hi
  have inj : Function.Injective f := by
    intro j k he
    have e := (eq j).symm.trans ((congrArg tag he).trans (eq k))
    simpa using e
  refine ⟨i,⟨f,inj⟩,fun j => ?_⟩
  have h := ok (f j)
  rw [eq j] at h
  exact h.1

end
end GrekosOrderGrowth.RowDevice

import Conjectures.CompoundTraceQuery

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}

variable [Fintype I] [Fintype J] [Fintype K]
  {a b : J ↪ I}

variable {k m : Degree I} {b : ℕ}

variable {t : ℕ}

variable {Q : I → I → ℚ}
open Function.Embedding

variable {e : Equiv.Perm I}

def value (Q : I → I → ℚ) (e : Equiv.Perm I) :=
  (univ.filter (fun j => 0 < Q (e j) j)).card

def Optimal (Q : I → I → ℚ) (e : Equiv.Perm I) :=
  admissible (lift Q) e ∧ ∀ f, admissible (lift Q) f → value Q f ≤ value Q e

omit [DecidableEq I] in
theorem value_eq (Q : I → I → ℚ) (e : Equiv.Perm I) :
    value Q e = (supported (lift Q) e).card := by
  simp [value,supported,lift]

theorem attainable (Q : I → I → ℚ) : ∃ e, Optimal Q e := by
  have hn : (univ.filter (admissible (lift Q))).Nonempty :=
    ⟨Equiv.refl I,mem_filter.mpr ⟨mem_univ _,fun _ => .inl rfl⟩⟩
  obtain ⟨e,he,hm⟩ := exists_max_image _ (value Q) hn
  exact ⟨e,(mem_filter.mp he).2,fun f hf => hm f (mem_filter.mpr ⟨mem_univ _,hf⟩)⟩

theorem Optimal.test (h : Optimal Q e) (hp : Positive (lift Q)) (k : Degree I) :
    rho (lift Q) k = 0 ↔ value Q e < k.val := by
  rw [value_eq]
  refine zero hp k h.1 (fun f hf => ?_)
  simpa only [value_eq] using h.2 f hf

def answer (Q : I → I → ℚ) (b t : ℕ) (k : Degree I) (e : Equiv.Perm I)
    (z : Tests I b t → ℚ) : ℚ :=
  if k.val = 0 then 1 else if value Q e < k.val then 0 else
    result (Fintype.card I) b t k.val z

omit [DecidableEq I] in
theorem answer_nn (Q : I → I → ℚ) (k : Degree I) (e : Equiv.Perm I) (z : Tests I b t → ℚ) :
    0 ≤ answer Q b t k e z := by
  unfold answer
  split
  · exact zero_le_one
  split
  · exact le_rfl
  exact result_nn _ _ _ _ _

theorem deterministic (h : Optimal Q e) (hp : Positive (lift Q)) (hk : rho (lift Q) k = 0)
    (z : Tests I b t → ℚ) : answer Q b t k e z = 0 := by
  have h0 := (h.test hp k).mp hk
  rw [answer,ite_eq_right (show k.val ≠ 0 by omega),ite_eq_left h0]

end
end CompoundTrace

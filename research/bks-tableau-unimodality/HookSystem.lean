import HookBuild
import HookDepth

/-!
# Existence of the system

If the next form failed regularity, an associated prime would
annihilate the whole degree. The gap bound at that step and the
invariant at the preceding step would give a local regular sequence
strictly longer than the number of forms used.
-/

namespace HookAudit.Forms
open Gaps Formula

variable {ι : Type} [Fintype ι] {w : ι → ℕ} {r k : ℕ}
    {fs : List (Poly ι)} {x : Poly ι}

theorem regular_step (c : Cover w k) (lt : r < k) (used : System w (numbers r) fs)
    (h : Keeps w r fs) (hx : Avoids (pool fs) (space w (r+1)) x) :
    RegularMod (Ideal.ofList fs) x := by
  classical
  by_contra no
  obtain ⟨P,a,m⟩ := obstruction no
  obtain ⟨hp,y,hy⟩ := ann_iff.mp a
  have sub (z) (hz : z ∈ fs) : z ∈ P := by
    exact (hy z).mpr (Ideal.mul_mem_right _ _ (Ideal.subset_span hz))
  obtain ⟨zs,_,all,ok,b⟩ := h P sub
  have lim := length_bound used.free a ok all
  have miss : missing w P (r+1) :=
    hx _ (fun _ hz => mem_pool.mpr (Or.inr hz)) P a m
  have bound := absent_bound w P c lt
  rw [absent_next,ite_eq_left miss] at bound
  have len : fs.length = r := by simpa [numbers] using used.len
  omega

theorem build (c : Cover w k) : ∃ fs, System w (numbers k) fs := by
  suffices ∀ r ≤ k, ∃ fs, System w (numbers r) fs ∧ Keeps w r fs by
    obtain ⟨fs,h,_⟩ := this k le_rfl
    exact ⟨fs,h⟩
  intro r
  induction r with
  | zero => exact fun _ => ⟨[],.nil,initial⟩
  | succ r ih =>
    intro lt
    obtain ⟨fs,used,h⟩ := ih (by omega)
    obtain ⟨x,hom,hx⟩ := choose (pool fs) (space w (r+1))
    have eq : numbers (r+1) = numbers r ++ [r+1] := by
      simp [numbers,List.range_succ]
    rw [eq]
    exact ⟨_,.snoc used hom (regular_step c lt used h hx),extend h hx⟩

end HookAudit.Forms

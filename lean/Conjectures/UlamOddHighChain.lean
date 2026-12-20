import Conjectures.UlamOddHighClosure

/-! A generating set of size d has independent positions. Intersecting its one-position deletion closures yields a monotone family of closed sets. -/

namespace Ulam.Odd.High
open Finset Filter
open scoped Classical
noncomputable section

variable {P : Type} [Fintype P] [DecidableEq P] {d : ℕ} {X : Finset ℕ}
  {cl : Finset P → Finset P} {S T I J : Finset P} {x y : P}

structure Basis (d : ℕ) (X : Finset ℕ) (cl : Finset P → Finset P) (S : Finset P)
    : Prop extends Rules d X cl where
  gen : cl S = univ
  card : S.card = d

theorem Rules.basis (h : Rules d X cl) : ∃ S, Basis d X cl S := by
  obtain ⟨S,full,lim⟩ := h.generator ∅
  have lo := h.min S full
  rw [card_empty] at lim
  exact ⟨S,h,full,by omega⟩

theorem Basis.indep (h : Basis d X cl S) (hx : x ∈ S) : x ∉ cl (S.erase x) := by
  intro mem
  have sub : S ⊆ cl (S.erase x) := by
    intro y hy
    by_cases e : y = x
    · exact e ▸ mem
    exact h.extend _ (mem_erase.mpr ⟨e,hy⟩)
  have full := h.mono sub
  rw [h.gen,h.fixed] at full
  have lim := h.min (S.erase x) (Subset.antisymm (subset_univ _) full)
  rw [card_erase_of_mem hx,h.card] at lim
  have pos := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
  rw [h.card] at pos
  omega

def flat (cl : Finset P → Finset P) (S I : Finset P) : Finset P :=
  univ.filter fun y => ∀ x ∈ S, x ∉ I → y ∈ cl (S.erase x)

theorem mem_flat : y ∈ flat cl S I ↔ ∀ x ∈ S, x ∉ I → y ∈ cl (S.erase x) := by
  simp [flat]

theorem Basis.fixed_flat (h : Basis d X cl S) (I : Finset P) :
    cl (flat cl S I) = flat cl S I := by
  refine Subset.antisymm ?_ (h.extend _)
  intro y hy
  refine mem_flat.mpr fun x hx n => ?_
  have sub : flat cl S I ⊆ cl (S.erase x) := fun _ hz => mem_flat.mp hz x hx n
  have a := h.mono sub hy
  rwa [h.fixed] at a

theorem Basis.at_position (h : Basis d X cl S) (hx : x ∈ S) :
    x ∈ flat cl S I ↔ x ∈ I := by
  refine ⟨fun m => Classical.byContradiction fun n => h.indep hx (mem_flat.mp m x hx n),?_⟩
  exact fun a => mem_flat.mpr fun y _ n => h.extend _ (mem_erase.mpr
    ⟨fun e => n (e ▸ a),hx⟩)

end
end Ulam.Odd.High

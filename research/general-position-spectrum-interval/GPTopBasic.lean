import GPTopDefs

/-! # Removing the first vertex of a traceable exterior -/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [DecidableEq V] {U D : Arcs V} {J B S : Finset V}
  {e : V} {r k : V → ℕ} {t : ℕ}

theorem drop_start (ord : PathOrder U B r) (he : e ∈ B) (first : r e = 0) :
    PathOrder U (B.erase e) (fun x => r x - 1) := by
  have pos (x) (hx : x ∈ B.erase e) : 0 < r x := by
    refine Nat.pos_of_ne_zero fun eq => (mem_erase.mp hx).1 ?_
    exact ord.inj x (mem_erase.mp hx).2 e he (eq.trans first.symm)
  have sub := erase_subset e B
  have size := card_erase_add_one he
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    have := ord.lt x (sub hx)
    have := pos x hx
    omega
  · intro i hi
    obtain ⟨x, xb, eq⟩ := ord.onto (i+1) (by omega)
    exact ⟨x, mem_erase.mpr ⟨fun xe => by rw [xe, first] at eq; omega, xb⟩, by omega⟩
  · intro x hx y hy eq
    have := pos x hx
    have := pos y hy
    exact ord.inj x (sub hx) y (sub hy) (by omega)
  · intro x hx y hy eq
    have := pos x hx
    have := pos y hy
    exact ord.next x (sub hx) y (sub hy) (by omega)

variable [Fintype V]

theorem Exterior.mem_compl (ctx : Exterior U t J B) (x : V) : x ∈ B ↔ x ∉ J := by
  rw [ctx.cover]
  simp

theorem Exterior.tail (ctx : Exterior U t J B) (e : V) : B.erase e = univ \ insert e J := by
  ext x
  simp [ctx.mem_compl, not_or]

theorem Exterior.dis (ctx : Exterior U t J B) : Disjoint J B :=
  disjoint_left.mpr fun _ xj xb => (ctx.mem_compl _).mp xb xj

end GPInterval.Rank.Pair.Top

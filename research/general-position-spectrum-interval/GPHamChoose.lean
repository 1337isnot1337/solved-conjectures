import GPTopSelect

/-!
# Retaining the first pivot's arcs

The least pivot cannot send an arc backwards. Thus all sink moves
used to enforce the order preserve the arcs leaving the least pivot.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U D : Arcs V}
    {J B S : Finset V} {e i : V} {r k : V → ℕ} {t : ℕ}

private theorem counts (ctx : Exterior U t J B) (pick : Chosen U t J B e r k D S) :
    t < (S ∩ J).card + (S ∩ B.erase e).card + (if e ∈ S ∩ B then 1 else 0) := by
  have cut : S ∩ B = S \ J := by ext x; simp [ctx.mem_compl]
  have tail : S ∩ B.erase e = (S ∩ B).erase e := by ext x; simp [and_left_comm]
  have part := card_inter_add_card_sdiff S J
  rw [← cut] at part
  rw [tail]
  have := pick.big
  split
  · next sel => have := card_erase_add_one sel; omega
  · next out => rw [erase_eq_of_notMem out]; omega

theorem Chosen.count (pick : Chosen U t J B e r k D S) (ctx : Exterior U t J B) :
    (S ∩ J).card + 1 = t ∨ (S ∩ J).card + 2 = t ∧ e ∈ S := by
  have tr := general_transitive pick.o pick.gen
  have ub : (S ∩ J).card ≤ cap U J := trans_bound pick.o inter_subset_right
    (fun x hx y hy z hz => tr x (mem_inter.mp hx).1 y (mem_inter.mp hy).1 z (mem_inter.mp hz).1)
  have := ctx.cap_eq
  have := pick.small
  have h := counts ctx pick
  split at h
  · next es =>
      by_cases many : (S ∩ J).card + 1 = t
      · exact .inl many
      exact .inr ⟨by omega, (mem_inter.mp es).1⟩
  · exact .inl (by omega)

/-- Force the order while retaining every arc out of the first pivot. -/
theorem choose_first (ctx : Exterior U t J B) (ord : PathOrder U B r)
    (he : e ∈ B) (first : r e = 0) (d : Initial U t J B e r D)
    (least : ∀ x ∈ J, i ≠ x → k i < k x) :
    ∃ E S, Chosen U t J B e r k E S ∧ (∀ v, D i v → E i v) := by
  obtain ⟨s,inj,strict⟩ := refine_blocks k
  let P (E : Arcs V) := Initial U t J B e r E ∧ (∀ v, D i v → E i v)
  obtain ⟨E, ⟨ini, keep⟩, best⟩ := extremal U ctx.sym J s (fun _ _ _ _ eq => inj eq)
    P ⟨D, d, fun _ => id⟩ (fun _ h => h.1.o)
  obtain ⟨S,g,size⟩ := score_max E
  have high : t < S.card := size.symm ▸ lt_of_le_of_ne ini.high (ctx.miss E ini.o).symm
  refine ⟨E,S,⟨ini, g, high, ini.small ctx ord he first g, ?_⟩,keep⟩
  intro x hx y hy lt edge
  have iy : i ≠ y := by
    intro eq
    have xi : i ≠ x := fun h => (ne_of_lt lt) (congrArg k (h.symm.trans eq))
    exact (least x hx xi).not_ge (eq.symm ▸ lt.le)
  obtain ⟨F, fresh, same, sink⟩ := ini.sink ctx he g high hy
  have into (a) (ay : U a y) : F a y := ((fresh.o a y).2.2 ay).resolve_right (sink _)
  have holds (v) (iv : D i v) : F i v := by
    by_cases vy : v = y
    · subst v
      exact into _ ((d.o i y).1 iv)
    exact (same i v iy vy).mp (keep _ iv)
  exact ((ini.o x y).2.2 edge).resolve_right fun back =>
    (strict x y lt).not_ge (best y (mem_inter.mp hy).2 F ⟨fresh, holds⟩ same into x hx back).le

end GPInterval.Rank.Pair.Top

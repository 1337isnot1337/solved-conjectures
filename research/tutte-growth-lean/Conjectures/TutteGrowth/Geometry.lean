import Conjectures.TutteGrowth.Reach

/-!
# Local geometry after a root edge deletion

We keep the degree at the current root as a separate parameter. The regularity
condition concerns only the other vertices within the stated radius. Short detours
around edges are forbidden locally. Deleting a root edge reduces the radius by one
and gives two smaller problems, one at each endpoint.
-/

namespace TutteGrowth

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {E F : Finset (Sym2 V)}
  {v u x : V} {d h L : ℕ}

def nbr (E : Finset (Sym2 V)) (v : V) : Finset V := univ.filter fun u => s(v, u) ∈ E

@[simp] theorem mem_nbr : u ∈ nbr E v ↔ s(v, u) ∈ E := by
  simp [nbr]

theorem nbr_erase : nbr (E.erase s(v, u)) v = (nbr E v).erase u := by
  ext x
  simp only [mem_nbr, mem_erase]
  simp
  grind

theorem nbr_elsewhere (hx : x ≠ v) (hy : x ≠ u) :
    nbr (E.erase s(v, u)) x = nbr E x := by
  ext y
  have h : s(x, y) ≠ s(v, u) := by simp [hx, hy]
  simp [h]

structure Geometry (E : Finset (Sym2 V)) (v : V) (d h L : ℕ) : Prop where
  degree : (nbr E v).card = h
  regular : ∀ x, x ≠ v → Within E L v x → (nbr E x).card = d
  detour : ∀ x, Within E L v x → ∀ y, s(x, y) ∈ E → ¬ Within (E.erase s(x, y)) L x y

namespace Geometry

theorem endpoints (g : Geometry E v d h L) (e : s(v, u) ∈ E) : v ≠ u := by
  rintro rfl
  exact g.detour v .refl v e .refl

theorem after_delete (g : Geometry E v d h L) (e : s(v, u) ∈ E) :
    ¬ Within (E.erase s(v, u)) L v u := g.detour v .refl u e

theorem choose (g : Geometry E v d (h + 1) L) : ∃ u, s(v, u) ∈ E := by
  obtain ⟨u, hu⟩ := card_pos.mp (g.degree ▸ Nat.succ_pos h : 0 < (nbr E v).card)
  exact ⟨u, mem_nbr.mp hu⟩

theorem detour_sub (g : Geometry E v d h (L + 1)) (hf : F ⊆ E) (hx : Within E (L + 1) v x)
    (y : V) (he : s(x, y) ∈ F) : ¬ Within (F.erase s(x, y)) L x y :=
  fun h => g.detour x hx y (hf he) (h.weaken (erase_subset_erase _ hf) (by omega))

theorem stay (g : Geometry E v d (h + 1) (L + 1)) (e : s(v, u) ∈ E) :
    Geometry (E.erase s(v, u)) v d h L := by
  have hf := erase_subset s(v, u) E
  refine ⟨?_, ?_, ?_⟩
  · rw [nbr_erase, card_erase_of_mem (mem_nbr.mpr e), g.degree, Nat.add_sub_cancel]
  · intro x hx hr
    have hxu : x ≠ u := by
      rintro rfl
      exact g.after_delete e (hr.weaken (by rfl) (by omega))
    rw [nbr_elsewhere hx hxu]
    exact g.regular x hx (hr.weaken hf (by omega))
  · exact fun _ hx => g.detour_sub hf (hx.weaken hf (by omega))

theorem move (g : Geometry E v d h (L + 1)) (e : s(v, u) ∈ E) :
    Geometry (E.erase s(v, u)) u d (d - 1) L := by
  have hf := erase_subset s(v, u) E
  have near : ∀ {x}, Within (E.erase s(v, u)) L u x → Within E (L + 1) v x :=
    fun hx => .step e (hx.weaken hf le_rfl)
  refine ⟨?_, ?_, ?_⟩
  · have he : s(u, v) ∈ E := Sym2.eq_swap ▸ e
    rw [Sym2.eq_swap, nbr_erase, card_erase_of_mem (mem_nbr.mpr he)]
    exact congrArg (· - 1) (g.regular u (g.endpoints e).symm (near .refl))
  · intro x hx hr
    have hxv : x ≠ v := by
      rintro rfl
      exact g.after_delete e (hr.symm.weaken (by rfl) (by omega))
    rw [nbr_elsewhere hxv hx]
    exact g.regular x hxv (near hr)
  · exact fun _ hx => g.detour_sub hf (near hx)

end Geometry

end TutteGrowth

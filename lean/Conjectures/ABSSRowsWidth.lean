import Conjectures.ABSSRowsGroups

namespace ABSS.Rows
open ABSS.Part Finset Function Equiv
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G} {e : V → V → ℝ}
    {B d Q p K : ℝ} {b : ℕ} {i z x y t : V} {X Z : Finset V} {g : V → V}

omit [Fintype V] in
theorem layout_exists (budget : Budget B d p K b) (X : Finset V) (lo : p*B/2 ≤ vol X) :
    ∃ f : X → X, Layout f b := by
  have room : 8*(b:ℝ) ≤ Fintype.card X := by
    rw [Fintype.card_coe]
    exact budget.short.trans lo
  have b1 : (1:ℝ) ≤ b := by exact_mod_cast budget.pb
  have n : (b:ℝ) ≤ Fintype.card X := by linarith
  obtain ⟨f,u,w⟩ := grouping (V:=X) budget.pb (by exact_mod_cast n)
  refine ⟨f,?_,u,b1,room⟩
  intro i m
  obtain ⟨x,_,rfl⟩ := mem_image.mp m
  exact w x

abbrev New (S : State G) (z : V) (A : Finset (Finset V)) (e : V → V → ℝ)
    (b : ℕ) (h : V → V) :=
  Piece (S.part false z) h G.R (S.part true z) A (fun x i => S.w (x,i)) e b

theorem StateInput.single (h : StateInput S B d Q p K e) (hk : 1 ≤ K)
    (budget : Budget B d p K b) (nz : (S.part false z).Nonempty)
    (A : Finset (Finset V))
    (bound : ∀ U ∈ A, vol U ≤ 2*(b:ℝ)*d)
    (count : vol A ≤ 2*vol (S.part false z)*d) :
    ∃ f, New S z A e b f := by
  obtain ⟨x,u⟩ := nz
  have eq := (G.mem_pool.mp u).2
  have lo : p*B/2 ≤ vol (S.part false z) := by
    rw [vol,h.balanced,← eq]
    exact h.size _
  have hi : vol (S.part false z) ≤ 2*B :=
    (vol_mono (show S.part false z ⊆ G.group z from
      fun _ m => G.mem_group.mpr (G.mem_pool.mp m).2)).trans (h.sh.small _)
  obtain ⟨f,l⟩ := layout_exists budget _ lo
  have a := local_sparse h.sh budget _ lo
  let X := S.part false z
  have sz : vol (A.image (pulled X)) ≤ 2*Fintype.card X*d := by
    rw [Fintype.card_coe]
    exact (Nat.cast_le.mpr card_image_le).trans count
  have lim : ∀ U ∈ A.image (pulled X), vol U ≤ 2*(b:ℝ)*d := by
    intro U m
    obtain ⟨v,t,rfl⟩ := mem_image.mp m
    exact (pulled_size _ _).trans (bound _ t)
  obtain ⟨r,t⟩ := selected l a (h.input hk z) lim sz (by
    rw [Fintype.card_coe]
    exact budget.enough lo hi)
  exact ⟨_,pull_piece (w:=fun x i => S.w (x,i)) t⟩
end
end ABSS.Rows

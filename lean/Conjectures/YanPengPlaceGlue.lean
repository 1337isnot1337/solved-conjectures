import Conjectures.YanPengPlacePick

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n m q : ℕ} {G P : Graph V} {U W e : Finset V}
  {F : Graph (Fin t)} {a b : Fin t} {x y : V} {c : V → Fin q}

namespace Place
variable {A : Box V a b m} {i j : Fin t} {T : Finset (Fin t)}

theorem pick_box (ht : t = q+1) (ne : a ≠ b)
    (supply : ∀ i, i ≠ c y → m ≤ (options r t n G W e c x y i).card) :
    ∃ A : Box V a b m, Allowed r n G W e c x y A := by
  let D := slots a b
  let I := (univ : Finset (Fin q)).erase (c y)
  have eq : Fintype.card D = Fintype.card I := by
    simp only [Fintype.card_coe,D,I,slots_card ne,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin]
    omega
  let color : D ≃ I := Fintype.equivOfCardEq eq
  have avoid (i : D) : (color i).val ≠ c y := (mem_erase.mp (color i).property).1
  let good (i : D) := options r t n G W e c x y (color i).val
  have many (i : D) : Nonempty (Fin m ↪ ↥(good i)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin,Fintype.card_coe]
    exact supply _ (avoid i)
  let pick (i : D) := Classical.choice (many i)
  let A : Box V a b m := fun p => (pick p.1 p.2).val
  have ok (p : D × Fin m) := options_mem (G:=G) (W:=W) (e:=e) (x:=x) (r:=r) (n:=n) (t:=t) (avoid p.1)
    (show A p ∈ good p.1 from (pick p.1 p.2).property)
  have unique (p d : D × Fin m) (he : c (A p) = c (A d)) : p.1 = d.1 :=
    color.injective (Subtype.ext ((ok p).2.1.symm.trans (he.trans (ok d).2.1)))
  refine ⟨A,?_,unique,fun p => (ok p).1,fun p => (ok p).2.2.1,
    fun p he => avoid p.1 ((ok p).2.1.symm.trans he),fun p => (ok p).2.2.2.1,
    fun p => (ok p).2.2.2.2⟩
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  have : i = j := unique _ _ (congrArg c h)
  subst j
  exact Prod.ext rfl ((pick i).injective (Subtype.ext h))

end Place

end
end YanPengSparsePerfection.Turan

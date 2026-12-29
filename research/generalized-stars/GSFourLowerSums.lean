import StarMaxima

/-!
# Three group sums with a shared class

Select one coordinate in each group to complete its sum in the additive
group of residues modulo n. A complete group fixes the shared class.
-/

namespace Stars.FourLower
open Finset

variable {r n k j : ℕ}

def group (c : Fin r → Fin 3) (i : Fin 3) : Finset (Fin r) :=
  univ.filter fun y => c y = i

@[simp] theorem mem_group {c : Fin r → Fin 3} {i : Fin 3} {y : Fin r} :
    y ∈ group c i ↔ c y = i := by simp [group]

variable [NeZero n]

/-- Every group sum is in the same class, numbered by t. -/
def Linked (c : Fin r → Fin 3) (e : Fin k × Fin j ↪ Fin n)
    (R : Finset (Fin r → Fin n)) : Prop :=
  ∀ x ∈ R, ∃ t : Fin k, ∀ i, ∃ v : Fin j, ∑ y ∈ group c i, x y = e (t,v)

/-- Construction with three prescribed sums. Each group has a representative. -/
theorem linked_relation (c : Fin r → Fin 3) (p : Fin 3 → Fin r)
    (hp : ∀ i, c (p i) = i) (e : Fin k × Fin j ↪ Fin n) :
    ∃ R : Finset (Fin r → Fin n), Linked c e R ∧
      R.card = n^(r-3) * (k*j) * j^2 := by
  have pinj : Function.Injective p := fun i i' eq =>
    (hp i).symm.trans ((congrArg c eq).trans (hp i'))
  let P := univ.image p
  have count : P.card = 3 := by
    rw [show P = univ.image p from rfl, card_image_of_injective _ pinj, card_univ,
      Fintype.card_fin]
  let Payload := Fin k × (Fin 3 → Fin j) × (↥(Pᶜ) → Fin n)
  let base (a : Payload) (y : Fin r) :=
    if h : y ∈ Pᶜ then a.2.2 ⟨y,h⟩ else (0 : Fin n)
  let row (a : Payload) (y : Fin r) :=
    if y ∈ P then e (a.1, a.2.1 (c y)) - ∑ z ∈ group c (c y), base a z
    else base a y
  have total (a : Payload) (i : Fin 3) :
      ∑ z ∈ group c i, row a z = e (a.1,a.2.1 i) := by
    have mem : p i ∈ group c i := mem_group.mpr (hp i)
    have piv : p i ∈ P := mem_image.mpr ⟨i,mem_univ _,rfl⟩
    have eq : ∑ z ∈ (group c i).erase (p i), row a z =
        ∑ z ∈ group c i, base a z := by
      rw [← sum_erase_add _ (base a) mem, show base a (p i) = 0 by simp [base,piv],
        add_zero]
      refine sum_congr rfl fun z hz => ?_
      obtain ⟨ne,hz⟩ := mem_erase.mp hz
      have out : z ∉ P := by
        intro h
        obtain ⟨u,_,rfl⟩ := mem_image.mp h
        exact ne (congrArg p ((hp u).symm.trans (mem_group.mp hz)))
      simp [row,out]
    rw [← add_sum_erase _ (row a) mem, eq]
    simp [row,piv,hp]
  have inj : Function.Injective row := by
    intro a b eq
    have same (i : Fin 3) : (a.1,a.2.1 i) = (b.1,b.2.1 i) := by
      apply e.injective
      rw [← total a i, ← total b i, eq]
    have common := congrArg Prod.fst (same 0)
    have privateEq (i) := congrArg Prod.snd (same i)
    refine Prod.ext common (Prod.ext (funext privateEq) ?_)
    funext z
    simpa [row, base, mem_compl.mp z.property] using congrFun eq z.val
  refine ⟨univ.image row, ?_, ?_⟩
  · intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact ⟨a.1, fun i => ⟨a.2.1 i, total a i⟩⟩
  rw [card_image_of_injective _ inj, card_univ]
  simp only [Payload, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
    card_compl, Fintype.card_fin, count]
  ring

variable {c : Fin r → Fin 3} {e : Fin k × Fin j ↪ Fin n}
  {R : Finset (Fin r → Fin n)} {S : Finset (Fin r)} {y : Fin r}

private theorem translated_bound (single : (group c (c y)).erase y ⊆ S)
    (x : Fin r → Fin n) (M : Finset (Fin n))
    (bound : ∀ z ∈ fiber R S x, ∑ i ∈ group c (c y), z i ∈ M) :
    ((fiber R S x).image fun z => z y).card ≤ M.card := by
  let f := fun t => t - ∑ i ∈ (group c (c y)).erase y, x i
  apply le_trans _ (show (M.image f).card ≤ M.card from card_image_le)
  apply card_le_card
  intro w hw
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
  have agree := (mem_fiber.mp hz).2
  have same : ∑ i ∈ (group c (c y)).erase y, x i =
      ∑ i ∈ (group c (c y)).erase y, z i :=
    sum_congr rfl fun i hi => agree i (single hi)
  refine mem_image.mpr ⟨_, bound z hz, ?_⟩
  dsimp only [f]
  rw [same, ← add_sum_erase _ z (show y ∈ group c (c y) by simp), add_sub_cancel_right]

theorem Linked.single (link : Linked c e R) (single : (group c (c y)).erase y ⊆ S) :
    conditionalSupport R S y ≤ k*j := by
  rw [conditionalSupport_le]
  intro x _
  apply le_trans _ (show (univ.image e).card ≤ k*j from card_image_le.trans
    (by simp))
  apply translated_bound single
  intro z hz
  obtain ⟨t, all⟩ := link z (mem_fiber.mp hz).1
  obtain ⟨v,eq⟩ := all (c y)
  exact mem_image.mpr ⟨(t,v),mem_univ _,eq.symm⟩

theorem Linked.complete (link : Linked c e R) (single : (group c (c y)).erase y ⊆ S)
    {i : Fin 3} (full : group c i ⊆ S) : conditionalSupport R S y ≤ j := by
  rw [conditionalSupport_le]
  intro x hx
  obtain ⟨t, xsum⟩ := link x hx
  let values := fun v => e (t,v)
  apply le_trans _ (show (univ.image values).card ≤ j from card_image_le.trans (by simp))
  apply translated_bound single
  intro z hz
  obtain ⟨inR,agree⟩ := mem_fiber.mp hz
  obtain ⟨u,zsum⟩ := link z inR
  obtain ⟨v,hv⟩ := xsum i
  obtain ⟨w,hw⟩ := zsum i
  have eq : e (t,v) = e (u,w) := by
    rw [← hv, ← hw]
    exact sum_congr rfl fun h hh => agree h (full hh)
  have same := congrArg Prod.fst (e.injective eq)
  change t = u at same
  subst u
  obtain ⟨s,hs⟩ := zsum (c y)
  exact mem_image.mpr ⟨s,mem_univ _,hs.symm⟩

end Stars.FourLower

import WildFourDefs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option

/-!
# Completing proper colourings at odd order and the following even order

A row lists the colours on edges incident with a vertex. At even order
each row exhausts the palette. At odd order each row omits one colour,
and every colour has an omission because a matching cannot cover an
odd number of vertices. This gives the colours of the new root edges.
No condition is imposed on the diagonal.
-/

namespace WildFour
open Finset

variable {V C : Type*} [Fintype V] [Fintype C]

omit [Fintype C] in
private theorem row_card [DecidableEq V] [DecidableEq C] (col : V → V → C)
    (inj : ∀ x y w, x ≠ y → x ≠ w → col x y = col x w → y = w) (x : V) :
    ((univ.erase x).image (col x)).card = Fintype.card V - 1 := by
  have h : Set.InjOn (col x) ↑(univ.erase x) := fun y hy w hw =>
    inj x y w (mem_erase.mp hy).1.symm (mem_erase.mp hw).1.symm
  rw [card_image_iff.mpr h, card_erase_of_mem (mem_univ x), card_univ]

/-- At order 2n+2 every proper colouring with 2n+1 colours is already a
one-factorization. The chosen mates recover the given colour function. -/
theorem completeEven (n : ℕ) (col : V → V → C) (nv : Fintype.card V = 2*n+2)
    (nc : Fintype.card C = 2*n+1) (sym : ∀ x y, col x y = col y x)
    (inj : ∀ x y w, x ≠ y → x ≠ w → col x y = col x w → y = w) :
    ∃ F : Factorization V C, F.colour = col := by
  classical
  have full (c : C) (x : V) : ∃ y, y ≠ x ∧ col x y = c := by
    have all : (univ.erase x).image (col x) = univ :=
      eq_univ_of_card _ (by rw [row_card col inj, nv, nc]; omega)
    obtain ⟨y,hy,eq⟩ := mem_image.mp (all.symm ▸ mem_univ c :
      c ∈ (univ.erase x).image (col x))
    exact ⟨y,(mem_erase.mp hy).1,eq⟩
  choose mate ne colour using full
  refine ⟨⟨col,sym,mate,ne,?_⟩,rfl⟩
  intro c x y xy
  exact ⟨fun h => inj x _ _ (ne c x).symm xy ((colour c x).trans h.symm),
    fun h => h ▸ colour c x⟩

private theorem row_missed {n : ℕ} (col : V → V → C) (nv : Fintype.card V = 2*n+1)
    (nc : Fintype.card C = 2*n+1)
    (inj : ∀ x y w, x ≠ y → x ≠ w → col x y = col x w → y = w) (x : V) :
    ∃! c, ∀ y, x ≠ y → col x y ≠ c := by
  classical
  let row := (univ.erase x).image (col x)
  have size : rowᶜ.card = 1 := by
    rw [card_compl, show row.card = _ from row_card col inj x, nv, nc]
    omega
  obtain ⟨c,eq⟩ := card_eq_one.mp size
  have iff_miss (d : C) : (∀ y, x ≠ y → col x y ≠ d) ↔ d = c := by
    rw [← mem_singleton, ← eq, mem_compl]
    constructor
    · intro h inside
      obtain ⟨y,hy,e⟩ := mem_image.mp inside
      exact h y (mem_erase.mp hy).1.symm e
    intro h y ne e
    exact h (mem_image.mpr ⟨y,mem_erase.mpr ⟨ne.symm,mem_univ _⟩,e⟩)
  exact ⟨c,(iff_miss c).mpr rfl,fun d => (iff_miss d).mp⟩

omit [Fintype C] in
/-- If a colour covered all vertices, the two ends of each pair could
be distinguished by their ranks and the two endpoint sets would be equal in size. -/
private theorem one_omission {n : ℕ} (col : V → V → C) (nv : Fintype.card V = 2*n+1)
    (sym : ∀ x y, col x y = col y x)
    (inj : ∀ x y w, x ≠ y → x ≠ w → col x y = col x w → y = w) (c : C) :
    ∃ x, ∀ y, x ≠ y → col x y ≠ c := by
  classical
  by_contra! covered
  choose m ne edge using covered
  have inv : Function.Involutive m := fun x =>
    inj (m x) _ _ (ne (m x)) (ne x).symm
      ((edge (m x)).trans ((sym (m x) x).trans (edge x)).symm)
  let rank := Fintype.equivFin V
  let S := univ.filter (fun x => rank x < rank (m x))
  have flip (x : V) : m x ∈ S ↔ x ∉ S := by
    simp only [S, mem_filter, mem_univ, true_and, inv x, not_lt]
    exact ⟨le_of_lt,fun h => lt_of_le_of_ne h (fun eq => (ne x).symm (rank.injective eq))⟩
  have other : S.image m = Sᶜ := by
    ext x
    rw [mem_image, mem_compl, ← flip x]
    constructor
    · rintro ⟨y,hy,rfl⟩
      rwa [inv y]
    exact fun h => ⟨m x,h,inv x⟩
  have sizes := congrArg Finset.card other
  rw [card_image_of_injective _ inv.injective, card_compl, nv] at sizes
  omega

/-- Each colour is absent at a unique vertex of the odd complete graph. -/
private theorem missedOdd (n : ℕ) (col : V → V → C) (nv : Fintype.card V = 2*n+1)
    (nc : Fintype.card C = 2*n+1) (sym : ∀ x y, col x y = col y x)
    (inj : ∀ x y w, x ≠ y → x ≠ w → col x y = col x w → y = w) (c : C) :
    ∃! x, ∀ y, x ≠ y → col x y ≠ c := by
  choose loc miss using one_omission col nv sym inj
  have unique (x : V) := row_missed col nv nc inj x
  have injective : Function.Injective loc := by
    intro i j eq
    exact (unique (loc j)).unique (eq ▸ miss i) (miss j)
  have onto := ((Fintype.bijective_iff_injective_and_card loc).mpr
    ⟨injective,nc.trans nv.symm⟩).2
  refine ⟨loc c,miss c,?_⟩
  intro x hx
  obtain ⟨i,rfl⟩ := onto x
  exact congrArg loc ((unique (loc i)).unique (miss i) hx)

/-- Join the new root to each vertex with the colour omitted there.
The completion keeps even the original, immaterial diagonal entries. -/
theorem completeOdd (n : ℕ) (col : V → V → C) (nv : Fintype.card V = 2*n+1)
    (nc : Fintype.card C = 2*n+1) (sym : ∀ x y, col x y = col y x)
    (inj : ∀ x y w, x ≠ y → x ≠ w → col x y = col x w → y = w) :
    ∃ F : Factorization (Option V) C,
      (∀ x y, F.colour (some x) (some y) = col x y) ∧
      (∀ c x, F.mate c none = some x ↔ ∀ y, x ≠ y → col x y ≠ c) := by
  choose missing miss using fun x => (row_missed col nv nc inj x).exists
  have root : Function.Injective missing := by
    intro x y eq
    exact (missedOdd n col nv nc sym inj (missing y)).unique (eq ▸ miss x) (miss y)
  obtain ⟨base⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card C by omega)
  let ext : Option V → Option V → C
    | none, none => base
    | none, some x => missing x
    | some x, none => missing x
    | some x, some y => col x y
  have comm : ∀ x y, ext x y = ext y x := by
    rintro (_|x) (_|y) <;> first | rfl | exact sym _ _
  have proper : ∀ x y w, x ≠ y → x ≠ w → ext x y = ext x w → y = w := by
    rintro (_|x) (_|y) (_|w) xy xw eq
    · exact (xy rfl).elim
    · exact (xy rfl).elim
    · exact (xw rfl).elim
    · exact congrArg some (root eq)
    · rfl
    · exact (miss x w (mt (congrArg some) xw) eq.symm).elim
    · exact (miss x y (mt (congrArg some) xy) eq).elim
    exact congrArg some (inj x y w (mt (congrArg some) xy) (mt (congrArg some) xw) eq)
  obtain ⟨F,hF⟩ := completeEven n ext (by rw [Fintype.card_option, nv]) nc comm proper
  refine ⟨F,?_,?_⟩
  · intro x y
    rw [hF]
  intro c x
  rw [← F.edge c none (some x) (by simp), hF]
  change missing x = c ↔ _
  exact ⟨fun eq => eq ▸ miss x,fun h => (row_missed col nv nc inj x).unique (miss x) h⟩

-- Keep the order 21 and 22 interfaces used by WildThreeExact.
theorem complete22 (col : V → V → C) (nv : Fintype.card V = 22)
    (nc : Fintype.card C = 21) (sym : ∀ x y, col x y = col y x)
    (inj : ∀ x y w, x ≠ y → x ≠ w → col x y = col x w → y = w) :
    ∃ F : Factorization V C, F.colour = col :=
  completeEven 10 col nv nc sym inj

theorem missed21 (col : V → V → C) (nv : Fintype.card V = 21)
    (nc : Fintype.card C = 21) (sym : ∀ x y, col x y = col y x)
    (inj : ∀ x y w, x ≠ y → x ≠ w → col x y = col x w → y = w) (c : C) :
    ∃! x, ∀ y, x ≠ y → col x y ≠ c :=
  missedOdd 10 col nv nc sym inj c

theorem complete21 (col : V → V → C) (nv : Fintype.card V = 21)
    (nc : Fintype.card C = 21) (sym : ∀ x y, col x y = col y x)
    (inj : ∀ x y w, x ≠ y → x ≠ w → col x y = col x w → y = w) :
    ∃ F : Factorization (Option V) C,
      (∀ x y, F.colour (some x) (some y) = col x y) ∧
      (∀ c x, F.mate c none = some x ↔ ∀ y, x ≠ y → col x y ≠ c) :=
  completeOdd 10 col nv nc sym inj

end WildFour

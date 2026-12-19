import Mathlib.Tactic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.FieldTheory.Finiteness
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.ZMod.Basic

/-!
# Ryser–Brualdi–Stein: near-transversals in binary extensions of connected 2-plexes

Formalization of the "last binary extension" theorem of
`results/ryser-brualdi-stein/README.md`.

* A Latin square on a finite type `β` is `M : β → β → β`, bijective in every row and
  every column.  (A Latin square of order `n` in the usual sense is the case `β = Fin n`.)
* Cells are pairs `(row, column)`.  For a cell `v` of a square `L` on `α`, `coord L k v`
  is its row (`k = 0`), column (`k = 1`) or symbol (`k = 2`).
* A 2-plex is a set `D` of cells meeting every row, every column and every symbol in
  exactly two cells.  Its graph has the cells of `D` as vertices, two distinct cells being
  adjacent when they share a row, a column or a symbol.
* A binary extension of `L` replaces every cell `v = (r, c)` by a Latin square `B v` of
  order two (on `ZMod 2`), with separate fibres over rows, columns and symbols:
  `E (r, x) (c, y) = (L r c, B (r, c) x y)`.  Every Latin square of order two is allowed.

Main results (for a connected 2-plex `D` and an omitted cell `w ∈ D`):

* `card_blockNearTransversals` : exactly `2 ^ (m + 1)` partial transversals of `E` use one
  cell in each block over `D.erase w` and no other cell (`m = |α|`);
* `IsBlockNearTransversal.isNearTransversal` : each of them is a near-transversal of `E`
  (it has `2m - 1` cells);
* `exists_four_disjoint_blockNearTransversals` : four of them are pairwise disjoint and
  together cover every cell of every block over `D.erase w`;
* `exists_nearTransversal_of_connected_twoPlex` : hence every binary extension of a Latin
  square having a connected 2-plex has a near-transversal;
* `card_blockNearTransversals_all`, `le_card_nearTransversals` : different omitted cells give
  different selections, so there are exactly `2m · 2 ^ (m + 1)` such selections in all, and
  at least that many near-transversals;
* `twoDiagonals_connected_twoPlex`, `binaryExtension_cyclic_prime` : the diagonals `y = x`,
  `y = x + 1` of the cyclic square of prime order `p` form a connected 2-plex, so every binary
  extension of it has four disjoint near-transversals.

Not formalized: the affine transfer theorem (`TRANSFER.md`), the Hamiltonian lifts
(`CYCLES.md`), the tower theorem built from them, and the group-table consequences.

The theorems do not even need `L` itself to be Latin; only the 2-plex property is used.
-/

set_option linter.unusedSectionVars false

namespace RyserBrualdiSteinPartial

open Finset

/-- `M` is a Latin square on `β`: every row and every column is a bijection. -/
def IsLatin {β : Type*} (M : β → β → β) : Prop :=
  (∀ r, Function.Bijective (M r)) ∧ (∀ c, Function.Bijective (fun r => M r c))

/-- A partial transversal of the square `M`: a set of cells in distinct rows,
distinct columns and with distinct symbols. -/
def IsPartialTransversal {β : Type*} (M : β → β → β) (T : Finset (β × β)) : Prop :=
  Set.InjOn Prod.fst (T : Set (β × β)) ∧ Set.InjOn Prod.snd (T : Set (β × β)) ∧
    Set.InjOn (fun p => M p.1 p.2) (T : Set (β × β))

/-- A near-transversal of a square of order `n`: a partial transversal with `n - 1` cells. -/
def IsNearTransversal {β : Type*} [Fintype β] (M : β → β → β) (T : Finset (β × β)) : Prop :=
  IsPartialTransversal M T ∧ T.card + 1 = Fintype.card β

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Row (`k = 0`), column (`k = 1`) and symbol (`k = 2`) of the cell `v` of `L`. -/
def coord (L : α → α → α) (k : Fin 3) (v : α × α) : α := ![v.1, v.2, L v.1 v.2] k

/-- `D` is a 2-plex of `L`: every row, column and symbol contains exactly two cells of `D`. -/
def IsTwoPlex (L : α → α → α) (D : Finset (α × α)) : Prop :=
  ∀ k : Fin 3, ∀ a : α, (D.filter (fun v => coord L k v = a)).card = 2

/-- The graph of a set of cells: distinct cells are adjacent when they share a row, a column
or a symbol. -/
def plexGraph (L : α → α → α) (D : Finset (α × α)) : SimpleGraph D where
  Adj u v := u ≠ v ∧ ∃ k : Fin 3, coord L k u.1 = coord L k v.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ hk => hk.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The binary extension of `L` with Latin blocks `B v` of order two:
`E (r, x) (c, y) = (L r c, B (r, c) x y)`. -/
def binaryExtension (L : α → α → α) (B : α × α → ZMod 2 → ZMod 2 → ZMod 2) :
    α × ZMod 2 → α × ZMod 2 → α × ZMod 2 :=
  fun p q => (L p.1 q.1, B (p.1, q.1) p.2 q.2)

/-- The base cell (block) containing a cell of the binary extension. -/
def block (p : (α × ZMod 2) × (α × ZMod 2)) : α × α := (p.1.1, p.2.1)

/-- A partial transversal of the binary extension using exactly one cell in every block over
`D.erase w` and no cell elsewhere. -/
def IsBlockNearTransversal (L : α → α → α) (B : α × α → ZMod 2 → ZMod 2 → ZMod 2)
    (D : Finset (α × α)) (w : α × α) (T : Finset ((α × ZMod 2) × (α × ZMod 2))) : Prop :=
  IsPartialTransversal (binaryExtension L B) T ∧ (∀ p ∈ T, block p ∈ D.erase w) ∧
    ∀ v ∈ D.erase w, ∃! p, p ∈ T ∧ block p = v

/-! ## Basic facts -/

/-- Every Latin square of order two has the form `z = x + y + t`. -/
theorem latin_two_eq : ∀ f : ZMod 2 → ZMod 2 → ZMod 2, IsLatin f → ∀ x y, f x y = x + y + f 0 0 := by
  unfold IsLatin; decide

omit [Fintype α] [DecidableEq α] in
theorem binaryExtension_isLatin {L : α → α → α} (hL : IsLatin L)
    {B : α × α → ZMod 2 → ZMod 2 → ZMod 2} (hB : ∀ v, IsLatin (B v)) :
    IsLatin (binaryExtension L B) := by
  refine ⟨fun p => ⟨?_, ?_⟩, fun q => ⟨?_, ?_⟩⟩
  · rintro ⟨c, y⟩ ⟨c', y'⟩ h
    simp only [binaryExtension, Prod.mk.injEq] at h
    have hc : c = c' := (hL.1 p.1).1 h.1
    subst hc
    exact Prod.ext rfl (((hB (p.1, c)).1 p.2).1 h.2)
  · rintro ⟨s, z⟩
    obtain ⟨c, hc⟩ := (hL.1 p.1).2 s
    obtain ⟨y, hy⟩ := ((hB (p.1, c)).1 p.2).2 z
    exact ⟨(c, y), by simp [binaryExtension, hc, hy]⟩
  · rintro ⟨r, x⟩ ⟨r', x'⟩ h
    simp only [binaryExtension, Prod.mk.injEq] at h
    have hr : r = r' := (hL.2 q.1).1 h.1
    subst hr
    exact Prod.ext rfl (((hB (r, q.1)).2 q.2).1 h.2)
  · rintro ⟨s, z⟩
    obtain ⟨r, hr⟩ := (hL.2 q.1).2 s
    obtain ⟨x, hx⟩ := ((hB (r, q.1)).2 q.2).2 z
    exact ⟨(r, x), by simp [binaryExtension, hr, hx]⟩

/-- Projection of a cell of the extension to its row (`k = 0`), column (`k = 1`) or symbol
(`k = 2`). -/
def proj (L : α → α → α) (B : α × α → ZMod 2 → ZMod 2 → ZMod 2) (k : Fin 3)
    (p : (α × ZMod 2) × (α × ZMod 2)) : α × ZMod 2 :=
  ![p.1, p.2, binaryExtension L B p.1 p.2] k

omit [Fintype α] [DecidableEq α] in
theorem isPartialTransversal_iff {L : α → α → α} {B : α × α → ZMod 2 → ZMod 2 → ZMod 2}
    {T : Finset ((α × ZMod 2) × (α × ZMod 2))} :
    IsPartialTransversal (binaryExtension L B) T ↔ ∀ k, Set.InjOn (proj L B k) T := by
  constructor
  · rintro ⟨h0, h1, h2⟩ k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
  · intro h
    exact ⟨h 0, h 1, h 2⟩

theorem const_of_connected {V β : Type*} {G : SimpleGraph V} (hG : G.Connected) (f : V → β)
    (hf : ∀ u v, G.Adj u v → f u = f v) (u v : V) : f u = f v := by
  obtain ⟨p⟩ := hG.preconnected u v
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hf _ _ h).trans ih

theorem surjective_of_dual {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype ι] [DecidableEq ι] (f : V →ₗ[K] (ι → K))
    (h : ∀ φ : ι → K, (∀ x, ∑ i, φ i * f x i = 0) → φ = 0) : Function.Surjective f := by
  by_contra hns
  have hlt : LinearMap.range f < ⊤ :=
    lt_top_iff_ne_top.2 (fun h' => hns (LinearMap.range_eq_top.1 h'))
  obtain ⟨g, hg0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  apply hg0
  have hφ := h (fun i => g (fun j => if i = j then 1 else 0)) (fun x => by
    have hx := hle (LinearMap.mem_range_self f x)
    rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ g] at hx
    simpa [mul_comm] using hx)
  refine LinearMap.ext fun y => ?_
  rw [LinearMap.pi_apply_eq_sum_univ g y]
  simp only [LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := congrFun hφ i
  simp only [Pi.zero_apply] at this
  rw [this, smul_zero]

/-! ## The linear system over `ZMod 2` -/

section Core

variable (L : α → α → α) (D : Finset (α × α)) (w : α × α)

/-- Surviving selected blocks. -/
abbrev Vtx := {v // v ∈ D.erase w}

/-- Edges (row, column, symbol lines) not incident to the omitted cell `w`. -/
abbrev Ecs := {e : Fin 3 × α // e.2 ≠ coord L e.1 w}

/-- The coefficient map: an edge equation for every edge not through `w` (the two endpoint
bits sum to `1`) and a block equation `x + y + z = t` at every surviving block. -/
def Phi : (Vtx D w × Fin 3 → ZMod 2) →ₗ[ZMod 2] (Ecs L w ⊕ Vtx D w → ZMod 2) where
  toFun X := Sum.elim
    (fun e => ∑ v : Vtx D w, (if coord L e.1.1 v.1 = e.1.2 then 1 else 0) * X (v, e.1.1))
    (fun v => X (v, 0) + X (v, 1) + X (v, 2))
  map_add' X Y := by
    funext r; cases r <;> simp [mul_add, Finset.sum_add_distrib, add_add_add_comm]
  map_smul' c X := by
    funext r; cases r <;> simp [Finset.mul_sum, mul_add, mul_left_comm]

/-- Right-hand side of the system. -/
def target (B : α × α → ZMod 2 → ZMod 2 → ZMod 2) : Ecs L w ⊕ Vtx D w → ZMod 2 :=
  Sum.elim (fun _ => 1) (fun v => B v.1 0 0)

variable {L D w}

omit [Fintype α] in
theorem not_three (hD : IsTwoPlex L D) {k : Fin 3} {x y z : α × α} (hx : x ∈ D) (hy : y ∈ D)
    (hz : z ∈ D) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (h1 : coord L k x = coord L k y)
    (h2 : coord L k x = coord L k z) : False := by
  have hsub : ({x, y, z} : Finset _) ⊆ D.filter (fun v => coord L k v = coord L k x) := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · simp [hx]
    · simp [hy, h1]
    · simp [hz, h2]
  have := Finset.card_le_card hsub
  rw [hD, Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz] at this
  omega

theorem phi_inl (hD : IsTwoPlex L D) (X : Vtx D w × Fin 3 → ZMod 2) (e : Ecs L w)
    (u v : Vtx D w) (huv : u ≠ v) (hu : coord L e.1.1 u.1 = e.1.2)
    (hv : coord L e.1.1 v.1 = e.1.2) :
    Phi L D w X (Sum.inl e) = X (u, e.1.1) + X (v, e.1.1) := by
  simp only [Phi, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl]
  rw [Fintype.sum_eq_add u v huv]
  · simp [hu, hv]
  · rintro x ⟨hxu, hxv⟩
    by_cases hx : coord L e.1.1 x.1 = e.1.2
    · exact (not_three hD (Finset.mem_of_mem_erase u.2) (Finset.mem_of_mem_erase v.2)
        (Finset.mem_of_mem_erase x.2) (fun h => huv (Subtype.ext h))
        (fun h => hxu (Subtype.ext h).symm) (fun h => hxv (Subtype.ext h).symm)
        (hu.trans hv.symm) (hu.trans hx.symm)).elim
    · simp [hx]

omit [Fintype α] in
theorem edge_exists (hD : IsTwoPlex L D) (e : Ecs L w) :
    ∃ u v : Vtx D w, u ≠ v ∧ coord L e.1.1 u.1 = e.1.2 ∧ coord L e.1.1 v.1 = e.1.2 := by
  obtain ⟨x, y, hxy, hxyD⟩ := Finset.card_eq_two.1 (hD e.1.1 e.1.2)
  have hx : x ∈ D.filter (fun v => coord L e.1.1 v = e.1.2) := by rw [hxyD]; simp
  have hy : y ∈ D.filter (fun v => coord L e.1.1 v = e.1.2) := by rw [hxyD]; simp
  rw [Finset.mem_filter] at hx hy
  have hxw : x ≠ w := by rintro rfl; exact e.2 hx.2.symm
  have hyw : y ≠ w := by rintro rfl; exact e.2 hy.2.symm
  exact ⟨⟨x, Finset.mem_erase.2 ⟨hxw, hx.1⟩⟩, ⟨y, Finset.mem_erase.2 ⟨hyw, hy.1⟩⟩,
    fun h => hxy (congrArg Subtype.val h), hx.2, hy.2⟩

theorem zmod2_eq_of_add (a b : ZMod 2) (h : a + b = 0) : a = b := by
  revert a b; decide

omit [Fintype α] in
theorem phi_single_inl (X : Vtx D w × Fin 3 → ZMod 2) (v : Vtx D w) (k : Fin 3)
    (hX : X = fun j => if j = (v, k) then 1 else 0) (e : Ecs L w) :
    Phi L D w X (Sum.inl e) = if e.1 = (k, coord L k v.1) then 1 else 0 := by
  subst hX
  simp only [Phi, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Prod.mk.injEq]
  rw [Finset.sum_eq_single v]
  · obtain ⟨⟨k', a⟩, he⟩ := e
    by_cases hk : k' = k
    · subst hk
      by_cases ha : coord L k' v.1 = a
      · subst ha; simp
      · simp [ha, Ne.symm ha]
    · simp [hk]
  · intro u _ hu; simp [hu]
  · simp

omit [Fintype α] in
theorem phi_single_inr (X : Vtx D w × Fin 3 → ZMod 2) (v : Vtx D w) (k : Fin 3)
    (hX : X = fun j => if j = (v, k) then 1 else 0) (u : Vtx D w) :
    Phi L D w X (Sum.inr u) = if u = v then 1 else 0 := by
  subst hX
  simp only [Phi, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr, Prod.mk.injEq]
  by_cases hu : u = v
  · subst hu; fin_cases k <;> simp
  · simp [hu]

theorem phi_surjective (hD : IsTwoPlex L D) (hconn : (plexGraph L D).Connected) (hw : w ∈ D) :
    Function.Surjective (Phi L D w) := by
  apply surjective_of_dual
  intro φ hφ
  -- the dual vector, extended by zero at the omitted cell
  let lam : Fin 3 → α → ZMod 2 := fun k a =>
    if h : a ≠ coord L k w then φ (Sum.inl ⟨(k, a), h⟩) else 0
  let mu : α × α → ZMod 2 := fun v => if h : v ∈ D.erase w then φ (Sum.inr ⟨v, h⟩) else 0
  have key : ∀ v ∈ D, ∀ k, lam k (coord L k v) = mu v := by
    intro v hvD k
    by_cases hvw : v = w
    · subst hvw; simp [lam, mu]
    · have hv' : v ∈ D.erase w := Finset.mem_erase.2 ⟨hvw, hvD⟩
      have h := hφ (fun j => if j = (⟨v, hv'⟩, k) then 1 else 0)
      rw [Fintype.sum_sum_type] at h
      simp only [phi_single_inl _ ⟨v, hv'⟩ k rfl, phi_single_inr _ ⟨v, hv'⟩ k rfl, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
      rw [show mu v = φ (Sum.inr ⟨v, hv'⟩) from dite_eq_left hv']
      apply zmod2_eq_of_add
      rw [← h]
      congr 1
      by_cases hc : coord L k v ≠ coord L k w
      · rw [show lam k (coord L k v) = φ (Sum.inl ⟨(k, coord L k v), hc⟩) from dite_eq_left hc]
        rw [Finset.sum_eq_single ⟨(k, coord L k v), hc⟩]
        · simp
        · intro b _ hb
          simp only [ite_eq_right_iff]
          intro hb'
          exact absurd (Subtype.ext hb') hb
        · simp
      · rw [show lam k (coord L k v) = 0 from dite_eq_right hc]
        symm
        refine Finset.sum_eq_zero fun b _ => ?_
        simp only [ite_eq_right_iff]
        intro hb
        exfalso
        apply hc
        have := b.2
        rw [hb] at this
        exact this
  have hmu : ∀ v : D, mu v.1 = 0 := by
    intro v
    have hc := const_of_connected hconn (fun v : D => mu v.1) (by
      rintro ⟨u, hu⟩ ⟨v, hv⟩ ⟨_, k, hk⟩
      simp only at hk ⊢
      rw [← key u hu k, ← key v hv k, hk]) v ⟨w, hw⟩
    simpa [mu] using hc
  funext r
  rcases r with ⟨⟨k, a⟩, he⟩ | ⟨v, hv⟩
  · obtain ⟨u, _, _, hu, _⟩ := edge_exists hD (⟨(k, a), he⟩ : Ecs L w)
    have h1 := key u.1 (Finset.mem_of_mem_erase u.2) k
    simp only at hu
    rw [hu, hmu ⟨u.1, Finset.mem_of_mem_erase u.2⟩] at h1
    simpa [lam, he] using h1
  · have := hmu ⟨v, Finset.mem_of_mem_erase hv⟩
    rwa [show mu v = φ (Sum.inr ⟨v, hv⟩) from dite_eq_left hv] at this

theorem card_D (hD : IsTwoPlex L D) : D.card = 2 * Fintype.card α := by
  rw [Finset.card_eq_sum_card_fiberwise (f := coord L 0) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
  simp [hD 0, Finset.card_univ, mul_comm]

theorem card_Vtx (hD : IsTwoPlex L D) (hw : w ∈ D) :
    Fintype.card (Vtx D w) + 1 = 2 * Fintype.card α := by
  rw [Fintype.card_coe, Finset.card_erase_of_mem hw, ← card_D hD]
  have : 0 < D.card := Finset.card_pos.2 ⟨w, hw⟩
  omega

theorem card_Ecs : Fintype.card (Ecs L w) + 3 = 3 * Fintype.card α := by
  have h1 : Fintype.card (Ecs L w) =
      Fintype.card (Fin 3 × α) - Fintype.card {e : Fin 3 × α // e.2 = coord L e.1 w} :=
    Fintype.card_subtype_compl (fun e : Fin 3 × α => e.2 = coord L e.1 w)
  have h2 : Fintype.card {e : Fin 3 × α // e.2 = coord L e.1 w} = 3 := by
    rw [Fintype.card_congr (β := Fin 3)
      { toFun := fun e => e.1.1
        invFun := fun k => ⟨(k, coord L k w), rfl⟩
        left_inv := by rintro ⟨⟨k, a⟩, h⟩; simp only at h; subst h; rfl
        right_inv := fun _ => rfl }]
    simp
  have h3 : Fintype.card {e : Fin 3 × α // e.2 = coord L e.1 w} ≤ Fintype.card (Fin 3 × α) :=
    Fintype.card_subtype_le _
  rw [h1]
  rw [h2] at h3 ⊢
  simp only [Fintype.card_prod, Fintype.card_fin] at h3 ⊢
  omega

theorem card_ker (hD : IsTwoPlex L D) (hconn : (plexGraph L D).Connected) (hw : w ∈ D) :
    Nat.card (LinearMap.ker (Phi L D w)) = 2 ^ (Fintype.card α + 1) := by
  classical
  have hrank := LinearMap.finrank_range_add_finrank_ker (Phi L D w)
  rw [LinearMap.range_eq_top.2 (phi_surjective hD hconn hw), finrank_top,
    Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hrank
  have h1 := card_Vtx hD hw
  have h2 := card_Ecs (L := L) (w := w)
  have hk : Module.finrank (ZMod 2) (LinearMap.ker (Phi L D w)) = Fintype.card α + 1 := by
    nlinarith
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), hk, ZMod.card]

/-! ## Solutions of the system and block near-transversals -/

variable (D w) in
/-- The cell selected in block `v` by a bit vector `X`. -/
def pt (X : Vtx D w × Fin 3 → ZMod 2) (v : Vtx D w) : (α × ZMod 2) × (α × ZMod 2) :=
  ((v.1.1, X (v, 0)), (v.1.2, X (v, 1)))

variable (D w) in
/-- The selection determined by a bit vector `X`. -/
def toT (X : Vtx D w × Fin 3 → ZMod 2) : Finset ((α × ZMod 2) × (α × ZMod 2)) :=
  Finset.univ.image (pt D w X)

theorem block_pt (X : Vtx D w × Fin 3 → ZMod 2) (v : Vtx D w) : block (pt D w X v) = v.1 := rfl

theorem pt_injective (X : Vtx D w × Fin 3 → ZMod 2) : Function.Injective (pt D w X) :=
  fun u v h => Subtype.ext (by rw [← block_pt X u, h, block_pt])

theorem proj_pt {B : α × α → ZMod 2 → ZMod 2 → ZMod 2} (hB : ∀ v, IsLatin (B v))
    {X : Vtx D w × Fin 3 → ZMod 2} (hX : Phi L D w X = target L D w B) (v : Vtx D w)
    (k : Fin 3) : proj L B k (pt D w X v) = (coord L k v.1, X (v, k)) := by
  fin_cases k
  · rfl
  · rfl
  · have hv := congrFun hX (Sum.inr v)
    simp only [Phi, target, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr] at hv
    have hl := latin_two_eq _ (hB v.1) (X (v, 0)) (X (v, 1))
    have e : ∀ a b c d : ZMod 2, a + b + c = d → c = a + b + d := by decide
    simp only [proj, pt, binaryExtension, coord, Fin.reduceFinMk, Matrix.cons_val, Prod.mk.eta]
    rw [hl, e _ _ _ _ hv]

theorem bits_ne (hD : IsTwoPlex L D) (hw : w ∈ D) {X : Vtx D w × Fin 3 → ZMod 2}
    {B : α × α → ZMod 2 → ZMod 2 → ZMod 2} (hX : Phi L D w X = target L D w B)
    {u v : Vtx D w} (huv : u ≠ v) {k : Fin 3} (h : coord L k u.1 = coord L k v.1) :
    X (u, k) ≠ X (v, k) := by
  have hne : coord L k u.1 ≠ coord L k w := by
    intro h'
    exact not_three hD (Finset.mem_of_mem_erase u.2) (Finset.mem_of_mem_erase v.2) hw
      (fun e => huv (Subtype.ext e)) (Finset.mem_erase.1 u.2).1 (Finset.mem_erase.1 v.2).1 h h'
  have he := congrFun hX (Sum.inl ⟨(k, coord L k u.1), hne⟩)
  rw [phi_inl hD X _ u v huv rfl h.symm] at he
  simp only [target, Sum.elim_inl] at he
  intro hc
  rw [hc] at he
  revert he
  generalize X (v, k) = a
  revert a; decide

theorem toT_isBlockNearTransversal (hD : IsTwoPlex L D) (hw : w ∈ D)
    {B : α × α → ZMod 2 → ZMod 2 → ZMod 2} (hB : ∀ v, IsLatin (B v))
    {X : Vtx D w × Fin 3 → ZMod 2} (hX : Phi L D w X = target L D w B) :
    IsBlockNearTransversal L B D w (toT D w X) := by
  refine ⟨isPartialTransversal_iff.2 fun k => ?_, ?_, ?_⟩
  · rintro p hp q hq hpq
    simp only [toT, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hp hq
    obtain ⟨u, rfl⟩ := hp
    obtain ⟨v, rfl⟩ := hq
    rw [proj_pt hB hX, proj_pt hB hX, Prod.mk.injEq] at hpq
    by_contra hne
    exact bits_ne hD hw hX (fun e => hne (congrArg _ e)) hpq.1 hpq.2
  · intro p hp
    simp only [toT, Finset.mem_image, Finset.mem_univ, true_and] at hp
    obtain ⟨v, rfl⟩ := hp
    exact v.2
  · intro v hv
    refine ⟨pt D w X ⟨v, hv⟩, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), rfl⟩, ?_⟩
    rintro p ⟨hp, hpv⟩
    simp only [toT, Finset.mem_image, Finset.mem_univ, true_and] at hp
    obtain ⟨u, rfl⟩ := hp
    rw [block_pt] at hpv
    subst hpv
    rfl

theorem card_toT (X : Vtx D w × Fin 3 → ZMod 2) :
    (toT D w X).card = Fintype.card (Vtx D w) := by
  rw [toT, Finset.card_image_of_injective _ (pt_injective X), Finset.card_univ]

theorem toT_injective {B : α × α → ZMod 2 → ZMod 2 → ZMod 2}
    {X Y : Vtx D w × Fin 3 → ZMod 2} (hX : Phi L D w X = target L D w B)
    (hY : Phi L D w Y = target L D w B) (h : toT D w X = toT D w Y) : X = Y := by
  have h01 : ∀ v, pt D w X v = pt D w Y v := by
    intro v
    have hv : pt D w X v ∈ toT D w Y := h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
    simp only [toT, Finset.mem_image, Finset.mem_univ, true_and] at hv
    obtain ⟨u, hu⟩ := hv
    have : u = v := Subtype.ext (by
      calc u.1 = block (pt D w Y u) := rfl
        _ = block (pt D w X v) := by rw [hu]
        _ = v.1 := rfl)
    subst this
    exact hu.symm
  funext ⟨v, k⟩
  have hv := h01 v
  simp only [pt, Prod.mk.injEq, true_and] at hv
  fin_cases k
  · exact hv.1
  · exact hv.2
  · have hxv := congrFun hX (Sum.inr v)
    have hyv := congrFun hY (Sum.inr v)
    simp only [Phi, target, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr] at hxv hyv
    simp only [Fin.reduceFinMk, Fin.isValue]
    rw [hv.1, hv.2] at hxv
    rw [← hyv] at hxv
    exact add_left_cancel hxv

theorem proj_pt_of {B : α × α → ZMod 2 → ZMod 2 → ZMod 2} {X : Vtx D w × Fin 3 → ZMod 2}
    (v : Vtx D w) (h2 : X (v, 2) = B v.1 (X (v, 0)) (X (v, 1))) (k : Fin 3) :
    proj L B k (pt D w X v) = (coord L k v.1, X (v, k)) := by
  fin_cases k
  · rfl
  · rfl
  · simp only [proj, pt, binaryExtension, coord, Fin.reduceFinMk, Matrix.cons_val, Prod.mk.eta]
    rw [h2]

theorem exists_of_isBlockNearTransversal (hD : IsTwoPlex L D)
    {B : α × α → ZMod 2 → ZMod 2 → ZMod 2} (hB : ∀ v, IsLatin (B v))
    {T : Finset ((α × ZMod 2) × (α × ZMod 2))} (hT : IsBlockNearTransversal L B D w T) :
    ∃ X, Phi L D w X = target L D w B ∧ toT D w X = T := by
  classical
  have hex : ∀ v : Vtx D w, ∃ p, p ∈ T ∧ block p = v.1 := fun v => (hT.2.2 v.1 v.2).exists
  choose p hpT hpb using hex
  let X : Vtx D w × Fin 3 → ZMod 2 := fun j =>
    ![(p j.1).1.2, (p j.1).2.2, B j.1.1 (p j.1).1.2 (p j.1).2.2] j.2
  have hpt : ∀ v, pt D w X v = p v := by
    intro v
    have hb := hpb v
    simp only [block, Prod.ext_iff] at hb
    simp only [pt, X, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.ext_iff]
    exact ⟨⟨hb.1.symm, trivial⟩, ⟨hb.2.symm, trivial⟩⟩
  have h2 : ∀ v, X (v, 2) = B v.1 (X (v, 0)) (X (v, 1)) := fun v => rfl
  have hinj := isPartialTransversal_iff.1 hT.1
  refine ⟨X, ?_, ?_⟩
  · funext r
    rcases r with e | v
    · obtain ⟨u, v, huv, hu, hv⟩ := edge_exists hD e
      rw [phi_inl hD X e u v huv hu hv]
      simp only [target, Sum.elim_inl]
      have hne : X (u, e.1.1) ≠ X (v, e.1.1) := by
        intro hc
        have hpe : proj L B e.1.1 (p u) = proj L B e.1.1 (p v) := by
          rw [← hpt u, ← hpt v, proj_pt_of u (h2 u), proj_pt_of v (h2 v), hu, hv, hc]
        have := hinj e.1.1 (hpT u) (hpT v) hpe
        apply huv
        apply Subtype.ext
        rw [← hpb u, ← hpb v, this]
      revert hne
      generalize X (u, e.1.1) = a
      generalize X (v, e.1.1) = b
      revert a b; decide
    · simp only [Phi, target, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr]
      rw [h2 v, latin_two_eq _ (hB v.1)]
      generalize X (v, 0) = a
      generalize X (v, 1) = b
      generalize B v.1 0 0 = c
      revert a b c; decide
  · ext q
    constructor
    · intro hq
      simp only [toT, Finset.mem_image, Finset.mem_univ, true_and] at hq
      obtain ⟨v, rfl⟩ := hq
      rw [hpt v]
      exact hpT v
    · intro hq
      have hb := hT.2.1 q hq
      have := (hT.2.2 _ hb).unique ⟨hq, rfl⟩ ⟨hpT ⟨_, hb⟩, hpb ⟨_, hb⟩⟩
      rw [this, ← hpt]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

end Core

/-! ## Main theorems -/

section Main

variable {L : α → α → α} {D : Finset (α × α)} {w : α × α}
  {B : α × α → ZMod 2 → ZMod 2 → ZMod 2}

/-- **Last binary extension, count.**  Let `D` be a connected 2-plex of `L` (order
`m = |α|`), `w ∈ D` a cell to omit, and `B` any choice of Latin blocks of order two.  Then the
binary extension has exactly `2 ^ (m + 1)` partial transversals that use exactly one cell in
each block over `D.erase w` and no other cell. -/
theorem card_blockNearTransversals (hD : IsTwoPlex L D) (hconn : (plexGraph L D).Connected)
    (hw : w ∈ D) (hB : ∀ v, IsLatin (B v)) :
    Nat.card {T : Finset ((α × ZMod 2) × (α × ZMod 2)) // IsBlockNearTransversal L B D w T} =
      2 ^ (Fintype.card α + 1) := by
  obtain ⟨x0, hx0⟩ := phi_surjective hD hconn hw (target L D w B)
  let e1 : {X // Phi L D w X = target L D w B} ≃ LinearMap.ker (Phi L D w) :=
    { toFun := fun X => ⟨X.1 - x0, by rw [LinearMap.mem_ker, map_sub, X.2, hx0, sub_self]⟩
      invFun := fun y => ⟨y.1 + x0, by rw [map_add, LinearMap.mem_ker.1 y.2, hx0, zero_add]⟩
      left_inv := fun X => by ext1; simp
      right_inv := fun y => by ext1; simp }
  let f : {X // Phi L D w X = target L D w B} → {T // IsBlockNearTransversal L B D w T} :=
    fun X => ⟨toT D w X.1, toT_isBlockNearTransversal hD hw hB X.2⟩
  have hf : Function.Bijective f := by
    refine ⟨fun X Y h => Subtype.ext (toT_injective X.2 Y.2 (congrArg Subtype.val h)),
      fun T => ?_⟩
    obtain ⟨X, hX, hXT⟩ := exists_of_isBlockNearTransversal hD hB T.2
    exact ⟨⟨X, hX⟩, Subtype.ext hXT⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_congr e1, card_ker hD hconn hw]

/-- Each such selection is a near-transversal of the binary extension (which has order
`2m`): it has `2m - 1` cells. -/
theorem IsBlockNearTransversal.isNearTransversal (hD : IsTwoPlex L D) (hw : w ∈ D)
    (hB : ∀ v, IsLatin (B v)) {T : Finset ((α × ZMod 2) × (α × ZMod 2))}
    (hT : IsBlockNearTransversal L B D w T) : IsNearTransversal (binaryExtension L B) T := by
  obtain ⟨X, -, rfl⟩ := exists_of_isBlockNearTransversal hD hB hT
  refine ⟨hT.1, ?_⟩
  have := card_Vtx hD hw
  rw [card_toT, Fintype.card_prod, ZMod.card]
  omega

/-- Shift the row, column and symbol bits by `a`, `b`, `a + b`. -/
def shift (X : Vtx D w × Fin 3 → ZMod 2) (s : ZMod 2 × ZMod 2) : Vtx D w × Fin 3 → ZMod 2 :=
  fun j => X j + ![s.1, s.2, s.1 + s.2] j.2

theorem phi_shift (hD : IsTwoPlex L D) {X : Vtx D w × Fin 3 → ZMod 2}
    (hX : Phi L D w X = target L D w B) (s : ZMod 2 × ZMod 2) :
    Phi L D w (shift X s) = target L D w B := by
  have hS : Phi L D w (fun j => ![s.1, s.2, s.1 + s.2] j.2) = 0 := by
    funext r
    rcases r with e | v
    · obtain ⟨u, v, huv, hu, hv⟩ := edge_exists hD e
      rw [phi_inl hD _ e u v huv hu hv]
      simp only [Pi.zero_apply]
      generalize (![s.1, s.2, s.1 + s.2] : Fin 3 → ZMod 2) e.1.1 = c
      revert c; decide
    · simp only [Phi, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr, Pi.zero_apply]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      generalize s.1 = a
      generalize s.2 = b
      revert a b; decide
  have : shift X s = X + fun j => ![s.1, s.2, s.1 + s.2] j.2 := rfl
  rw [this, map_add, hX, hS, add_zero]

/-- **Last binary extension, packing.**  Four of the selections counted in
`card_blockNearTransversals` are pairwise disjoint, and together they cover every cell of
every block over `D.erase w`. -/
theorem exists_four_disjoint_blockNearTransversals (hD : IsTwoPlex L D)
    (hconn : (plexGraph L D).Connected) (hw : w ∈ D) (hB : ∀ v, IsLatin (B v)) :
    ∃ T : Fin 4 → Finset ((α × ZMod 2) × (α × ZMod 2)),
      (∀ i, IsBlockNearTransversal L B D w (T i)) ∧
      Pairwise (fun i j => Disjoint (T i) (T j)) ∧
      ∀ p : (α × ZMod 2) × (α × ZMod 2), block p ∈ D.erase w → ∃ i, p ∈ T i := by
  obtain ⟨X, hX⟩ := phi_surjective hD hconn hw (target L D w B)
  let e : Fin 4 ≃ ZMod 2 × ZMod 2 := (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨fun i => toT D w (shift X (e i)), fun i => toT_isBlockNearTransversal hD hw hB
    (phi_shift hD hX _), ?_, ?_⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro q hqi hqj
    simp only [toT, Finset.mem_image, Finset.mem_univ, true_and] at hqi hqj
    obtain ⟨u, rfl⟩ := hqi
    obtain ⟨v, huv⟩ := hqj
    have : v = u := Subtype.ext (by
      calc v.1 = block (pt D w (shift X (e j)) v) := rfl
        _ = block (pt D w (shift X (e i)) u) := by rw [huv]
        _ = u.1 := rfl)
    subst this
    simp only [pt, shift, Prod.mk.injEq, true_and, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_right_inj] at huv
    exact hij (e.injective (Prod.ext huv.1.symm huv.2.symm))
  · intro p hp
    let v : Vtx D w := ⟨block p, hp⟩
    refine ⟨e.symm (p.1.2 - X (v, 0), p.2.2 - X (v, 1)), ?_⟩
    simp only [toT, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨v, ?_⟩
    simp only [pt, shift, Equiv.apply_symm_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_sub_cancel]
    rfl

/-- **Corollary.**  If a Latin square `L` of positive order has a connected 2-plex, then every
binary extension of `L` is a Latin square (of order `2m`) having a near-transversal. -/
theorem exists_nearTransversal_of_connected_twoPlex (hL : IsLatin L)
    (hD : IsTwoPlex L D) (hconn : (plexGraph L D).Connected) (hB : ∀ v, IsLatin (B v)) :
    IsLatin (binaryExtension L B) ∧ ∃ T, IsNearTransversal (binaryExtension L B) T := by
  refine ⟨binaryExtension_isLatin hL hB, ?_⟩
  obtain ⟨⟨v, hv⟩⟩ := hconn.nonempty
  obtain ⟨T, hT, -, -⟩ := exists_four_disjoint_blockNearTransversals hD hconn hv hB
  exact ⟨T 0, (hT 0).isNearTransversal hD hv hB⟩

theorem IsBlockNearTransversal.unique_deletion {w w' : α × α}
    {T : Finset ((α × ZMod 2) × (α × ZMod 2))} (hw' : w' ∈ D)
    (hT : IsBlockNearTransversal L B D w T) (hT' : IsBlockNearTransversal L B D w' T) :
    w = w' := by
  by_contra hne
  obtain ⟨p, ⟨hp, hpb⟩, -⟩ := hT.2.2 w' (Finset.mem_erase.2 ⟨Ne.symm hne, hw'⟩)
  have := hT'.2.1 p hp
  rw [hpb] at this
  exact (Finset.mem_erase.1 this).1 rfl

/-- **Counting over all deletions.**  Different omitted cells give different selections, so the
binary extension has exactly `2m · 2 ^ (m + 1)` selections that, for some `w ∈ D`, use exactly
one cell in each block over `D.erase w` and none elsewhere. -/
theorem card_blockNearTransversals_all (hD : IsTwoPlex L D) (hconn : (plexGraph L D).Connected)
    (hB : ∀ v, IsLatin (B v)) :
    Nat.card {T : Finset ((α × ZMod 2) × (α × ZMod 2)) //
        ∃ w ∈ D, IsBlockNearTransversal L B D w T} =
      2 * Fintype.card α * 2 ^ (Fintype.card α + 1) := by
  let g : (Σ w : D, {T // IsBlockNearTransversal L B D w.1 T}) →
      {T // ∃ w ∈ D, IsBlockNearTransversal L B D w T} :=
    fun x => ⟨x.2.1, x.1.1, x.1.2, x.2.2⟩
  have hg : Function.Bijective g := by
    refine ⟨fun x y h => ?_, fun T => ?_⟩
    · have hT : x.2.1 = y.2.1 := congrArg Subtype.val h
      refine Sigma.subtype_ext (Subtype.ext ?_) hT
      exact IsBlockNearTransversal.unique_deletion y.1.2 x.2.2 (hT ▸ y.2.2)
    · obtain ⟨T, w, hw, hT⟩ := T
      exact ⟨⟨⟨w, hw⟩, ⟨T, hT⟩⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_sigma]
  simp only [fun w : D => card_blockNearTransversals hD hconn w.2 hB (w := w.1)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_D hD, smul_eq_mul]

/-- Hence the binary extension has at least `2m · 2 ^ (m + 1)` near-transversals. -/
theorem le_card_nearTransversals (hD : IsTwoPlex L D) (hconn : (plexGraph L D).Connected)
    (hB : ∀ v, IsLatin (B v)) :
    2 * Fintype.card α * 2 ^ (Fintype.card α + 1) ≤
      Nat.card {T : Finset ((α × ZMod 2) × (α × ZMod 2)) //
        IsNearTransversal (binaryExtension L B) T} := by
  rw [← card_blockNearTransversals_all hD hconn hB]
  have hN : ∀ T : {T : Finset ((α × ZMod 2) × (α × ZMod 2)) //
      ∃ w ∈ D, IsBlockNearTransversal L B D w T}, IsNearTransversal (binaryExtension L B) T.1 :=
    fun T => by
      obtain ⟨w, hw, hT⟩ := T.2
      exact hT.isNearTransversal hD hw hB
  exact Nat.card_le_card_of_injective (fun T => ⟨T.1, hN T⟩)
    (fun T T' h => by
      have h' : T.1 = T'.1 :=
        congrArg (fun x : {T // IsNearTransversal (binaryExtension L B) T} => x.1) h
      exact Subtype.ext h')

end Main

/-! ## Example: cyclic squares of prime order -/

section Cyclic

variable (n : ℕ) [NeZero n]

/-- The cyclic Latin square `(x, y) ↦ x + y` on `ZMod n`. -/
def cyclic : ZMod n → ZMod n → ZMod n := fun x y => x + y

theorem cyclic_isLatin : IsLatin (cyclic n) :=
  ⟨fun r => (Equiv.addLeft r).bijective, fun c => (Equiv.addRight c).bijective⟩

/-- The two adjacent diagonals `y = x` and `y = x + 1`. -/
def twoDiagonals : Finset (ZMod n × ZMod n) :=
  Finset.univ.image (fun x => (x, x)) ∪ Finset.univ.image (fun x => (x, x + 1))

variable {n}

theorem mem_twoDiagonals {c : ZMod n × ZMod n} :
    c ∈ twoDiagonals n ↔ c.2 = c.1 ∨ c.2 = c.1 + 1 := by
  obtain ⟨a, b⟩ := c
  simp only [twoDiagonals, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Prod.mk.injEq]
  constructor
  · rintro (⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h | h)
    · exact Or.inl ⟨a, rfl, h.symm⟩
    · exact Or.inr ⟨a, rfl, h.symm⟩

theorem twoDiagonals_connected [Fact (1 < n)] :
    (plexGraph (cyclic n) (twoDiagonals n)).Connected := by
  have m1 : ∀ x : ZMod n, (x, x) ∈ twoDiagonals n := fun x => mem_twoDiagonals.2 (Or.inl rfl)
  have m2 : ∀ x : ZMod n, (x, x + 1) ∈ twoDiagonals n :=
    fun x => mem_twoDiagonals.2 (Or.inr rfl)
  have hne : ∀ x : ZMod n, x + 1 ≠ x := fun x h => by simp at h
  have a1 : ∀ x : ZMod n,
      (plexGraph (cyclic n) (twoDiagonals n)).Adj ⟨(x, x), m1 x⟩ ⟨(x, x + 1), m2 x⟩ :=
    fun x => ⟨fun h => hne x (congrArg (fun c => c.1.2) h).symm, 0, rfl⟩
  have a2 : ∀ x : ZMod n,
      (plexGraph (cyclic n) (twoDiagonals n)).Adj ⟨(x, x + 1), m2 x⟩ ⟨(x + 1, x + 1), m1 _⟩ :=
    fun x => ⟨fun h => hne x (congrArg (fun c => c.1.1) h).symm, 1, rfl⟩
  have rdiag : ∀ k : ℕ, (plexGraph (cyclic n) (twoDiagonals n)).Reachable ⟨(0, 0), m1 0⟩
      ⟨((k : ZMod n), (k : ZMod n)), m1 _⟩ := by
    intro k
    induction k with
    | zero => simp only [Nat.cast_zero]; rfl
    | succ k ih =>
      have := ih.trans ((a1 _).reachable.trans (a2 _).reachable)
      simpa only [Nat.cast_succ] using this
  have rall : ∀ v, (plexGraph (cyclic n) (twoDiagonals n)).Reachable ⟨(0, 0), m1 0⟩ v := by
    rintro ⟨⟨a, b⟩, hv⟩
    have hd : ∀ x : ZMod n, (plexGraph (cyclic n) (twoDiagonals n)).Reachable ⟨(0, 0), m1 0⟩
        ⟨(x, x), m1 x⟩ := by
      intro x
      have := rdiag x.val
      simpa only [ZMod.natCast_zmod_val] using this
    rcases mem_twoDiagonals.1 hv with h | h
    · simp only at h
      subst h
      exact hd _
    · simp only at h
      subst h
      exact (hd a).trans (a1 a).reachable
  exact (SimpleGraph.connected_iff _).2
    ⟨fun u v => (rall u).symm.trans (rall v), ⟨⟨(0, 0), m1 0⟩⟩⟩

theorem filter_pair {s : Finset (ZMod n × ZMod n)} {p : ZMod n × ZMod n → Prop}
    [DecidablePred p] {c₁ c₂ : ZMod n × ZMod n} (hne : c₁ ≠ c₂)
    (h : ∀ c, c ∈ s ∧ p c ↔ c = c₁ ∨ c = c₂) : (s.filter p).card = 2 := by
  have : s.filter p = {c₁, c₂} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact h c
  rw [this, Finset.card_pair hne]

theorem twoDiagonals_isTwoPlex_of_isUnit [Fact (1 < n)] (h2 : IsUnit (2 : ZMod n)) :
    IsTwoPlex (cyclic n) (twoDiagonals n) := by
  obtain ⟨u, hu⟩ := h2
  set h : ZMod n := ↑u⁻¹ with hh
  have h2h : h * 2 = 1 := by rw [hh, ← hu, Units.inv_mul]
  have hne : ∀ x : ZMod n, x + 1 ≠ x := fun x h => by simp at h
  intro k a
  fin_cases k
  · refine filter_pair (c₁ := (a, a)) (c₂ := (a, a + 1))
      (fun e => hne a (congrArg Prod.snd e).symm) fun ⟨x, y⟩ => ?_
    simp only [mem_twoDiagonals, coord, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Prod.mk.injEq]
    constructor
    · rintro ⟨h | h, rfl⟩ <;> simp [h]
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  · refine filter_pair (c₁ := (a, a)) (c₂ := (a - 1, a))
      (fun e => hne (a - 1) (by simpa using (congrArg Prod.fst e).symm)) fun ⟨x, y⟩ => ?_
    simp only [mem_twoDiagonals, coord, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_zero, Prod.mk.injEq]
    constructor
    · rintro ⟨h | h, rfl⟩
      · exact Or.inl ⟨h.symm, rfl⟩
      · exact Or.inr ⟨by rw [h]; ring, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · simp
      · exact ⟨Or.inr (by ring), rfl⟩
  · refine filter_pair (c₁ := (h * a, h * a)) (c₂ := (h * (a - 1), h * (a - 1) + 1)) ?_
      fun ⟨x, y⟩ => ?_
    · intro e
      simp only [Prod.mk.injEq] at e
      apply one_ne_zero (α := ZMod n)
      linear_combination e.1 - e.2
    simp only [mem_twoDiagonals, coord, Fin.reduceFinMk, Matrix.cons_val, cyclic,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hy | hy, hs⟩
      · subst hy
        left
        have : y = h * a := by linear_combination (-y) * h2h + h * hs
        exact ⟨this, this⟩
      · subst hy
        right
        have : x = h * (a - 1) := by linear_combination (-x) * h2h + h * hs
        exact ⟨this, by rw [this]⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨Or.inl rfl, by linear_combination a * h2h⟩
      · exact ⟨Or.inr rfl, by linear_combination (a - 1) * h2h⟩

theorem twoDiagonals_isTwoPlex_two : IsTwoPlex (cyclic 2) (twoDiagonals 2) := by
  unfold IsTwoPlex; decide

/-- The two adjacent diagonals form a connected 2-plex of the cyclic square of any prime
order `p` (including `p = 2`). -/
theorem twoDiagonals_connected_twoPlex (p : ℕ) [hp : Fact p.Prime] :
    IsTwoPlex (cyclic p) (twoDiagonals p) ∧ (plexGraph (cyclic p) (twoDiagonals p)).Connected := by
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  refine ⟨?_, twoDiagonals_connected⟩
  by_cases h2 : p = 2
  · subst h2; exact twoDiagonals_isTwoPlex_two
  · apply twoDiagonals_isTwoPlex_of_isUnit
    apply IsUnit.mk0
    intro h0
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    rcases (Nat.dvd_prime Nat.prime_two).1 this with h | h
    · exact hp.out.one_lt.ne' h
    · exact h2 h

/-- **Example.**  Every binary extension of the cyclic square of prime order `p` (a Latin
square of order `2p`) has at least `2p · 2 ^ (p + 1)` near-transversals, four of them pairwise
disjoint. -/
theorem binaryExtension_cyclic_prime (p : ℕ) [Fact p.Prime]
    {B : ZMod p × ZMod p → ZMod 2 → ZMod 2 → ZMod 2} (hB : ∀ v, IsLatin (B v)) :
    IsLatin (binaryExtension (cyclic p) B) ∧
      2 * p * 2 ^ (p + 1) ≤ Nat.card {T : Finset ((ZMod p × ZMod 2) × (ZMod p × ZMod 2)) //
        IsNearTransversal (binaryExtension (cyclic p) B) T} ∧
      ∃ T : Fin 4 → Finset ((ZMod p × ZMod 2) × (ZMod p × ZMod 2)),
        (∀ i, IsNearTransversal (binaryExtension (cyclic p) B) (T i)) ∧
        Pairwise (fun i j => Disjoint (T i) (T j)) ∧
        ∀ q : (ZMod p × ZMod 2) × (ZMod p × ZMod 2),
          block q ∈ (twoDiagonals p).erase (0, 0) → ∃ i, q ∈ T i := by
  obtain ⟨hD, hconn⟩ := twoDiagonals_connected_twoPlex p
  have hw : ((0 : ZMod p), (0 : ZMod p)) ∈ twoDiagonals p := mem_twoDiagonals.2 (Or.inl rfl)
  refine ⟨binaryExtension_isLatin (cyclic_isLatin p) hB, ?_, ?_⟩
  · have := le_card_nearTransversals hD hconn hB
    rwa [ZMod.card] at this
  · obtain ⟨T, hT, hdisj, hcov⟩ := exists_four_disjoint_blockNearTransversals hD hconn hw hB
    exact ⟨T, fun i => (hT i).isNearTransversal hD hw hB, hdisj, hcov⟩

end Cyclic

#print axioms card_blockNearTransversals
#print axioms IsBlockNearTransversal.isNearTransversal
#print axioms exists_four_disjoint_blockNearTransversals
#print axioms exists_nearTransversal_of_connected_twoPlex
#print axioms card_blockNearTransversals_all
#print axioms le_card_nearTransversals
#print axioms twoDiagonals_connected_twoPlex
#print axioms binaryExtension_cyclic_prime

end RyserBrualdiSteinPartial

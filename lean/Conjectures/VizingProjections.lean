/-
Domination of Cartesian products under weak quotients, after
`results/vizing-representative-projections/PROOF.md`. The one-sided saturation theorem of the
same result is formalized separately on the `research` branch and is not repeated here.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace VizingProjections

open Finset SimpleGraph

variable {V V' W W' : Type*}

/-- Every vertex is in `D` or has a neighbour in `D`. -/
def Dom (G : SimpleGraph V) (D : Finset V) : Prop := ∀ v, v ∈ D ∨ ∃ u ∈ D, G.Adj u v

/-- The domination number. -/
noncomputable def domNum (G : SimpleGraph V) : ℕ := sInf {n | ∃ D : Finset V, Dom G D ∧ #D = n}

theorem domNum_le {G : SimpleGraph V} {D : Finset V} (h : Dom G D) : domNum G ≤ #D :=
  Nat.sInf_le ⟨D, h, rfl⟩

theorem exists_domNum [Fintype V] (G : SimpleGraph V) : ∃ D, Dom G D ∧ #D = domNum G :=
  Nat.sInf_mem (s := {n | ∃ D : Finset V, Dom G D ∧ #D = n})
    ⟨_, univ, fun v => Or.inl (mem_univ v), rfl⟩

/-- A surjection sending every edge to an edge or to a single vertex. -/
structure Quotient (G' : SimpleGraph V') (G : SimpleGraph V) (A : V' → V) : Prop where
  onto : Function.Surjective A
  edge : ∀ x y, G'.Adj x y → A x = A y ∨ G.Adj (A x) (A y)

/-! ### Representative crosses -/

/-- The pairs of `D` lying on the cross of the chosen representatives. -/
def cross [DecidableEq V'] [DecidableEq W'] (A : V' → V) (B : W' → W) (a : V → V')
    (b : W → W') (D : Finset (V' × W')) : Finset (V' × W') :=
  D.filter fun d => d.1 = a (A d.1) ∨ d.2 = b (B d.2)

/-- **Representative-cross lemma.** The image of the cross dominates the product of the
quotients, for every choice of representatives. -/
theorem dom_cross [DecidableEq V] [DecidableEq V'] [DecidableEq W] [DecidableEq W']
    {G' : SimpleGraph V'} {G : SimpleGraph V} {H' : SimpleGraph W'} {H : SimpleGraph W}
    {A : V' → V} {B : W' → W} (qA : Quotient G' G A) (qB : Quotient H' H B) {a : V → V'}
    {b : W → W'} (ha : ∀ g, A (a g) = g) (hb : ∀ h, B (b h) = h) {D : Finset (V' × W')}
    (hD : Dom (G' □ H') D) :
    Dom (G □ H) ((cross A B a b D).image (Prod.map A B)) := by
  rintro ⟨g, h⟩
  have value : Prod.map A B (a g, b h) = (g, h) := by simp [ha, hb]
  rcases hD (a g, b h) with c | ⟨⟨x, y⟩, hd, adj⟩
  · exact Or.inl (mem_image.2 ⟨_, mem_filter.2 ⟨c, Or.inl (by rw [ha])⟩, value⟩)
  have image : (x = a (A x) ∨ y = b (B y)) →
      (A x, B y) ∈ (cross A B a b D).image (Prod.map A B) := fun c =>
    mem_image.2 ⟨(x, y), mem_filter.2 ⟨hd, c⟩, rfl⟩
  rcases boxProd_adj.1 adj with ⟨adj, e⟩ | ⟨adj, e⟩
  · change G'.Adj x (a g) at adj
    change y = b h at e
    have mem := image (Or.inr (by rw [e, hb]))
    rw [e, hb] at mem
    rcases qA.edge _ _ adj with f | f <;> rw [ha] at f
    · exact Or.inl (f ▸ mem)
    · exact Or.inr ⟨_, mem, boxProd_adj.2 (Or.inl ⟨f, rfl⟩)⟩
  · change H'.Adj y (b h) at adj
    change x = a g at e
    have mem := image (Or.inl (by rw [e, ha]))
    rw [e, ha] at mem
    rcases qB.edge _ _ adj with f | f <;> rw [hb] at f
    · exact Or.inl (f ▸ mem)
    · exact Or.inr ⟨_, mem, boxProd_adj.2 (Or.inr ⟨f, rfl⟩)⟩

/-- The share of the choice functions taking a given value at a given point. -/
theorem share {I : Type*} [Fintype I] [DecidableEq I] {F : I → Type*} [∀ i, Fintype (F i)]
    [∀ i, DecidableEq (F i)] [∀ i, Nonempty (F i)] (i : I) (x : F i) :
    #(univ.filter fun f : ∀ i, F i => f i = x) * Fintype.card (F i) =
      Fintype.card (∀ i, F i) := by
  have same : ∀ y : F i, #(univ.filter fun f : ∀ i, F i => f i = y) =
      #(univ.filter fun f : ∀ i, F i => f i = x) := by
    intro y
    refine card_nbij' (fun f => Function.update f i x) (fun f => Function.update f i y)
      (fun f _ => by simp) (fun f _ => by simp) (fun f hf => ?_) fun f hf => ?_
    · rw [mem_coe, mem_filter] at hf
      simp [← hf.2]
    · rw [mem_coe, mem_filter] at hf
      simp [← hf.2]
  have split : Fintype.card (∀ i, F i) =
      ∑ y, #(univ.filter fun f : ∀ i, F i => f i = y) := by
    rw [← card_univ]
    exact card_eq_sum_card_fiberwise fun _ _ => mem_univ _
  rw [split, sum_congr rfl fun y _ => same y, sum_const, card_univ, smul_eq_mul, mul_comm]

/-- **Averaging over representatives.** If the fibres of the two quotients have at least
`s` and `t` vertices, then `γ(G □ H) s t ≤ (s + t - 1) γ(G' □ H')`. -/
theorem average_bound [Fintype V] [Fintype V'] [Fintype W] [Fintype W'] [DecidableEq V]
    [DecidableEq V'] [DecidableEq W] [DecidableEq W'] {G' : SimpleGraph V'}
    {G : SimpleGraph V} {H' : SimpleGraph W'} {H : SimpleGraph W} {A : V' → V} {B : W' → W}
    (qA : Quotient G' G A) (qB : Quotient H' H B) {s t : ℕ} (s0 : 0 < s) (t0 : 0 < t)
    (fA : ∀ g, s ≤ #(univ.filter fun x => A x = g))
    (fB : ∀ h, t ≤ #(univ.filter fun y => B y = h)) :
    domNum (G □ H) * (s * t) ≤ (s + t - 1) * domNum (G' □ H') := by
  classical
  obtain ⟨D, hD, c⟩ := exists_domNum (G' □ H')
  let FA : V → Type _ := fun g => {x : V' // A x = g}
  let FB : W → Type _ := fun h => {y : W' // B y = h}
  have : ∀ g, Nonempty (FA g) := fun g => let ⟨x, hx⟩ := qA.onto g; ⟨⟨x, hx⟩⟩
  have : ∀ h, Nonempty (FB h) := fun h => let ⟨y, hy⟩ := qB.onto h; ⟨⟨y, hy⟩⟩
  set Ω := (∀ g, FA g) × (∀ h, FB h) with hΩ
  set rep : Ω → Finset (V' × W') := fun ω =>
    cross A B (fun g => (ω.1 g).1) (fun h => (ω.2 h).1) D with hrep
  set p : ℚ := 1 - (1 - (s : ℚ)⁻¹) * (1 - (t : ℚ)⁻¹) with hp
  -- the share of the choices retaining a fixed pair
  have one : ∀ d : V' × W', (#(univ.filter fun ω : Ω => d ∈ cross A B (fun g => (ω.1 g).1)
      (fun h => (ω.2 h).1) univ) : ℚ) ≤ p * Fintype.card Ω := by
    rintro ⟨x, y⟩
    set S := univ.filter fun a : ∀ g, FA g => a (A x) = ⟨x, rfl⟩ with hS
    set T := univ.filter fun b : ∀ h, FB h => b (B y) = ⟨y, rfl⟩ with hT
    have shareA : (#S : ℚ) * s ≤ Fintype.card (∀ g, FA g) := by
      have le : s ≤ Fintype.card (FA (A x)) := by
        rw [Fintype.card_subtype]; exact fA _
      exact_mod_cast (Nat.mul_le_mul_left _ le).trans (share (F := FA) (A x) ⟨x, rfl⟩).le
    have shareB : (#T : ℚ) * t ≤ Fintype.card (∀ h, FB h) := by
      have le : t ≤ Fintype.card (FB (B y)) := by
        rw [Fintype.card_subtype]; exact fB _
      exact_mod_cast (Nat.mul_le_mul_left _ le).trans (share (F := FB) (B y) ⟨y, rfl⟩).le
    have miss : (univ.filter fun ω : Ω => ¬(ω.1 (A x) = ⟨x, rfl⟩ ∨ ω.2 (B y) = ⟨y, rfl⟩)) =
        Sᶜ ×ˢ Tᶜ := by
      ext ω
      rw [mem_filter, mem_product, mem_compl, mem_compl, hS, hT, mem_filter, mem_filter, not_or]
      simp only [mem_univ, true_and]
    have same : (univ.filter fun ω : Ω => (x, y) ∈ cross A B (fun g => (ω.1 g).1)
        (fun h => (ω.2 h).1) univ) =
        univ.filter fun ω : Ω => ω.1 (A x) = ⟨x, rfl⟩ ∨ ω.2 (B y) = ⟨y, rfl⟩ := by
      refine filter_congr fun ω _ => ?_
      simp only [cross, mem_filter, mem_univ, true_and]
      exact or_congr ⟨fun h => Subtype.ext h.symm, fun h => (congrArg Subtype.val h).symm⟩
        ⟨fun h => Subtype.ext h.symm, fun h => (congrArg Subtype.val h).symm⟩
    have count := card_filter_add_card_filter_not (s := (univ : Finset Ω))
      fun ω => ω.1 (A x) = ⟨x, rfl⟩ ∨ ω.2 (B y) = ⟨y, rfl⟩
    rw [miss, card_product, card_compl, card_compl, ← same, card_univ] at count
    have SA : #S ≤ Fintype.card (∀ g, FA g) := card_le_univ _
    have TB : #T ≤ Fintype.card (∀ h, FB h) := card_le_univ _
    have size : (Fintype.card Ω : ℚ) =
        Fintype.card (∀ g, FA g) * Fintype.card (∀ h, FB h) := by
      exact_mod_cast Fintype.card_prod (∀ g, FA g) (∀ h, FB h)
    have s0' : (0 : ℚ) < s := Nat.cast_pos.2 s0
    have t0' : (0 : ℚ) < t := Nat.cast_pos.2 t0
    have leA : (#S : ℚ) ≤ Fintype.card (∀ g, FA g) * (s : ℚ)⁻¹ := by
      rwa [← div_eq_mul_inv, le_div_iff₀ s0']
    have leB : (#T : ℚ) ≤ Fintype.card (∀ h, FB h) * (t : ℚ)⁻¹ := by
      rwa [← div_eq_mul_inv, le_div_iff₀ t0']
    have inv : (t : ℚ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast t0)
    have inv' : (s : ℚ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast s0)
    have both := mul_le_mul
      (show (Fintype.card (∀ g, FA g) : ℚ) * (1 - (s : ℚ)⁻¹) ≤
        Fintype.card (∀ g, FA g) - #S by linarith)
      (show (Fintype.card (∀ h, FB h) : ℚ) * (1 - (t : ℚ)⁻¹) ≤
        Fintype.card (∀ h, FB h) - #T by linarith)
      (mul_nonneg (Nat.cast_nonneg _) (by linarith))
      (sub_nonneg.2 (by exact_mod_cast SA))
    have count' := congrArg (fun n : ℕ => (n : ℚ)) count
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub SA, Nat.cast_sub TB] at count'
    rw [hp, size]
    rw [size] at count'
    linear_combination both + count'
  have avg : ∑ ω : Ω, (#(rep ω) : ℚ) ≤ ∑ _ω : Ω, p * #D := by
    have swap : ∑ ω : Ω, #(rep ω) = ∑ d ∈ D, #(univ.filter fun ω : Ω =>
        d ∈ cross A B (fun g => (ω.1 g).1) (fun h => (ω.2 h).1) univ) := by
      simp only [hrep, cross, card_filter, mem_filter, mem_univ, true_and]
      exact sum_comm
    rw [← Nat.cast_sum, swap, Nat.cast_sum, sum_const, card_univ, nsmul_eq_mul]
    refine (sum_le_sum fun d _ => one d).trans_eq ?_
    rw [sum_const, nsmul_eq_mul]
    ring
  obtain ⟨ω, -, le⟩ := exists_le_of_sum_le univ_nonempty avg
  have dom := dom_cross qA qB (fun g => (ω.1 g).2) (fun h => (ω.2 h).2) hD
  have bound : (domNum (G □ H) : ℚ) ≤ p * domNum (G' □ H') := by
    refine le_trans ?_ (c ▸ le)
    exact_mod_cast (domNum_le dom).trans card_image_le
  have s0' : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.2 s0.ne'
  have t0' : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.2 t0.ne'
  have value : p * (s * t) = ((s + t - 1 : ℕ) : ℚ) := by
    rw [hp, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have := mul_le_mul_of_nonneg_right bound
    (mul_nonneg (Nat.cast_nonneg s) (Nat.cast_nonneg t) : (0 : ℚ) ≤ s * t)
  rw [mul_right_comm, value] at this
  exact_mod_cast this

/-- **The exact bound, assuming the two-thirds bound for the quotients.** If both quotients
preserve domination number, fibres have at least two and three vertices, and
`2 γ(G) γ(H) ≤ 3 γ(G □ H)`, then `γ(G') γ(H') ≤ γ(G' □ H')`. -/
theorem vizing_of_two_thirds [Fintype V] [Fintype V'] [Fintype W] [Fintype W']
    [DecidableEq V] [DecidableEq V'] [DecidableEq W] [DecidableEq W'] {G' : SimpleGraph V'}
    {G : SimpleGraph V} {H' : SimpleGraph W'} {H : SimpleGraph W} {A : V' → V} {B : W' → W}
    (qA : Quotient G' G A) (qB : Quotient H' H B) (preserveA : domNum G' ≤ domNum G)
    (preserveB : domNum H' ≤ domNum H) (fA : ∀ g, 2 ≤ #(univ.filter fun x => A x = g))
    (fB : ∀ h, 3 ≤ #(univ.filter fun y => B y = h))
    (two_thirds : 2 * (domNum G * domNum H) ≤ 3 * domNum (G □ H)) :
    domNum G' * domNum H' ≤ domNum (G' □ H') := by
  have := average_bound qA qB (by omega : 0 < 2) (by omega : 0 < 3) fA fB
  have := Nat.mul_le_mul preserveA preserveB
  omega

end VizingProjections

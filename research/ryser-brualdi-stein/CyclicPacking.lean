import Conjectures.RyserBrualdiSteinPartial

/-! Packing near-transversals over pairs of translates, for all cyclic orders.
Uses the connected binary-extension theorem of RyserBrualdiSteinPartial.
See CYCLIC-PACKING.md for the source revision and scope. -/

namespace CyclicPacking
open RyserBrualdiSteinPartial Finset

variable {n : ℕ} [NeZero n] [Fact (1 < n)]

/-- Each row meets the two adjacent diagonals twice. -/
theorem rows (a : ZMod n) :
    ((twoDiagonals n).filter fun v => v.1 = a).card = 2 := by
  refine filter_pair (c₁ := (a,a)) (c₂ := (a,a+1)) (by simp) ?_
  rintro ⟨x,y⟩
  simp only [mem_twoDiagonals, Prod.mk.injEq]
  constructor
  · rintro ⟨h|h,rfl⟩ <;> simp [h]
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp

def fibre (a : ZMod n) := (twoDiagonals n).filter fun v => v.1 + v.2 = a

omit [Fact (1 < n)] in
/-- The map (x,y) ↦ (y,x+1) increments the symbol and swaps the diagonals.
No inversion of 2 is needed. -/
theorem shift_le (a : ZMod n) : (fibre a).card ≤ (fibre (a+1)).card := by
  apply card_le_card_of_injOn (fun v => (v.2,v.1+1))
  · rintro ⟨x,y⟩ hv
    obtain ⟨h,rfl⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨mem_twoDiagonals.mpr ?_, by dsimp; abel⟩
    rcases mem_twoDiagonals.mp h with e|e
    · exact .inr (by dsimp at e ⊢; rw [e])
    · exact .inl e.symm
  · rintro ⟨x,y⟩ _ ⟨u,v⟩ _ he
    simp only [Prod.mk.injEq, add_left_inj] at he
    exact Prod.ext he.2 he.1

omit [Fact (1 < n)] in
theorem uniform (a b : ZMod n) : (fibre a).card ≤ (fibre b).card := by
  have step (m : ℕ) : (fibre a).card ≤ (fibre (a + (m : ZMod n))).card := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact ih.trans (shift_le _)
  simpa using step (b-a).val

theorem two_plex : IsTwoPlex (cyclic n) (twoDiagonals n) := by
  intro k a
  fin_cases k
  · exact rows a
  · change ((twoDiagonals n).filter fun v => v.2 = a).card = 2
    refine filter_pair (c₁ := (a,a)) (c₂ := (a-1,a)) (by
      intro h
      have e : a = a-1 := congrArg Prod.fst h
      exact one_ne_zero (α := ZMod n) (by linear_combination e)) ?_
    rintro ⟨x,y⟩
    simp only [mem_twoDiagonals, Prod.mk.injEq]
    constructor
    · rintro ⟨h|h,rfl⟩
      · exact .inl ⟨h.symm,rfl⟩
      · exact .inr ⟨by rw [h]; abel,rfl⟩
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · simp
      · exact ⟨.inr (by abel),rfl⟩
  · change (fibre a).card = 2
    have sum (f : ZMod n × ZMod n → ZMod n) :
        ∑ z, ((twoDiagonals n).filter fun v => f v = z).card = (twoDiagonals n).card := by
      simpa using sum_card_fiberwise_eq_card_filter (twoDiagonals n) univ f
    have e : (∑ _ : ZMod n, (fibre a).card) = ∑ _ : ZMod n, (2 : ℕ) := by
      calc
        _ = ∑ z : ZMod n, (fibre z).card :=
          sum_congr rfl (fun z _ => le_antisymm (uniform a z) (uniform z a))
        _ = (twoDiagonals n).card := sum (fun v => v.1 + v.2)
        _ = _ := by rw [← sum Prod.fst]; exact sum_congr rfl fun _ _ => rows _
    simp only [sum_const, card_univ, ZMod.card, smul_eq_mul] at e
    exact Nat.eq_of_mul_eq_mul_left (NeZero.pos n) e

abbrev Cell (n : ℕ) := (ZMod n × ZMod 2) × (ZMod n × ZMod 2)
abbrev Blocks (n : ℕ) := ZMod n × ZMod n → ZMod 2 → ZMod 2 → ZMod 2

def move (t : ZMod n) (x : ZMod n × ZMod n) : ZMod n × ZMod n :=
  (x.1, x.2 + t)

def pair (t : ZMod n) := (twoDiagonals n).image (move t)

omit [NeZero n] [Fact (1 < n)] in
theorem move_inj (t : ZMod n) : Function.Injective (move t) := by
  rintro ⟨x,y⟩ ⟨a,b⟩ h
  simpa [move] using h

omit [NeZero n] [Fact (1 < n)] in
theorem coord_move (t : ZMod n) (k : Fin 3) (x : ZMod n × ZMod n) :
    coord (cyclic n) k (move t x) = coord (cyclic n) k x + (if k = 0 then 0 else t) := by
  fin_cases k <;> simp [coord, cyclic, move, add_assoc]

theorem pair_plex (t : ZMod n) : IsTwoPlex (cyclic n) (pair t) := by
  intro k a
  rw [pair,filter_image,card_image_of_injective _ (move_inj t)]
  simp only [coord_move,← eq_sub_iff_add_eq]
  exact two_plex k _

theorem pair_connected (t : ZMod n) :
    (plexGraph (cyclic n) (pair t)).Connected := by
  let f : ↥(twoDiagonals n) → ↥(pair t) :=
    fun v => ⟨move t v.val, mem_image_of_mem _ v.property⟩
  have h : ∀ {x y}, (plexGraph (cyclic n) (twoDiagonals n)).Adj x y →
      (plexGraph (cyclic n) (pair t)).Adj (f x) (f y) := by
    rintro x y ⟨hne,k,hk⟩
    refine ⟨fun he => hne (Subtype.ext (move_inj t (congrArg Subtype.val he))),k,?_⟩
    change coord (cyclic n) k (move t x.val) = coord (cyclic n) k (move t y.val)
    rw [coord_move,coord_move,hk]
  refine SimpleGraph.Connected.map (G := plexGraph (cyclic n) (twoDiagonals n))
    ⟨f,h⟩ ?_ twoDiagonals_connected
  rintro ⟨v,hv⟩
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
  exact ⟨⟨u,hu⟩,rfl⟩

def offset (j : Fin (n/2)) : ZMod n := ((2*j.val : ℕ) : ZMod n)

omit [Fact (1 < n)] in
theorem band (j : Fin (n/2)) {x : ZMod n × ZMod n} (hx : x ∈ pair (offset j)) :
    let d := (x.2 - x.1).val
    2*j.val ≤ d ∧ d ≤ 2*j.val+1 := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  have lt := j.isLt
  have h0 : 2*j.val + 1 < n := by omega
  dsimp only [move]
  rcases mem_twoDiagonals.mp hv with he | he
  · rw [he, add_sub_cancel_left, offset, ZMod.val_natCast_of_lt (by omega)]
    omega
  · have eq : v.2 + offset j - v.1 = ((2*j.val+1 : ℕ) : ZMod n) := by
      rw [he, offset,Nat.cast_add,Nat.cast_one]
      abel
    rw [eq, ZMod.val_natCast_of_lt h0]
    omega

/-- The translated pairs form a packing of connected 2-plexes. -/
theorem plex_packing :
    (∀ j : Fin (n/2), IsTwoPlex (cyclic n) (pair (offset j)) ∧
      (plexGraph (cyclic n) (pair (offset j))).Connected) ∧
    Pairwise (fun j k : Fin (n/2) => Disjoint (pair (offset j)) (pair (offset k))) := by
  refine ⟨fun _ => ⟨pair_plex _,pair_connected _⟩,?_⟩
  intro j k h
  apply disjoint_left.mpr
  intro x hx hy
  have hj := band j hx
  have hk := band k hy
  apply h
  apply Fin.ext
  dsimp only at hj hk
  omega

/-- Four disjoint near-transversals per disjoint pair of adjacent diagonals.
In particular, for even n this gives 2n disjoint near-transversals. -/
theorem packing (B : Blocks n) (hB : ∀ v, IsLatin (B v)) :
    IsLatin (binaryExtension (cyclic n) B) ∧
    ∃ T : Fin (n/2) × Fin 4 → Finset (Cell n),
      (∀ i, IsNearTransversal (binaryExtension (cyclic n) B) (T i)) ∧
      Pairwise (fun i j => Disjoint (T i) (T j)) := by
  classical
  have hw (j : Fin (n/2)) : move (offset j) (0,0) ∈ pair (offset j) :=
    mem_image_of_mem _ (mem_twoDiagonals.mpr (.inl rfl))
  obtain ⟨hp,hdis⟩ := plex_packing (n := n)
  choose S hS hd _ using fun j : Fin (n/2) =>
    exists_four_disjoint_blockNearTransversals (hp j).1 (hp j).2 (hw j) hB
  refine ⟨binaryExtension_isLatin (cyclic_isLatin n) hB,
    fun i => S i.1 i.2, ?_, ?_⟩
  · exact fun i => (hS i.1 i.2).isNearTransversal (hp i.1).1 (hw i.1) hB
  · rintro ⟨j,u⟩ ⟨k,v⟩ hne
    by_cases he : j = k
    · subst k
      exact hd j (show u ≠ v from fun e => hne (by rw [e]))
    · apply disjoint_left.mpr
      intro x hx hy
      exact disjoint_left.mp (hdis he) (mem_of_mem_erase ((hS j u).2.1 x hx))
        (mem_of_mem_erase ((hS k v).2.1 x hy))

#print axioms two_plex
#print axioms plex_packing
#print axioms packing

end CyclicPacking

import Conjectures.Asides.Xkcd2529Aligned

/-! # From packed tests to the histogram of the uniform walk -/

namespace MarbleWalk.Example

/-- A collinear triple, excluding the case where all four lie on the line. -/
def onlyTriple (i j k : ℕ) (w : Path) : Prop :=
  ¬ 4 ≤ maximum 4 4 w ∧ col (atMark w i) (atMark w j) (atMark w k)

instance (i j k : ℕ) (w : Path) : Decidable (onlyTriple i j k w) := by
  unfold onlyTriple col
  infer_instance

def weight (w : Path) : ℕ :=
  1 + 1000000000 * (if 3 ≤ maximum 4 4 w then 1 else 0) +
    1000000000000000000 * (if 4 ≤ maximum 4 4 w then 1 else 0) +
    1000000000000000000000000000 * (if onlyTriple 1 2 3 w then 1 else 0) +
    1000000000000000000000000000000000000 * (if onlyTriple 1 2 4 w then 1 else 0) +
    1000000000000000000000000000000000000000000000 * (if onlyTriple 1 3 4 w then 1 else 0) +
    1000000000000000000000000000000000000000000000000000000 * (if onlyTriple 2 3 4 w then 1 else 0)

noncomputable def value (q : Quad) : ℕ := by
  classical
  exact if fits q then weight (assemble q) else 0

private theorem mask_sum (P : Pair → Prop) [DecidablePred P] :
    mask P % 16383 = ∑ r ∈ pairs.toFinset, if P r then 1 else 0 := by
  rw [mask_pop P, Finset.sum_boole, Nat.cast_id]

private theorem tally_eq {l : Pair} (hl : l ∈ pairs) :
    tally l.1 l.2 = (pairs.map fun r => value (l,r)).sum := by
  classical
  have hn : pairs.Nodup := (walks_nodup 4).product (walks_nodup 4)
  rw [← List.sum_toFinset _ hn]
  by_cases il : inside l
  · have ha := (mem_pairs.mp hl).1
    rw [tally, ite_eq_left ((self_iff hl).mpr il)]
    dsimp only
    simp only [compatible hl, three_mask ha, four_mask ha, mask_not, t1_mask ha, t2_mask ha,
      t3_mask, t4_mask ha, mask_and, mask_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro r hr
    by_cases hr' : inside r ∧ apart l r
    · have hq : (l,r) ∈ admissible :=
        mem_admissible.mpr ⟨hl, List.mem_toFinset.mp hr, il, hr'⟩
      obtain ⟨e₁,e₂⟩ := alignment hq
      change hasThree l.1 r ↔ _ at e₁
      change hasFour l.1 r ↔ _ at e₂
      have hf : fits (l,r) := ⟨il,hr'⟩
      obtain ⟨h₁,h₂,h₃,h₄⟩ := triples hq
      simp only [value, hf, hr', weight, ite_true, true_and, e₁, e₂, onlyTriple, h₁, h₂, h₃, h₄]
    · have hf : ¬ fits (l,r) := fun h => hr' h.2
      simp [value, hf, hr']
  · have e : ¬ self l.1 l.2 = true := fun h => il ((self_iff hl).mp h)
    rw [tally, ite_eq_right e]
    symm
    apply Finset.sum_eq_zero
    intro r _
    exact ite_eq_right (show ¬fits (l,r) from fun h => il h.1)

private theorem sum_product {α β : Type} (s : List α) (t : List β) (f : α × β → ℕ) :
    ((s ×ˢ t).map f).sum = (s.map fun a => (t.map fun b => f (a,b)).sum).sum := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    have e : (a :: s) ×ˢ t = t.map (Prod.mk a) ++ s ×ˢ t := rfl
    rw [e, List.map_append, List.sum_append, List.map_map, ih, List.map_cons, List.sum_cons]
    rfl

theorem total_eq : total = ∑ w ∈ space 16, weight w := by
  have h : total = (pairs.map fun l => tally l.1 l.2).sum :=
    (sum_product blocks blocks (fun l => tally l.1 l.2)).symm
  have e : (pairs.map fun l => tally l.1 l.2) =
      pairs.map fun l => (pairs.map fun r => value (l,r)).sum :=
    List.map_congr_left fun _ hl => tally_eq hl
  rw [h, e, ← sum_product pairs pairs value]
  refine (List.sum_toFinset value grid_nodup).symm.trans ?_
  classical
  rw [← sum_assemble, admissible, Finset.sum_filter]
  exact Finset.sum_congr rfl fun _ _ => rfl

/-- Count the upper tails, keeping the arithmetic in natural numbers. -/
def tail (h : ℕ) : ℕ := ((space 16).filter fun w => h ≤ maximum 4 4 w).card

private theorem weighted_sum (s : Finset Path) :
    (∑ w ∈ s, weight w) =
      s.card + 1000000000 * (s.filter fun w => 3 ≤ maximum 4 4 w).card +
        1000000000000000000 * (s.filter fun w => 4 ≤ maximum 4 4 w).card +
        1000000000000000000000000000 * (s.filter (onlyTriple 1 2 3)).card +
        1000000000000000000000000000000000000 * (s.filter (onlyTriple 1 2 4)).card +
        1000000000000000000000000000000000000000000000 * (s.filter (onlyTriple 1 3 4)).card +
        1000000000000000000000000000000000000000000000000000000 * (s.filter (onlyTriple 2 3 4)).card := by
  simp only [weight, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id,
    Finset.sum_const, smul_eq_mul, mul_one]

def tripleCount (i j k : ℕ) := ((space 16).filter (onlyTriple i j k)).card

private theorem unpack {x y z a b c d : ℕ}
    (enc : x + 1000000000 * y + 1000000000000000000 * z +
      1000000000000000000000000000 * a +
      1000000000000000000000000000000000000 * b +
      1000000000000000000000000000000000000000000000 * c +
      1000000000000000000000000000000000000000000000000000000 * d =
      1705496000921336000922528001784000000240500005573860017245332)
    (hx : x ≤ 100000000) (hy : y ≤ x) (hz : z ≤ x)
    (ha : a ≤ x) (hb : b ≤ x) (hc : c ≤ x) :
    x = 17245332 ∧ y = 5573860 ∧ z = 240500 ∧
    a = 1784000 ∧ b = 922528 ∧ c = 921336 ∧ d = 1705496 := by omega

private theorem totals : (space 16).card = 17245332 ∧ tail 3 = 5573860 ∧ tail 4 = 240500 ∧
    tripleCount 1 2 3 = 1784000 ∧ tripleCount 1 2 4 = 922528 ∧
    tripleCount 1 3 4 = 921336 ∧ tripleCount 2 3 4 = 1705496 := by
  unfold tail tripleCount
  exact unpack ((weighted_sum (space 16)).symm.trans (total_eq.symm.trans reduced))
    space_bound (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)
    (Finset.card_filter_le _ _) (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)

theorem unpacked : (space 16).card = 17245332 ∧ tail 3 = 5573860 ∧ tail 4 = 240500 :=
  ⟨totals.1,totals.2.1,totals.2.2.1⟩

theorem triple_counts : tripleCount 1 2 3 = 1784000 ∧ tripleCount 1 2 4 = 922528 ∧
    tripleCount 1 3 4 = 921336 ∧ tripleCount 2 3 4 = 1705496 := totals.2.2.2

end MarbleWalk.Example

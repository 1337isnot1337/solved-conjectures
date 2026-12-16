module

public import Conjectures.MajorityRegular.ListPlans
public import Conjectures.MajorityRegular.Gains

/-!
# Weighted transfer at zero, five and fifteen marks
-/

@[expose] public section

namespace RegularMajority.ListBound
open Finset
open RegularMajority.Smooth (tally tally_cap edge)

noncomputable section
open scoped Classical

variable {V : Type*} [Fintype V] {b : Draw V} {A W : Finset V}
  {E F : Draw V → Prop} {x : V} {B : ℝ} {p : Plan} {k : ℕ}

/-- A hit releases every label in F. For a site outside W the same
draw also remains available when it was a miss. -/
def Moves (b : Draw V) (W : Finset V) (x : V) (E F : Draw V → Prop) : Prop :=
  (∀ c c', E c → c x = b x → outside {x} c c' → F c') ∧
  (x ∉ W → ∀ c, E c → F c)

def price (W : Finset V) (x : V) : ℝ := if x ∈ W then rho else 1

omit [Fintype V] in
lemma price_nn (W : Finset V) (x : V) : 0 ≤ price W x := by
  unfold price
  split
  · exact rhonn
  · exact zero_le_one

/-- Recursive mass bounds. Each site can use its own next event. -/
def Funded (b : Draw V) : ℕ → Finset V → Finset V → (Draw V → Prop) → ℝ → Prop
  | 0, _, _, E, B => mass E ≤ B
  | k+1, A, W, E, B => mass E ≤ B ∧
      ∀ x ∈ A, ∃ F, Moves b W x E F ∧
        Funded b k (A.erase x) (W.erase x) F (price W x * L * B)

def ticket (p : Plan) (k : ℕ) (A W : Finset V) (b : Draw V) (c : Draw V) (x : V) : ℝ :=
  if c x = b x then 3 * G p k (hits A b c - 1) - 2 * M p k (hits A b c - 1)
  else if x ∉ W then M p k (hits A b c) else 0

/-- Of three copies of the new weight, reserve M for each unchanged
alternative and distribute the rest to the original hit. -/
theorem ticket_bound (hx : x ∈ A) (h : Moves b W x E F) (p : Plan) (k : ℕ) :
    tally (fun c => ticket p k A W b c x) E ≤
      tally (fun c => G p k (hits (A.erase x) b c)) F := by
  let j := fun c => hits (A.erase x) b c
  let R := fun c => E (splice {x} b c)
  let f := fun c => (G p k (j c) - M p k (j c)) * mark (R c)
  have ind : ∀ c d : Draw V, (∀ y, y ≠ x → c y = d y) → f c = f d := by
    intro c d ho
    have e : j c = j d := by
      unfold j hits
      congr 1
      exact filter_congr fun y hy => by rw [ho y (mem_erase.mp hy).1]
    have v : splice {x} b c = splice {x} b d := by
      funext y
      by_cases hy : y = x <;> simp [splice,hy]
      exact ho y hy
    unfold f R
    rw [e,v]
  have rf (c : Draw V) (hc : R c) : F c := by
    apply h.1 _ _ hc (by simp [splice])
    intro y hy
    simp [splice,hy]
  conv_rhs => rw [← add_zero (tally _ _),← balanced x (b x) f ind]
  unfold tally
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro c _
  have e : hits A b c = if c x = b x then j c + 1 else j c := by
    conv_lhs => rw [← insert_erase hx, hits, filter_insert]
    by_cases he : c x = b x <;> simp [j,hits,he]
  have hm := Mnn p k (j c)
  have hg := Gnn p k (j c)
  have le := Mle p k (j c)
  change ticket _ _ _ _ _ _ _ * _ ≤ G p k (j c) * _ + _
  unfold ticket f
  rw [e]
  by_cases hc : c x = b x
  · have eq : R c ↔ E c := by
      have he : splice {x} b c = c := by
        funext y
        by_cases hy : y = x <;> simp [splice,hy,hc]
      simp [R,he]
    by_cases he : E c
    · simp [hc,eq,mark,he,rf c (eq.mpr he)]
      linarith
    · simp [hc,eq,mark,he]
      split <;> linarith
  · by_cases hr : R c
    · by_cases he : E c <;> by_cases hw : x ∉ W <;>
        simp [hc,hr,mark,rf c hr,he,hw] <;> linarith
    · by_cases hw : x ∉ W
      · by_cases he : E c
        · simpa [mark,hc,hr,hw,he,h.2 hw c he] using le
        · simpa [hc,hr,hw,he,mark] using mul_nonneg hg (mark_nn (F c))
      · simpa [hc,hr,hw,mark] using mul_nonneg hg (mark_nn (F c))

omit [Fintype V] in
lemma tickets (p : Plan) (k : ℕ) (b c : Draw V)
    (ha : A.card = 65+k) (hw : W.card ≤ p.hi) :
    (A.card : ℝ) * G p (k+1) (hits A b c) ≤
      (A.card : ℝ) * cash p (k+1) + ∑ x ∈ A, ticket p k A W b c x := by
  let D := (A.filter fun x => ¬c x = b x).filter fun x => x ∉ W
  have sub : A ⊆ (A.filter fun x => c x = b x) ∪ (W ∪ D) := by
    intro x hx
    by_cases h : c x = b x
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    apply mem_union_right
    by_cases h' : x ∈ W
    · exact mem_union_left _ h'
    exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hx,h⟩,h'⟩)
  have size := (card_le_card sub).trans (card_union_le _ _)
  have hi : 65+k - hits A b c - p.hi ≤ D.card := by
    have := card_union_le W D
    unfold hits
    omega
  unfold ticket
  rw [sum_ite,sum_ite,sum_const,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    smul_zero,add_zero,ha,← add_assoc]
  exact (grid_step p k _).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (Mnn _ _ _)))

omit [Fintype V] in
lemma sum_price (h : W ⊆ A) :
    ∑ x ∈ A, price W x = (A.card : ℝ) - W.card + W.card * rho := by
  have e : (A.filter fun x => x ∈ W) = W := by
    ext x
    exact mem_filter.trans ⟨fun h => h.2,fun hw => ⟨h hw,hw⟩⟩
  have hc := card_filter_add_card_filter_not (s := A) (fun x => x ∈ W)
  rw [e] at hc
  have hr := Nat.cast_inj (R := ℝ) |>.mpr hc
  rw [Nat.cast_add] at hr
  unfold price
  rw [sum_ite,e,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  linarith only [hr]

/-- Iterate the marked comparison. The lower width bound may decrease
by one at each step. For the upper bound the original width suffices. -/
theorem transfer_aux (hk : k ≤ 15) (ha : A.card = 64+k) (hw : W ⊆ A)
    (hl : p.lo ≤ W.card + (15-k)) (hu : W.card ≤ p.hi)
    (h : Funded b k A W E B) :
    tally (fun c => G p k (hits A b c)) E ≤ tariff p k * B := by
  induction k generalizing A W E B with
  | zero =>
    exact (tally_cap (H := (tariff p 0 : ℝ)) (fun _ => le_rfl) E).trans
      (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  | succ k ih =>
    rw [Funded] at h
    have hb := (mass_nn _).trans h.1
    have size : A.card = 65+k := by omega
    have step (x : V) (hx : x ∈ A) :
        tally (fun c => ticket p k A W b c x) E ≤
          tariff p k * (price W x * L * B) := by
      obtain ⟨F,mv,hf⟩ := h.2 x hx
      refine (ticket_bound hx mv p k).trans (ih (by omega) ?_ (erase_subset_erase x hw)
        ?_ (le_trans (card_le_card (erase_subset _ _)) hu) hf)
      · rw [card_erase_of_mem hx]; omega
      · by_cases he : x ∈ W
        · rw [card_erase_of_mem he]; omega
        · rw [erase_eq_of_notMem he]; omega
    have all := sum_le_sum step
    unfold tally at all
    rw [sum_comm,← mul_sum,← sum_mul,← sum_mul,sum_price hw] at all
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < A.card by rw [size]; positivity)
    have base : (A.card : ℝ) * (cash p (k+1) : ℝ) * mass E ≤
        (A.card : ℝ) * cash p (k+1) * B :=
      mul_le_mul_of_nonneg_left h.1 (by positivity)
    refine le_trans ?_ ((add_le_add base all).trans ?_)
    · unfold tally mass
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro c _
      rw [← sum_mul,← add_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (tickets p k b c size hu) (mark_nn _)
    · have wt := tariff_step p (k := k) (w := W.card) (by omega)
        ((card_le_card hw).trans size.le) (by omega)
      rw [size]
      linarith only [mul_le_mul_of_nonneg_right wt hb]

/-- For the 80-trial target, bound the transfer at one conflicting
occurrence by its own ordinary budget times 33.2 / 80. -/
theorem weighted_comparison (ha : A.card = 79) (hw : W ⊆ A)
    (h : Funded b 15 A W E B) :
    80 * tally (edge A b g) E ≤ factor * B := by
  obtain ⟨p,hl,hu,hp⟩ := select_plan W.card ((card_le_card hw).trans ha.le)
  have main := transfer_aux (p := p) le_rfl ha hw (by omega) hu h
  have hb : 0 ≤ B := by
    rw [Funded] at h
    exact (mass_nn _).trans h.1
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 10000 by norm_num)
  rw [← mul_assoc,← mul_assoc,show (10000:ℝ)*80 = 800000 by norm_num]
  refine le_trans ?_ (main.trans (mul_le_mul_of_nonneg_right (limit hp) hb))
  unfold tally edge
  rw [mul_sum]
  apply sum_le_sum
  intro c _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (initial hp _) (mark_nn _)

end
end RegularMajority.ListBound

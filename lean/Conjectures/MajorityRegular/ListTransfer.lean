module

public import Conjectures.MajorityRegular.ListPlans
public import Conjectures.MajorityRegular.Gains

/-!
# Weighted transfer at zero, five and fourteen marks
-/

@[expose] public section

namespace RegularMajority.ListBound
open Finset
open RegularMajority.Smooth (tally tally_cap edge)

/-! ## One-site comparison

A hit can be redrawn freely.
Outside W an unchanged miss is also available. The functions u and r
below may be any next weight and any reserve between zero and u.
-/

noncomputable section
open scoped Classical

variable {V : Type*} [Fintype V] {b : Draw V} {A W : Finset V}
  {E F : Draw V → Prop} {x : V} {B : ℝ} {p : Plan} {k m : ℕ}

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

/-- The next event may depend on which site is marked. -/
def Funded (b : Draw V) : ℕ → Finset V → Finset V → (Draw V → Prop) → ℝ → Prop
  | 0, _, _, E, B => mass E ≤ B
  | k+1, A, W, E, B => mass E ≤ B ∧
      ∀ x ∈ A, ∃ F, Moves b W x E F ∧
        Funded b k (A.erase x) (W.erase x) F (price W x * L * B)

def ticket (u r : ℕ → ℝ) (A W : Finset V) (b : Draw V) (c : Draw V) (x : V) : ℝ :=
  if c x = b x then 3 * u (hits A b c - 1) - 2 * r (hits A b c - 1)
  else if x ∉ W then r (hits A b c) else 0

/-- Sum over the three labels of one site. At a released hit reserve
r for each unchanged miss, leaving 3u - 2r for the hit itself. -/
theorem ticket_bound (hx : x ∈ A) (h : Moves b W x E F)
    (u r : ℕ → ℝ) (hr : ∀ j, 0 ≤ r j) (hu : ∀ j, r j ≤ u j) :
    tally (fun c => ticket u r A W b c x) E ≤
      tally (fun c => u (hits (A.erase x) b c)) F := by
  let j := fun c => hits (A.erase x) b c
  let R := fun c => E (splice {x} b c)
  let f := fun c => (u (j c) - r (j c)) * mark (R c)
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
  have hm := hr (j c)
  have hg := (hr (j c)).trans (hu (j c))
  have le := hu (j c)
  change ticket _ _ _ _ _ _ _ * _ ≤ u (j c) * _ + _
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
lemma tickets (m : ℕ) (p : Plan) (k : ℕ) (b c : Draw V)
    (ha : A.card = m-14+k) (hw : W.card ≤ p.hi) :
    (A.card : ℝ) * G m p (k+1) (hits A b c) ≤ (A.card : ℝ) * cash p (k+1) +
      ∑ x ∈ A, ticket (G m p k) (M m p k) A W b c x := by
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
  have hi : m-14+k - hits A b c - p.hi ≤ D.card := by
    have := card_union_le W D
    unfold hits
    omega
  unfold ticket
  rw [sum_ite,sum_ite,sum_const,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    smul_zero,add_zero,ha,← add_assoc]
  exact (grid_step m p k _).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (Nat.cast_nonneg _)))

omit [Fintype V] in
lemma sum_prices (h : W ⊆ A) (f : ℕ → ℝ) (B : ℝ) :
    ∑ x ∈ A, f (W.erase x).card * (price W x * L * B) =
      (W.card * (f (W.card-1) * rho) + ((A.card-W.card : ℕ) : ℝ) * f W.card) * L * B := by
  have e : (A.filter fun x => x ∈ W) = W := by
    ext x
    exact mem_filter.trans ⟨fun h => h.2,fun hw => ⟨h hw,hw⟩⟩
  have hc := card_filter_add_card_filter_not (s := A) (fun x => x ∈ W)
  rw [e] at hc
  have hd : (A.filter fun x => x ∉ W).card = A.card - W.card := by omega
  have eq (x : V) :
      f (W.erase x).card * (price W x * L * B) =
        if x ∈ W then f (W.card-1) * (rho*L*B) else f W.card * (L*B) := by
    by_cases hx : x ∈ W
    · simp [card_erase_of_mem hx,price,hx]
    · simp [price,hx]
  simp_rw [eq]
  rw [sum_ite,e,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,hd]
  ring

/-- Iterate the conditional comparison with the actual remaining width.
The initial width upper bound in the grid remains valid after erasures. -/
theorem transfer_aux (hm : 15 ≤ m) (ha : A.card = m-15+k) (hw : W ⊆ A)
    (hu : W.card ≤ p.hi) (h : Funded b k A W E B) :
    tally (fun c => G m p k (hits A b c)) E ≤ C m p k W.card * B := by
  induction k generalizing A W E B with
  | zero =>
    exact (tally_cap (H := C m p 0 W.card) (fun _ => le_rfl) E).trans
      (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  | succ k ih =>
    rw [Funded] at h
    have hb := (mass_nn _).trans h.1
    have size : A.card = m-14+k := by omega
    have step (x : V) (hx : x ∈ A) :
        tally (fun c => ticket (G m p k) (M m p k) A W b c x) E ≤
          C m p k (W.erase x).card * (price W x * L * B) := by
      obtain ⟨F,mv,hf⟩ := h.2 x hx
      refine (ticket_bound hx mv _ _ (fun _ => Nat.cast_nonneg _)
        (fun _ => Nat.cast_le.mpr (share_le _ _ _ _ _))).trans
        (ih ?_ (erase_subset_erase x hw) (le_trans (card_le_card (erase_subset _ _)) hu) hf)
      rw [card_erase_of_mem hx]
      omega
    have all := sum_le_sum step
    unfold tally at all
    rw [sum_comm,sum_prices hw] at all
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < A.card by exact_mod_cast (show 0 < A.card by omega))
    have base : (A.card : ℝ) * (cash p (k+1) : ℝ) * mass E ≤
        (A.card : ℝ) * cash p (k+1) * B :=
      mul_le_mul_of_nonneg_left h.1 (by positivity)
    refine le_trans ?_ ((add_le_add base all).trans ?_)
    · unfold tally mass
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro c _
      rw [← sum_mul,← add_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (tickets m p k b c size hu) (mark_nn _)
    · rw [size,← add_mul,← mul_assoc _ (C m p (k+1) W.card) B]
      exact mul_le_mul_of_nonneg_right (tariff_step m p k W.card (by omega)) hb

/-- The target is a pivotal row of length m. The event E is one
possible explanation of the missing alternative at the chosen site. -/
theorem weighted_comparison (hm : 77 ≤ m) (hm' : m ≤ 80) (ha : A.card = m-1)
    (hw : W ⊆ A) (h : Funded b 14 A W E B) :
    m * tally (edge A b (g m (threshold m))) E ≤ cap m * B := by
  have hw' := card_le_card hw
  obtain ⟨p,hp⟩ := select_plan hm hm' (show W.card < m by omega)
  have check := hp
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at check
  have main := transfer_aux (m := m) (by omega) (by omega) hw check.1.1 h
  have hb : 0 ≤ B := by
    rw [Funded] at h
    exact (mass_nn _).trans h.1
  have hl : C m p 14 W.card ≤ (10000:ℝ) * cap m := by
    unfold C
    exact_mod_cast check.1.2
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 10000 by norm_num)
  rw [← mul_assoc,← mul_assoc]
  refine le_trans ?_ (main.trans (mul_le_mul_of_nonneg_right hl hb))
  unfold tally edge
  rw [mul_sum]
  apply sum_le_sum
  intro c _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (initial hp _) (mark_nn _)

end

end RegularMajority.ListBound

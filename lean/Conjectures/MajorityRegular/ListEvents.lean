module

public import Conjectures.MajorityRegular.ListTransfer

/-!
# The weights of center and trial events
-/

@[expose] public section

namespace RegularMajority.ListBound
open Finset
open RegularMajority.Smooth (tally edge)

noncomputable section
open scoped Classical

variable {V I : Type*} [Fintype V] {t : Tests V I} {S : System V I}
  {n : ℕ} {A W U T : Finset V} {b : Draw V} {B B' : ℝ} {i : I}

lemma Funded.mono {k : ℕ} {E : Draw V → Prop}
    (h : Funded b k A W E B) (h' : B ≤ B') : Funded b k A W E B' := by
  induction k generalizing A W E B B' with
  | zero => exact le_trans (show mass E ≤ B from h) h'
  | succ k ih =>
    rw [Funded] at h ⊢
    refine ⟨h.1.trans h',fun x hx => ?_⟩
    obtain ⟨F,hm,hf⟩ := h.2 x hx
    exact ⟨F,hm,ih hf (mul_le_mul_of_nonneg_left h'
      (mul_nonneg (price_nn _ _) (zero_le_one.trans Lge)))⟩

lemma funded_empty (b : Draw V) (k : ℕ) (A W : Finset V) (hB : 0 ≤ B) :
    Funded b k A W (fun _ => False) B := by
  induction k generalizing A W B with
  | zero => simpa [Funded,mass,mark] using hB
  | succ k ih =>
    rw [Funded]
    refine ⟨by simpa [mass,mark] using hB,fun x _ => ?_⟩
    exact ⟨fun _ => False, ⟨by simp,by simp⟩,ih _ _
      (mul_nonneg (mul_nonneg (price_nn _ _) (zero_le_one.trans Lge)) hB)⟩

/-- U carries the fixed labels, T the trials and f the hit-count condition. -/
def watch (t : Tests V I) (i : I) (U T : Finset V) (f : ℕ → Prop)
    (S : System V I) (c : Draw V) : Prop :=
  fixedAt (t.word i) U c ∧ f (hits T (t.word i) c) ∧ accepts t 40 S c

def Opposes (b d : Draw V) (A R : Finset V) : Prop :=
  ∀ x ∈ A, x ∈ R → d x ≠ b x

omit [Fintype V] in
lemma erase_move {x : V} {R : System V I} (hx : x ∈ A) (hu : x ∉ U)
    (ho : Opposes b (t.word i) A (U ∪ T)) (ha : Aligned t b (∅ ∪ {x}) S R)
    (f : ℕ → Prop) :
    Moves b (A ∩ (U ∪ T)) x (watch t i U T f S) (watch t i U (T.erase x) f R) := by
  have key (c c' : Draw V) (hc : watch t i U T f S c)
      (h : outside {x} c c') (he : x ∈ T → c x ≠ t.word i x)
      (hr : accepts t 40 R c') : watch t i U (T.erase x) f R c' := by
    have e : hits (T.erase x) (t.word i) c' = hits T (t.word i) c := by
      unfold hits
      congr 1
      ext y
      by_cases ey : y = x
      · subst y
        by_cases ht : x ∈ T
        · simp [he ht]
        · simp [ht]
      · simp [ey,h y (by simpa using ey)]
    refine ⟨fun y hy => ?_,e.symm ▸ hc.2.1,hr⟩
    have hy' : y ≠ x := fun h => hu (h ▸ hy)
    exact (h y (by simpa using hy')).symm.trans (hc.1 y hy)
  constructor
  · intro c c' hc he h
    refine key c c' hc h (fun ht e => ho x hx (mem_union_right _ ht) (e.symm.trans he)) ?_
    apply accepts_after ha hc.2.2 (by simp [fixedAt]) (by simpa using h)
    intro y hy hn
    exact (hn ((mem_singleton.mp hy).symm ▸ he)).elim
  · intro hx' c hc
    refine key c c hc (fun _ _ => rfl) (fun ht => ?_) ?_
    · exact (hx' (mem_inter.mpr ⟨hx,mem_union_right _ ht⟩)).elim
    · exact accepts_after ha hc.2.2 (by simp [fixedAt]) (fun _ _ => rfl) (fun _ _ _ => rfl)

/-- The coefficient of a watched event depends only on the number of
trials removed. Its fixed sites are allowed in the set of other trials. -/
theorem funded_watch (ht : Limited t 40 82) (ih : Earlier t 40 weight n)
    (f : ℕ → Prop) (m : ℕ) (hB : 0 ≤ B)
    (bound : ∀ J ⊆ T, ∀ R, Fits t R → R.keys.card < n → i ∉ R.keys →
      mass (watch t i U J f R) ≤ B * rho^(m-J.card) * Z t 40 R)
    (hm : T.card ≤ m) (hf : Fits t S) (hn : S.keys.card < n) (hi : i ∉ S.keys)
    (ho : Opposes b (t.word i) A (U ∪ T)) (k : ℕ) :
    Funded b k A (A ∩ (U ∪ T)) (watch t i U T f S) (B * rho^(m-T.card) * Z t 40 S) := by
  induction k generalizing A T S with
  | zero => exact bound T Subset.rfl S hf hn hi
  | succ k rec =>
    rw [Funded]
    refine ⟨bound T Subset.rfl S hf hn hi,fun x hx => ?_⟩
    have nn := mul_nonneg (mul_nonneg (price_nn (A ∩ (U ∪ T)) x) (zero_le_one.trans Lge))
      (mul_nonneg (mul_nonneg hB (pow_nonneg rhonn (m-T.card))) (show 0 ≤ Z t 40 S from mass_nn _))
    by_cases hu : x ∈ U
    · refine ⟨fun _ => False,⟨?_,?_⟩,funded_empty _ _ _ _ nn⟩
      · intro c _ hc he _
        exact ho x hx (mem_union_left _ hu) ((hc.1 x hu).symm.trans he)
      · intro he
        exact (he (mem_inter.mpr ⟨hx,mem_union_left _ hu⟩)).elim
    obtain ⟨R,ha,hc⟩ := align_sites ht account ih hf hn.le b (∅ ∪ {x})
    have hz : Z t 40 R ≤ L * Z t 40 S := by simpa using hc
    refine ⟨_,erase_move hx hu ho ha f,?_⟩
    have hfit : Fits t R := fun j => (ha.active j).trans (hf j)
    have hsm := lt_of_le_of_lt (card_le_card ha.keys) hn
    have hsub := erase_subset x T
    have hi' : i ∉ R.keys := fun h => hi (ha.keys h)
    have ho' : Opposes b (t.word i) (A.erase x) (U ∪ T.erase x) :=
      fun y hy hr => ho y (mem_erase.mp hy).2 (union_subset_union_right hsub hr)
    have e : (A ∩ (U ∪ T)).erase x = A.erase x ∩ (U ∪ T.erase x) := by
      ext y
      by_cases h : y = x <;> simp [h]
    rw [e]
    refine (rec (fun J hj => bound J (hj.trans hsub)) ((card_le_card hsub).trans hm)
      hfit hsm hi' ho').mono ?_
    refine (mul_le_mul_of_nonneg_left hz (mul_nonneg hB (pow_nonneg rhonn _))).trans ?_
    by_cases h : x ∈ T
    · have eq : m - (T.erase x).card = m - T.card + 1 := by
        rw [card_erase_of_mem h]
        have := card_pos.mpr ⟨x,h⟩
        omega
      simp only [price,ite_eq_left (mem_inter.mpr ⟨hx,mem_union_right U h⟩),eq,pow_succ]
      exact le_of_eq (by ring)
    · simp only [price,show x ∉ A ∩ (U ∪ T) by simp [hu,h],ite_false,erase_eq_of_notMem h]
      exact le_of_eq (by ring)

theorem watched_cost (ht : Limited t 40 82) (ih : Earlier t 40 weight n)
    (f : ℕ → Prop) (m : ℕ) (hB : 0 ≤ B)
    (bound : ∀ J ⊆ T, ∀ R, Fits t R → R.keys.card < n → i ∉ R.keys →
      mass (watch t i U J f R) ≤ B * rho^(m-J.card) * Z t 40 R)
    (hm : T.card ≤ m) (hf : Fits t S) (hn : S.keys.card < n) (hi : i ∉ S.keys)
    (ho : Opposes b (t.word i) A (U ∪ T)) (hA : A.card = 79) :
    80 * tally (edge A b g) (watch t i U T f S) ≤ factor * (B * Z t 40 S) := by
  refine (weighted_comparison hA inter_subset_left (funded_watch ht ih f m hB
    bound hm hf hn hi ho 15)).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hB (pow_le_one₀ rhonn rho_one)) (mass_nn _)) fpos

/-- Shorter whole rows have the same exponential discount. -/
lemma whole_discount (ht : Limited t 40 82) (h : Controlled t 40 weight S)
    (hi : i ∉ S.keys) (hT : T ⊆ t.trials i) :
    mass (fun c => violation t 40 i T c ∧ accepts t 40 S c) ≤
      X * rho^(81-T.card) * Z t 40 S := by
  have pre : mass (fun c => violation t 40 i T c ∧ accepts t 40 S c) ≤
      (∑ m ∈ range T.card, weight m) * Z t 40 S := by
    induction T using Finset.induction_on with
    | empty => simp [violation,reaches,hits,mass,mark]
    | @insert u T hu ih =>
      obtain ⟨hu',hT'⟩ := insert_subset_iff.mp hT
      rw [card_insert_of_notMem hu,sum_range_succ,add_mul]
      refine le_trans ?_ (add_le_add (ih hT') (h i hi T hT' u hu' hu))
      apply mass_cover
      intro c hc
      exact (new_violation hu hc.1).imp (fun hh => ⟨hh,hc.2⟩) (fun hh => ⟨hh,hc.2⟩)
  refine pre.trans (mul_le_mul_of_nonneg_right ?_ (mass_nn _))
  have he : T.card ≤ 81 := (card_le_card hT).trans (ht.width i)
  cases e : T.card with
  | zero => simpa using mul_nonneg Xpos (pow_nonneg rhonn 81)
  | succ m =>
    have hm : m ≤ 80 := by omega
    rw [show 81-(m+1) = 80-m by omega]
    exact (discounts hm).2

lemma center_cost (ht : Limited t 40 82) (ih : Earlier t 40 weight n)
    (hT : T ⊆ t.trials i) (hf : Fits t S) (hn : S.keys.card < n) (hi : i ∉ S.keys)
    (ho : Opposes b (t.word i) A ({t.center i} ∪ T)) (hA : A.card = 79) :
    80 * tally (edge A b g) (fun c => violation t 40 i T c ∧ accepts t 40 S c) ≤
      factor * (X * Z t 40 S) := by
  have eq (J : Finset V) (R : System V I) :
      (fun c => violation t 40 i J c ∧ accepts t 40 R c) =
      watch t i {t.center i} J (fun j => 41 ≤ j) R := by
    funext c
    simp [watch,violation,fixedAt,reaches,and_assoc]
  rw [eq]
  refine watched_cost ht ih _ 81 Xpos ?_ ((card_le_card hT).trans (ht.width i)) hf hn hi ho hA
  intro J hj R hr hl hi'
  rw [← eq]
  exact whole_discount ht (ih R hr hl) hi' (hj.trans hT)

lemma trial_cost {v : V} (ht : Limited t 40 82) (ih : Earlier t 40 weight n)
    (hT : T ⊆ t.trials i) (hv : v ∈ t.trials i) (hv' : v ∉ T)
    (hf : Fits t S) (hn : S.keys.card < n) (hi : i ∉ S.keys)
    (ho : Opposes b (t.word i) A ({t.center i, v} ∪ T)) (hA : A.card = 79) :
    80 * tally (edge A b g) (fun c => pivot t 40 i T v c ∧ accepts t 40 S c) ≤
      factor * (Y * Z t 40 S) := by
  have eq (J : Finset V) (R : System V I) :
      (fun c => pivot t 40 i J v c ∧ accepts t 40 R c) =
      watch t i {t.center i,v} J (fun j => j = 40) R := by
    funext c
    simp only [watch,pivot,and_assoc,and_left_comm]
  have hm : T.card ≤ 80 := by
    have h : (insert v T).card ≤ 81 := (card_le_card (insert_subset hv hT)).trans (ht.width i)
    rw [card_insert_of_notMem hv'] at h
    omega
  rw [eq]
  refine watched_cost ht ih _ 80 Ypos ?_ hm hf hn hi ho hA
  intro J hj R hr hl hi'
  rw [← eq]
  exact (ih R hr hl i hi' J (hj.trans hT) v hv (fun h => hv' (hj h))).trans
    (mul_le_mul_of_nonneg_right (discounts ((card_le_card hj).trans hm)).1 (mass_nn _))

end
end RegularMajority.ListBound

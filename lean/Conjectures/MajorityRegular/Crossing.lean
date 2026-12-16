module

public import Conjectures.MajorityRegular.Shuffle

/-!
# Counting fixed, forbidden and free coordinates of a word
-/

@[expose] public section

namespace RegularMajority
noncomputable section
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] {d : Draw V} {T A E : Finset V} {P : Draw V → Prop}

def outside (A : Finset V) (c c' : Draw V) : Prop := ∀ x ∉ A, c x = c' x
def ignores (A : Finset V) (P : Draw V → Prop) : Prop :=
  ∀ c c', outside A c c' → (P c ↔ P c')
def fixedAt (d : Draw V) (A : Finset V) (c : Draw V) : Prop := ∀ x ∈ A, c x = d x
def failsAt (d : Draw V) (A : Finset V) (c : Draw V) : Prop := ∀ x ∈ A, c x ≠ d x
def mask (T : Finset V) (d c : Draw V) : Finset V := T.filter fun x => c x = d x

omit [Fintype V] in
lemma ignores_mono (h : ignores A P) (he : E ⊆ A) : ignores E P :=
  fun c c' h' => h c c' (fun x hx => h' x (fun hm => hx (he hm)))

omit [Fintype V] in
lemma ignores_var {v : V} (h : ignores (insert v A) P) (hv : v ∉ A)
    (q : V → Label → Prop) :
    ∀ c c' : Draw V, (∀ x, x ≠ v → c x = c' x) →
      (((∀ x ∈ A, q x (c x)) ∧ P c) ↔ ((∀ x ∈ A, q x (c' x)) ∧ P c')) := by
  intro c c' eq
  have ha : ∀ x ∈ A, c x = c' x := fun x hx => eq x (by rintro rfl; exact hv hx)
  have ho : outside (insert v A) c c' :=
    fun x hx => eq x (by rintro rfl; exact hx (mem_insert_self _ _))
  rw [h c c' ho]
  exact and_congr_left' (forall_congr' fun x => forall_congr' fun hx => by rw [ha x hx])

lemma mass_fixed (h : ignores A P) (d : Draw V) :
    (3:ℝ)^A.card * mass (fun c => fixedAt d A c ∧ P c) = mass P := by
  induction A using Finset.induction_on with
  | empty => simp [fixedAt]
  | @insert v A hv ih =>
    have step := mass_scoped (fun c => fixedAt d A c ∧ P c) v
      (ignores_var h hv (fun i a => a = d i)) (d v)
    have eq (c : Draw V) : fixedAt d (insert v A) c ↔ c v = d v ∧ fixedAt d A c := by
      simp [fixedAt]
    simp_rw [card_insert_of_notMem hv, pow_succ, mul_assoc, eq, and_assoc, step]
    exact ih (ignores_mono h (subset_insert _ _))

lemma mass_fails (h : ignores A P) (d : Draw V) :
    (3:ℝ)^A.card * mass (fun c => failsAt d A c ∧ P c) = 2^A.card * mass P := by
  induction A using Finset.induction_on with
  | empty => simp [failsAt]
  | @insert v A hv ih =>
    let Q := fun c => failsAt d A c ∧ P c
    have step := mass_scoped Q v (ignores_var h hv (fun i a => a ≠ d i)) (d v)
    have total : mass (fun c => c v = d v ∧ Q c) +
        mass (fun c => failsAt d (insert v A) c ∧ P c) = mass Q := by
      unfold mass
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro c _
      have he : (failsAt d (insert v A) c ∧ P c) ↔ c v ≠ d v ∧ Q c := by
        simp [failsAt,Q,and_assoc]
      simp only [he]
      by_cases hc : c v = d v <;> simp [mark,hc]
    have h' : 3 * mass (fun c => failsAt d (insert v A) c ∧ P c) = 2 * mass Q := by
      linarith only [step,total]
    rw [card_insert_of_notMem hv, pow_succ, pow_succ, mul_assoc, h', mul_left_comm _ 2]
    have hq : (3:ℝ)^A.card * mass Q = 2^A.card * mass P :=
      ih (ignores_mono h (subset_insert _ _))
    rw [hq]
    ring

/-- Replace some of the prescribed symbols by failures, freeing all the others. -/
lemma release (P Q : Draw V → Prop) (d : Draw V) (he : E ⊆ A)
    (hp : ∀ c, P c → fixedAt d A c)
    (hq : ∀ c c', P c → outside A c c' → failsAt d E c' → Q c') :
    (3:ℝ)^(A.card - E.card) * 2^E.card * mass P ≤ mass Q := by
  let F := fun c => P (splice A d c)
  have hf : ignores A F := by
    intro c c' h
    have eq : splice A d c = splice A d c' := by
      funext x
      by_cases hm : x ∈ A
      · simp [splice,hm]
      · simp [splice,hm,h x hm]
    simp only [F,eq]
  have h1 : (3:ℝ)^A.card * mass P ≤ mass F := by
    rw [← mass_fixed hf d]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mass_mono
    intro c hc
    have eq : splice A d c = c := by
      funext x
      by_cases hm : x ∈ A <;> simp [splice,hm]
      exact (hp c hc x hm).symm
    exact ⟨hp c hc, by simpa only [F,eq] using hc⟩
  have h2 : (2:ℝ)^E.card * mass F ≤ 3^E.card * mass Q := by
    rw [← mass_fails (ignores_mono hf he) d]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mass_mono
    rintro c ⟨hc,hf'⟩
    exact hq (splice A d c) c hf' (fun x hx => by simp [splice,hx]) hc
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 3^E.card by positivity)
  refine le_trans ?_ h2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
  rw [← mul_assoc, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (card_le_card he)]
  exact le_of_eq (by ring)

omit [Fintype V] in
lemma mask_iff (hr : A ⊆ T) (d c : Draw V) :
    mask T d c = A ↔ fixedAt d A c ∧ failsAt d (T \ A) c := by
  constructor
  · intro he
    constructor
    · intro x hx
      exact (mem_filter.mp (show x ∈ mask T d c from he.symm ▸ hx)).2
    · intro x hx hh
      obtain ⟨ht,ha⟩ := mem_sdiff.mp hx
      apply ha
      rw [← he]
      exact mem_filter.mpr ⟨ht,hh⟩
  · rintro ⟨h,h'⟩
    refine Subset.antisymm ?_ (fun x hx => mem_filter.mpr ⟨hr hx,h x hx⟩)
    intro x hx
    by_contra hne
    have hh := mem_filter.mp hx
    exact h' x (mem_sdiff.mpr ⟨hh.1,hne⟩) hh.2

lemma mass_mask (hr : A ⊆ T) (d : Draw V) :
    (3:ℝ)^T.card * mass (fun c => mask T d c = A) =
      2^(T.card-A.card) * spaceSize V := by
  have h : ignores A (failsAt d (T \ A)) := by
    intro c c' hc
    unfold failsAt
    exact forall_congr' fun x => forall_congr' fun hx => by rw [hc x (mem_sdiff.mp hx).2]
  have h1 := mass_fixed h d
  have h2 := mass_fails (A := T \ A) (P := fun _ => True) (by intros c c' _; rfl) d
  have eq : mass (fun _ : Draw V => True) = spaceSize V := by simp [mass,mark,spaceSize]
  simp only [and_true,eq] at h2
  simp_rw [mask_iff hr]
  conv_lhs => lhs; rw [← card_sdiff_add_card_eq_card hr, pow_add]
  rw [mul_assoc, h1, h2, card_sdiff_of_subset hr]

/-- Sum over a partition of a finite space by the value of a mask. -/
lemma mask_sum (T : Finset V) (d : Draw V) (P : Draw V → Prop) :
    (∑ R ∈ T.powerset, mass (fun c => mask T d c = R ∧ P c)) = mass P := by
  unfold mass
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  have hm : mask T d c ∈ T.powerset := mem_powerset.mpr (filter_subset _ _)
  rw [sum_eq_single_of_mem (mask T d c) hm]
  · simp
  · intro b _ h
    simp [mark, Ne.symm h]

end
end RegularMajority

/-!
# A crossing inequality for an exact number of matches

A subset D of d marked positions and the observed set R of successes
enclose some s-set precisely when |R| ≤ s ≤ |R ∪ D|. The factor below
counts such words, including the multiplicity of each failure.
-/

namespace RegularMajority
noncomputable section
open Finset
open scoped Classical

def crossingCount (m s d : ℕ) : ℝ :=
  3^d * ways (m-d) (s-d) - (ways m (s+1) : ℝ)

variable {V : Type*} [Fintype V] {b : Draw V} {T D I U R : Finset V} {s d : ℕ}

omit [Fintype V] in
lemma cross_alternative (T D : Finset V) (s : ℕ) (b c : Draw V) :
    crosses s (mask T b c) D ↔
      reaches (T \ D) b (s-D.card) c ∧ ¬reaches T b (s+1) c := by
  have h : (mask T b c ∪ D).card = (mask (T \ D) b c).card + D.card := by
    have hz : mask (T \ D) b c = mask T b c \ D := by
      ext x
      simp [mask, and_assoc, and_comm, and_left_comm]
    rw [hz, ← card_sdiff_add_card_eq_card (subset_union_right (s₁ := mask T b c) (s₂ := D))]
    simp
    congr 1
    ext x
    simp
    tauto
  change _ ↔ s-D.card ≤ (mask (T \ D) b c).card ∧ ¬s+1 ≤ (mask T b c).card
  unfold crosses
  omega

theorem cross_weight (hd : D ⊆ T) (s : ℕ) (b : Draw V) :
    (∑ R ∈ T.powerset, if crosses s R D then (2:ℝ)^(T.card-R.card) else 0) =
      crossingCount T.card s D.card := by
  let P := fun c => crosses s (mask T b c) D
  have hp : mass P + mass (reaches T b (s+1)) = mass (reaches (T \ D) b (s-D.card)) := by
    unfold mass
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro c _
    have hsub : reaches T b (s+1) c → reaches (T \ D) b (s-D.card) c := by
      intro h
      have h' := cross_alternative T D ((mask T b c).card) b c
      have h'' := (h'.mp ⟨le_rfl,card_le_card subset_union_left⟩).1
      change s+1 ≤ (mask T b c).card at h
      exact le_trans (Nat.sub_le_sub_right (by omega) _) h''
    by_cases h : reaches T b (s+1) c
    · simp [P,cross_alternative,h,hsub h,mark]
    · simp [P,cross_alternative,h,mark]
  have he : (3:ℝ)^T.card * mass P = crossingCount T.card s D.card * spaceSize V := by
    rw [eq_sub_of_add_eq hp, mul_sub, mass_reaches T b (s+1)]
    unfold crossingCount
    rw [sub_mul]
    congr 1
    conv_lhs => lhs; rw [← card_sdiff_add_card_eq_card hd, pow_add, mul_comm]
    rw [mul_assoc, mass_reaches, card_sdiff_of_subset hd, mul_assoc]
  apply mul_right_cancel₀ (space_pos V).ne'
  rw [← he, ← mask_sum T b P, mul_sum, sum_mul]
  apply sum_congr rfl
  intro R hr
  have eq (c : Draw V) : (mask T b c = R ∧ P c) ↔ (mask T b c = R ∧ crosses s R D) :=
    and_congr_right fun h => by simp [P,h]
  simp_rw [eq]
  by_cases hc : crosses s R D
  · simp only [hc,ite_true,and_true]
    exact (mass_mask (mem_powerset.mp hr) b).symm
  · simp [hc,mass,mark]

/-- Forcing U and the exact successes I can be undone by releasing U and
changing I minus R to any nonmatching symbols. -/
lemma release_middle (b : Draw V) (hu : Disjoint U T) (hi : I ⊆ T) (hr : R ⊆ I)
    (P Q : Draw V → Prop)
    (hq : ∀ c c', P c → fixedAt b U c → mask T b c = I →
      outside (U ∪ (I \ R)) c c' → Q c') :
    (3:ℝ)^U.card * 2^(T.card-R.card) *
        mass (fun c => mask T b c = I ∧ fixedAt b U c ∧ P c) ≤
      2^(T.card-I.card) * mass (fun c => mask T b c = R ∧ Q c) := by
  let E := I \ R
  let A := U ∪ E
  let F := fun c => mask T b c = I ∧ fixedAt b U c ∧ P c
  have ha : ∀ c, F c → fixedAt b A c := by
    rintro c ⟨hc,hc',_⟩ x hx
    rcases mem_union.mp hx with h|h
    · exact hc' x h
    · exact ((mask_iff hi b c).mp hc).1 x (mem_sdiff.mp h).1
  have hb : ∀ c c', F c → outside A c c' → failsAt b E c' → mask T b c' = R ∧ Q c' := by
    rintro c c' ⟨hc,hc',hp⟩ h hf
    refine ⟨?_, hq c c' hp hc' hc h⟩
    have eq (x : V) (hx : x ∈ T) (he : x ∉ E) : c x = c' x :=
      h x (fun h' => (mem_union.mp h').elim (fun hu' => disjoint_left.mp hu hu' hx) he)
    rw [mask_iff (hr.trans hi)]
    obtain ⟨h1,h2⟩ := (mask_iff hi b c).mp hc
    constructor
    · intro x hx
      rw [← eq x (hi (hr hx)) (fun h' => (mem_sdiff.mp h').2 hx)]
      exact h1 x (hr hx)
    · intro x hx
      obtain ⟨ht,hne⟩ := mem_sdiff.mp hx
      by_cases he : x ∈ E
      · exact hf x he
      · rw [← eq x ht he]
        exact h2 x (mem_sdiff.mpr ⟨ht, fun h' => he (mem_sdiff.mpr ⟨h',hne⟩)⟩)
  have bound := release F _ b (show E ⊆ A from subset_union_right) ha hb
  have hae : A.card - E.card = U.card := by
    have he : Disjoint U E := hu.mono_right (sdiff_subset.trans hi)
    rw [show A = U ∪ E from rfl,card_union_of_disjoint he,Nat.add_sub_cancel]
  rw [hae] at bound
  refine le_trans ?_ (mul_le_mul_of_nonneg_left bound (by positivity : (0:ℝ) ≤ 2^(T.card-I.card)))
  have hc : T.card-R.card = T.card-I.card + E.card := by
    rw [show E = I \ R from rfl,card_sdiff_of_subset hr]
    have := card_le_card hi
    have := card_le_card hr
    omega
  rw [hc,pow_add]
  unfold F
  exact le_of_eq (by ring)

lemma sum_pivotal (T U : Finset V) (b : Draw V) (P : Draw V → Prop) (s : ℕ) :
    (∑ I ∈ T.powersetCard s, mass (fun c => mask T b c = I ∧ fixedAt b U c ∧ P c)) =
    mass (fun c => hits T b c = s ∧ fixedAt b U c ∧ P c) := by
  unfold mass
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  by_cases h : hits T b c = s
  · have hm : mask T b c ∈ T.powersetCard s := mem_powersetCard.mpr ⟨filter_subset _ _,h⟩
    rw [sum_eq_single_of_mem (mask T b c) hm]
    · simp [h]
    · intro i _ hi
      simp [mark,Ne.symm hi]
  · simp only [h,false_and]
    rw [show mark False = 0 by simp [mark]]
    apply sum_eq_zero
    intro i hi
    have hn : mask T b c ≠ i := by
      rintro rfl
      exact h (mem_powersetCard.mp hi).2
    simp [mark,hn]

/-- The crossing estimate. The same relaxation Q(D) must work for every
matching pattern enclosed between the ordinary set and its union with D. -/
theorem crossing (b : Draw V) (hu : Disjoint U T) (hd : d ≤ T.card) (s : ℕ)
    (P : Draw V → Prop) (Q : Finset V → Draw V → Prop) (M : ℝ)
    (hQ : ∀ D ∈ T.powersetCard d, mass (Q D) ≤ M)
    (relax : ∀ D ∈ T.powersetCard d, ∀ c c', P c → fixedAt b U c →
      outside (U ∪ D) c c' →
      (∀ x ∈ D, c x ≠ b x → c x = c' x) → Q D c') :
    (3:ℝ)^U.card * crossingCount T.card s d *
      mass (fun c => hits T b c = s ∧ fixedAt b U c ∧ P c) ≤ layer T.card s * M := by
  let W := fun R : Finset V => (3:ℝ)^U.card * 2^(T.card-R.card)
  let G := fun D R => 2^(T.card-s) * mass (fun c => mask T b c = R ∧ Q D c)
  let B := fun I => mass (fun c => mask T b c = I ∧ fixedAt b U c ∧ P c)
  have key : ∀ D ∈ T.powersetCard d, ∀ R ∈ T.powerset,
      ∀ I ∈ T.powersetCard s, R ⊆ I → I ⊆ R ∪ D → W R * B I ≤ G D R := by
    intro D hD R _ I hi hr hsub
    obtain ⟨ht,hc⟩ := mem_powersetCard.mp hi
    have he : I \ R ⊆ D := fun x hx => (mem_union.mp (hsub (mem_sdiff.mp hx).1)).resolve_left
      (mem_sdiff.mp hx).2
    unfold W B G
    rw [← hc]
    -- At a newly marked success the replacement may use either alternative.
    apply release_middle b hu ht hr
    intro c c' hp hf hmask ho
    have change (x : V) (_hx : x ∈ D) (h : c x ≠ b x) : c x = c' x := by
      apply ho
      intro h'
      rcases mem_union.mp h' with hU|he'
      · exact h (hf _ hU)
      · exact h (((mask_iff ht b c).mp hmask).1 x (mem_sdiff.mp he').1)
    apply relax D hD c c' hp hf _ change
    · intro x hx
      exact ho x (fun hm => hx (union_subset_union_right he hm))
  have lhs : (∑ D ∈ T.powersetCard d, ∑ R ∈ T.powerset, if crosses s R D then W R else 0) =
      ((T.powersetCard d).card : ℝ) * (3^U.card * crossingCount T.card s d) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro D hD
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hD
    have count := cross_weight hs s b
    rw [hc] at count
    rw [← count,mul_sum]
    apply sum_congr rfl
    intro R _
    split <;> simp [W]
  have rhs : (∑ D ∈ T.powersetCard d, ∑ R ∈ T.powerset, G D R) ≤
      ((T.powersetCard d).card : ℝ) * (2^(T.card-s) * M) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro D hD
    unfold G
    rw [← mul_sum, mask_sum]
    exact mul_le_mul_of_nonneg_left (hQ D hD) (by positivity)
  have bound := (compare_layers T s d B W G
    (fun D R => mul_nonneg (by positivity) (mass_nn _))
    (by intro σ R; simp [W]) key).trans (mul_le_mul_of_nonneg_left rhs (by positivity))
  unfold B at bound
  rw [lhs, sum_pivotal, mul_assoc, mul_left_comm (T.card.choose s : ℝ)] at bound
  have hp : (0:ℝ) < (T.powersetCard d).card := by
    rw [card_powersetCard]
    exact_mod_cast Nat.choose_pos hd
  refine (le_of_mul_le_mul_left bound hp).trans ?_
  unfold layer
  push_cast
  exact le_of_eq (by ring)

end
end RegularMajority

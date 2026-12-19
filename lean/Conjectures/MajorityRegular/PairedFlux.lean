module

public import Conjectures.MajorityRegular.PairedSites

/-!
# Weighted gains and alignment with a pivot
-/

@[expose] public section

namespace RegularMajority.Paired
open Finset
open RegularMajority.Smooth (tally edge transfer_tally)
open RegularMajority.ListBound (g H)
noncomputable section
open scoped Classical

variable {V I : Type*} [Fintype V] {t : Tests V I} {S R D : System V I}
  {v x : V} {c : Draw V} {i : I} {n : ℕ} {A B U T : Finset V} {b : Draw V}

omit [Fintype V] in
lemma combine (h : Aligned t b A S R) (e : Aligned t b B R D) : Aligned t b (A ∪ B) S D := by
  refine ⟨e.keys.trans h.keys,fun j => (e.active j).trans (h.active j),?_⟩
  intro j hj x hx g
  rcases mem_union.mp hx with hx|hx
  · exact h.agree _ (e.keys hj) _ hx (g.imp_right (fun a => e.active j a))
  exact e.agree _ hj _ hx g

omit [Fintype V] in
lemma aligned_less (h : Aligned t b A S R) : Less R S := ⟨h.keys,h.active⟩

def marks (t : Tests V I) (S : System V I) (b : Draw V) (A : Finset V) :=
  remove t S (fun v a => v ∈ A ∧ a ≠ b v)

omit [Fintype V] in
lemma marked_align (t : Tests V I) (S : System V I) (b : Draw V) (A : Finset V) :
    Aligned t b A S (marks t S b A) := by
  have e : Less (marks t S b A) S := remove_le _ _ _
  refine ⟨e.keys,e.active,?_⟩
  intro i hi v hv h
  by_contra g
  rcases h with h|h
  · subst v; simp only [marks,remove,mem_filter] at hi; exact hi.2 ⟨hv,g⟩
  simp only [marks,remove,mem_filter] at h
  exact h.2 ⟨hv,g⟩

omit [Fintype V] in
lemma mark_insert (t : Tests V I) (S : System V I) (b : Draw V) (A : Finset V) (v : V) :
    marks t S b (insert v A) = suppress t (marks t S b A) v (opposition b v) := by
  unfold marks suppress remove
  rw [System.mk.injEq]
  constructor
  · ext i
    by_cases e : t.center i = v <;> simp only [mem_filter,opposition,mem_erase,mem_univ,
      mem_insert,e,true_or,and_true] <;> tauto
  funext i
  ext x
  by_cases e : x = v <;> simp only [mem_filter,opposition,mem_erase,mem_univ,
    mem_insert,e,true_or,and_true] <;> tauto

lemma marks_price (ht : Setup t) (ih : Prior t n) (hf : Fits t S) (hn : S.keys.card ≤ n)
    (b : Draw V) (cheap : ∀ x ∈ A, Cheap t S x) :
    Z t 38 (marks t S b A) ≤ L^A.card * Z t 38 S := by
  induction A using Finset.induction_on with
  | empty =>
    have e : marks t S b ∅ = S := by simp [marks,remove]
    simp [e]
  | @insert v A hv rec =>
    have e := aligned_less (marked_align t S b A)
    have p := site_prices ht ih (e.fits hf) ((card_le_card e.keys).trans hn)
      ((cheap v (mem_insert_self _ _)).down e)
    rw [mark_insert,card_insert_of_notMem hv,pow_succ',mul_assoc]
    exact (price_opp b p).trans (mul_le_mul_of_nonneg_left
      (rec (fun y hy => cheap y (mem_insert_of_mem hy))) (zero_le_one.trans Lge))

lemma flux_bound (ht : Setup t) (ih : Prior t n)
    (hf : Fits t S) (hn : S.keys.card ≤ n) (hT : T ⊆ t.trials i)
    (cheap : ∀ x ∈ T, Cheap t S x)
    (hm : 71 ≤ T.card) (hm' : T.card ≤ 76) (hv : v ∈ T) :
    T.card * (∑ c, flux T (t.word i) (g T.card 38) v c * mark (accepts t 38 S c)) ≤
      limit T.card * (L-1) * Z t 38 S := by
  let b := t.word i
  let R := suppress t S v (opposition b v)
  let M := meter hm hm' (card_erase_of_mem hv) b
  have ho : Conflict t M v (opposition b v) :=
    fun j h he y hy => ht.separate i j v (hT hv) h (mem_erase.mp he).1
      y (hT (mem_erase.mp hy).2)
  have e := charge_two ht ih hf hn (fun y hy => cheap y (mem_erase.mp hy).2)
    ho (opp_size b v).le (cheap v hv)
  have bound : T.card * (tally (edge (T.erase v) b (g T.card 38)) (accepts t 38 R) -
      tally (edge (T.erase v) b (g T.card 38)) (accepts t 38 S)) ≤
      limit T.card * (L-1) * Z t 38 S := by
    rw [mul_sub,sub_le_iff_le_add']
    simpa only [M,meter,tally,mul_assoc,mul_sum] using e
  have ha := align_opp t b v S
  rw [← empty_union ({v} : Finset V)] at ha
  refine le_trans (mul_le_mul_of_nonneg_left
    (transfer_tally hv b (fun j => ((long_row hm hm').2.1.bounds j).1)
      (accepts t 38 S) (accepts t 38 R) ?_ ?_) (Nat.cast_nonneg _)) bound
  · intro c hc
    exact (sup_le _ _ _ _).live hc
  · intro c hc
    apply accepts_after ha hc (by simp [fixedAt])
    · intro x hx
      have e : x ∉ ({v} : Finset V) := fun he => hx (mem_union_right _ he)
      simp [splice,e]
    · intro x hx he
      simp [splice,hx] at he

theorem long_rate (ht : Setup t) (ih : Prior t n)
    (hf : Fits t S) (hn : S.keys.card ≤ n) (hT : T ⊆ t.trials i)
    (cheap : ∀ x ∈ T, Cheap t S x)
    (hm : 71 ≤ T.card) (hm' : T.card ≤ 76) :
    ∑ c, rate T.card (g T.card 38) (hits T (t.word i) c) * mark (accepts t 38 S c) ≤
      (1 + limit T.card * (L-1)) * Z t 38 S := by
  simp_rw [rate_eq,add_mul,one_mul,sum_mul]
  rw [sum_add_distrib,sum_comm (s := univ) (t := T)]
  apply add_le_add le_rfl
  have h := sum_le_sum fun v (hv : v ∈ T) => flux_bound ht ih hf hn hT cheap hm hm' hv
  rw [← mul_sum,sum_const,nsmul_eq_mul] at h
  exact le_of_mul_le_mul_left h (by exact_mod_cast (show 0 < T.card by omega))

lemma usual_rate {a : ℕ → ℝ} {H : ℝ} (ht : Setup t) (ih : Prior t n)
    (hf : Fits t S) (hn : S.keys.card ≤ n) (A : Finset V) (b : Draw V)
    (cheap : ∀ x ∈ A, Cheap t S x) (hg : ∀ j, 0 ≤ a j ∧ a j ≤ H) :
    ∑ c, rate A.card a (hits A b c) * mark (accepts t 38 S c) ≤
      (1 + A.card * H * (L-1)) * Z t 38 S := by
  apply rate_cost A b hg (accepts t 38 S) L
  intro v hv
  have ha := align_opp t b v S
  rw [← empty_union ({v} : Finset V)] at ha
  refine ⟨_,price_opp b (site_prices ht ih hf hn (cheap v hv)),?_,?_⟩
  · intro c h
    exact (sup_le _ _ _ _).live h
  · intro c h
    apply accepts_after ha h (by simp [fixedAt])
    · intro x hx
      have e : x ∉ ({v} : Finset V) := fun hm => hx (mem_union_right _ hm)
      simp [splice,e]
    · intro x hx he
      simp [splice,hx] at he

end
end RegularMajority.Paired

namespace RegularMajority.Paired
open Finset
open RegularMajority.ListBound (g H)
noncomputable section
open scoped Classical

variable {V I : Type*} [Fintype V] {t : Tests V I} {S R : System V I}
  {v : V} {i : I} {n : ℕ} {U T : Finset V} {b : Draw V} {B : ℝ}

/-- The two forced sites have already been aligned at separate prices.
Only the additional marks need to be paid for here. -/
lemma apply_row {d : ℕ} {f : ℕ → ℝ} {H C : ℝ}
    (ht : Setup t) (ih : Prior t n)
    (hf : Fits t R) (hn : R.keys.card ≤ n)
    (ha : Aligned t b U S R) (cheap : ∀ x ∈ T, Cheap t R x)
    (hB : 0 ≤ B) (hz : Z t 38 R ≤ L * L0 * B)
    (hu : Disjoint U T) (hu' : U.card = 2)
    (hd : d ≤ T.card) (hs : d ≤ 38)
    (hpos : 0 < levelCount T.card 38) (p : Shift (T.card-d) (38-d) f H)
    (hr : 0 ≤ C)
    (cost : ∀ D ∈ T.powersetCard d, ∀ A, Fits t A → A.keys.card ≤ n →
      (∀ x ∈ T, Cheap t A x) →
      ∑ c, rate (T \ D).card f (hits (T \ D) b c) * mark (accepts t 38 A c) ≤
        C * Z t 38 A)
    (coeff : (layer T.card 38 : ℝ) * (C * (L^d * (L * L0))) ≤
      9 * levelCount T.card 38 * weight T.card) :
    mass (fun c => hits T b c = 38 ∧ fixedAt b U c ∧ accepts t 38 S c) ≤
      weight T.card * B := by
  apply le_of_mul_le_mul_left _ (show 0 < 9 * levelCount T.card 38 by positivity)
  rw [← mul_assoc _ (weight T.card)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right coeff hB)
  rw [show (9:ℝ) = 3^U.card by norm_num [hu'],mul_assoc _ _ B]
  apply weighted_crossing b hu hd hs p (accepts t 38 S)
    (fun D => accepts t 38 (marks t R b D))
  · intro D hD
    have e := aligned_less (marked_align t R b D)
    refine (cost D hD _ (e.fits hf) ((card_le_card e.keys).trans hn)
      (fun x hx => (cheap x hx).down e)).trans ?_
    obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hD
    have h := marks_price (A := D) ht ih hf hn b (fun x hx => cheap x (hsub hx))
    rw [hc] at h
    rw [mul_assoc C,mul_assoc (L^d)]
    exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hz
      (pow_nonneg (zero_le_one.trans Lge) d))) hr
  · intro D _ _ _ hc hfix ho he
    exact accepts_after (combine ha (marked_align _ _ _ _)) hc hfix ho he

theorem aligned_row (ht : Setup t) (ih : Prior t n)
    (hf : Fits t R) (hn : R.keys.card ≤ n) (hT : T ⊆ t.trials i)
    (hm : 38 ≤ T.card) (hm' : T.card ≤ 76)
    (ha : Aligned t (t.word i) U S R) (cheap : ∀ x ∈ T, Cheap t R x)
    (hB : 0 ≤ B) (hz : Z t 38 R ≤ L * L0 * B)
    (hu : Disjoint U T) (hu' : U.card = 2) :
    mass (fun c => hits T (t.word i) c = 38 ∧ fixedAt (t.word i) U c ∧ accepts t 38 S c) ≤
      weight T.card * B := by
  have hl := sub_nonneg.mpr Lge
  by_cases he : 71 ≤ T.card
  · obtain ⟨pos,p,coeff⟩ := long_row he hm'
    have ln := lnn T.card
    refine apply_row (d := 0) (C := 1 + limit T.card * (L-1))
      ht ih hf hn ha cheap hB hz hu hu' (Nat.zero_le _) (Nat.zero_le _) pos p
      (by positivity) ?_ (by simpa only [pow_zero,one_mul] using coeff)
    intro D hd A hf' hn' hc
    have e : D = ∅ := card_eq_zero.mp (mem_powersetCard.mp hd).2
    rw [e,sdiff_empty]
    exact long_rate ht ih hf' hn' hT hc he hm'
  · obtain ⟨pos,p,coeff⟩ := short_row hm (lt_of_not_ge he)
    have hp := (p.bounds 0).1.trans (p.bounds 0).2
    refine apply_row (d := 21) (C := 1 + ((T.card-21 : ℕ) : ℝ) * H (T.card-21) 17 * (L-1))
      ht ih hf hn ha cheap hB hz hu hu' (by omega) (by decide) pos p (by positivity) ?_ coeff
    intro D hd A hf' hn' cheap'
    obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hd
    have a := usual_rate ht ih hf' hn' (T \ D) (t.word i)
      (fun x hx => cheap' x (mem_sdiff.mp hx).1) p.bounds
    rw [card_sdiff_of_subset hsub,hc] at a ⊢
    exact a

end
end RegularMajority.Paired

module

public import Conjectures.MajorityRegular.PairedCosts

/-!
# Pricing one or more suppressions at a site
-/

@[expose] public section

namespace RegularMajority.Paired
open Finset
open RegularMajority.Smooth (tally tally_cover)
noncomputable section
open scoped Classical

variable {V I : Type*} [Fintype V] {t : Tests V I} {S R : System V I}
  {v x : V} {c : Draw V} {i j : I} {n : ℕ} {M : Meter V} {J : Finset I} {L' : Finset Label}

omit [Fintype V] in
lemma cleared (hc : accepts t 38 (suppress t S v L') c) : accepts t 38 (clear t S v) c := by
  have e : Less (clear t S v) (suppress t S v L') := by
    constructor
    · intro i hi
      exact sup_key.mpr ⟨(sup_key.mp hi).1,fun h => erase_center hi h.1⟩
    · intro i y hy
      exact sup_act.mpr ⟨(sup_act.mp hy).1,fun h =>
        erase_trial _ _ _ _ (h.1 ▸ hy)⟩
  exact e.live hc

omit [Fintype V] in
lemma from_clear (hc : accepts t 38 (clear t S v) c) (h : c v ∈ L') :
    accepts t 38 (suppress t S v L') c := by
  intro i hi g
  have no : t.center i ≠ v := by
    intro e
    have eq := g.1
    rw [e] at eq
    exact (sup_key.mp hi).2 ⟨e,eq ▸ h⟩
  apply hc i (sup_key.mpr ⟨(sup_key.mp hi).1,fun a => no a.1⟩)
  refine ⟨g.1,le_trans g.2 (card_le_card ?_)⟩
  intro x hx
  obtain ⟨ha,hb⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨sup_act.mpr ⟨(sup_act.mp ha).1,fun e => ?_⟩,hb⟩
  obtain ⟨rfl,_⟩ := e
  exact (sup_act.mp ha).2 ⟨rfl,hb ▸ h⟩

omit [Fintype V] in
lemma trim_eq (h : t.word i v ∈ L') :
    (suppress t S v L').active i = prev S i v := by
  ext x; simp [sup_act,prev,h,and_comm]

omit [Fintype V] in
lemma restrict_key (hc : accepts t 38 (suppress t S v L') c)
    (hi : i ∈ S.keys) (g : violation t 38 i (S.active i) c) :
    t.word i v ∈ L' ∧ (t.center i = v ∨ v ∈ S.active i) := by
  by_contra he
  have no : ¬(t.center i = v ∧ t.word i v ∈ L') :=
    fun h => he ⟨h.2,Or.inl h.1⟩
  have e : (suppress t S v L').active i = S.active i := by
    ext y
    rw [sup_act]
    exact ⟨And.left,fun hy => ⟨hy,fun h => he ⟨h.2,Or.inr (h.1 ▸ hy)⟩⟩⟩
  exact hc _ (sup_key.mpr ⟨hi,no⟩) (e.symm ▸ g)

omit [Fintype V] in
lemma cover (ht : Setup t) (hf : Fits t S) (hc : accepts t 38 (suppress t S v L') c) :
    accepts t 38 S c ∨ (∃ i ∈ centers t S v L', centerGain t S i c) ∨
      ∃ x ∈ tails t S v, activeGain t S v L' x c := by
  by_cases he : ∃ i ∈ S.keys, v ∈ S.active i ∧ violation t 38 i (S.active i) c
  · obtain ⟨i,hi,hv,g⟩ := he
    have h := (restrict_key hc hi g).1
    have hne : t.center i ≠ v := fun e => ht.loopless i (e.symm ▸ hf i hv)
    have no := hc i (sup_key.mpr ⟨hi,fun hh => hne hh.1⟩)
    rw [trim_eq h] at no
    have e : insert v (prev S i v) = S.active i := insert_erase hv
    have hp := (new_violation (show v ∉ prev S i v from notMem_erase _ _)
      (e.symm ▸ g : violation t 38 i (insert v (prev S i v)) c)).resolve_left no
    refine Or.inr (Or.inr ⟨t.center i,mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hv⟩,rfl⟩,
      i,mem_filter.mpr ⟨hi,rfl,hv,h⟩,hp,?_⟩)
    exact (clear_mono (show Less (excise S (preds t S v L' (t.center i))) S from
      ⟨sdiff_subset,fun _ => Subset.rfl⟩)).live (cleared hc)
  have at_v (i) (hi : i ∈ S.keys) (g : violation t 38 i (S.active i) c) :
      t.center i = v ∧ t.word i v ∈ L' ∧ c v = t.word i v := by
    obtain ⟨h,h'⟩ := restrict_key hc hi g
    have eq := h'.resolve_right (fun hv => he ⟨i,hi,hv,g⟩)
    exact ⟨eq,h,by simpa only [eq] using g.1⟩
  by_cases ha : accepts t 38 S c
  · exact Or.inl ha
  unfold accepts at ha
  push Not at ha
  obtain ⟨i,hi,g⟩ := ha
  obtain ⟨e,u,r⟩ := at_v i hi g
  refine Or.inr (Or.inl ⟨i,mem_filter.mpr ⟨hi,e,u⟩,g,?_⟩)
  intro j hj g'
  obtain ⟨hjs,hji⟩ := mem_sdiff.mp hj
  obtain ⟨e',_,r'⟩ := at_v j hjs g'
  exact ht.distinct j i (e'.trans e.symm) (fun h => hji (mem_singleton.mpr h)) v
    (r'.symm.trans r)

lemma tally_union {α : Type*} (M : Meter V) (K : Finset α) (E : α → Draw V → Prop)
    (z : ℝ) (h : ∀ i ∈ K, tally M.f (E i) ≤ z) :
    tally M.f (fun c => ∃ i ∈ K, E i c) ≤ K.card * z := by
  induction K using Finset.induction_on with
  | empty => simp [tally,mark]
  | @insert i K hi ih =>
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    refine le_trans (tally_cover M.nn ?_)
      (add_le_add (h i (mem_insert_self _ _)) (ih (fun j hj => h j (mem_insert_of_mem hj))))
    intro c e
    simpa only [exists_mem_insert] using e

lemma site_total (ht : Setup t) (ih : Prior t n) (hf : Fits t S) (hn : S.keys.card ≤ n)
    (cheap : ∀ x ∈ M.A, Cheap t S x) (ho : Conflict t M v L') (hl : L'.card ≤ 2)
    {r : ℝ} (p : 2*X*P + (tails t S v).card * (2*Y*P^2) ≤ r-1) :
    tally M.f (accepts t 38 (suppress t S v L')) ≤
    tally M.f (accepts t 38 S) + M.c * (r-1) * Z t 38 S := by
  have c := tally_union M (centers t S v L') (centerGain t S) _
    (fun _ h => center_bound ht ih hf hn cheap ho h)
  have a := tally_union M (tails t S v) (activeGain t S v L') _
    (fun x _ => active_bound ht ih hf hn cheap ho hl x)
  refine le_trans (tally_cover M.nn (fun _ h => cover ht hf h)) (add_le_add le_rfl ?_)
  refine le_trans (tally_cover M.nn (fun _ h => h)) ((add_le_add c a).trans ?_)
  have nn : 0 ≤ Z t 38 S := mass_nn _
  have pu := zero_le_one.trans Pge
  have cp : ((centers t S v L').card : ℝ) ≤ 2 := by exact_mod_cast (csize ht).trans hl
  have p' := mul_le_mul_of_nonneg_right cp
    (mul_nonneg M.cn (mul_nonneg (mul_nonneg Xpos pu) nn))
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p M.cn) nn
  linarith only [p',h]

lemma charge_two (ht : Setup t) (ih : Prior t n) (hf : Fits t S) (hn : S.keys.card ≤ n)
    (cheap : ∀ x ∈ M.A, Cheap t S x) (ho : Conflict t M v L') (hl : L'.card ≤ 2)
    (hc : Cheap t S v) :
    tally M.f (accepts t 38 (suppress t S v L')) ≤
    tally M.f (accepts t 38 S) + M.c * (L-1) * Z t 38 S := by
  refine site_total ht ih hf hn cheap ho hl (le_trans ?_ two_price.1)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
    (mul_nonneg (mul_nonneg (by norm_num) Ypos) (sq_nonneg P)))

lemma plain_conflict (t : Tests V I) (v : V) (L' : Finset Label) :
    Conflict t (plain V) v L' := by
  intro _ _ _ _ hx
  exact (notMem_empty _ hx).elim

lemma cost_two (ht : Setup t) (ih : Prior t n) (hf : Fits t S) (hn : S.keys.card ≤ n)
    (hl : L'.card ≤ 2) (hc : Cheap t S v) :
    Z t 38 (suppress t S v L') ≤ L * Z t 38 S := by
  have h := charge_two ht ih hf hn (fun _ h => (notMem_empty _ h).elim)
    (plain_conflict t v L') hl hc
  simp only [plain,tally,one_mul] at h
  unfold Z mass at *
  linarith only [h]

lemma cost_two0 (ht : Setup t) (ih : Prior t n) (hf : Fits t S) (hn : S.keys.card ≤ n)
    (v : V) (hl : L'.card ≤ 2) :
    Z t 38 (suppress t S v L') ≤ L0 * Z t 38 S := by
  have le : (tails t S v).card ≤ 78 := (card_le_card (tails_sub ht hf)).trans (ht.bound v)
  have h := site_total ht ih hf hn (fun _ h => (notMem_empty _ h).elim)
    (plain_conflict t v L') hl (le_trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (by exact_mod_cast le : ((tails t S v).card : ℝ) ≤ 78)
        (mul_nonneg (mul_nonneg (by norm_num) Ypos) (sq_nonneg P)))) two_price.2.1)
  simp only [plain,tally,one_mul] at h
  unfold Z mass at *
  linarith only [h]

end
end RegularMajority.Paired

namespace RegularMajority.Paired
open Finset
noncomputable section
open scoped Classical

variable {V I : Type*} [Fintype V] {t : Tests V I} {S R : System V I}
  {v x : V} {c : Draw V} {i j : I} {n : ℕ} {M : Meter V} {J : Finset I} {L' : Finset Label}

lemma single_cost (ht : Setup t) (ih : Prior t n) (hf : Fits t S) (hn : S.keys.card ≤ n)
    (hc : Cheap t S v) (hl : L'.card = 1) :
    Z t 38 (suppress t S v L') ≤ Counts.up 1 * Z t 38 S := by
  let U := centers t S v L'
  let J := S.keys.filter (fun i => v ∈ S.active i ∧ t.word i v ∈ L')
  have hU : U.card ≤ 1 := (csize ht).trans hl.le
  have inj : Set.InjOn t.center J := by
    obtain ⟨a,ha⟩ := card_eq_one.mp hl
    intro i hi j hj he
    have f (k) (hk : k ∈ J) : t.word k v = a := by
      simpa only [ha,mem_singleton] using (mem_filter.mp hk).2.2
    exact of_not_not fun h => ht.distinct i j he h v ((f i hi).trans (f j hj).symm)
  have hJ : J.card ≤ 77 := by
    rw [← card_image_of_injOn inj]
    apply le_trans _ hc
    apply card_le_card
    apply image_mono
    exact fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  let B := trim S v J
  have p : Z t 38 (excise B U) ≤ P^U.card * Z t 38 B :=
    RegularMajority.excise_cost ht.toLimited account (Earlier_of ih) (fits_trim hf v J) hn U
  have q : Z t 38 B ≤ Q^J.card * Z t 38 S :=
    RegularMajority.deactivate_cost ht.toLimited account (Earlier_of ih) hf hn v J
  have hp := zero_le_one.trans Pge
  have hq := zero_le_one.trans Qge
  have maxp : P^U.card * Q^J.card ≤ Counts.up 1 := by
    refine le_trans ?_ single_price
    exact mul_le_mul ((pow_le_pow_right₀ Pge hU).trans_eq (pow_one P))
      (pow_le_pow_right₀ Qge hJ) (pow_nonneg hq _) hp
  refine le_trans (mass_mono ?_) (p.trans ((mul_le_mul_of_nonneg_left q (pow_nonneg hp _)).trans ?_))
  · intro c ac i hi he
    obtain ⟨hs,hu⟩ := mem_sdiff.mp hi
    have key : i ∈ (suppress t S v L').keys :=
      sup_key.mpr ⟨hs,fun e => hu (mem_filter.mpr ⟨hs,e⟩)⟩
    apply ac i key
    refine ⟨he.1,he.2.trans (card_le_card (filter_subset_filter _ ?_))⟩
    intro y hy
    have hy' := (fits_trim (t := ⟨t.center,t.word,S.active⟩) (S := S)
      (fun _ => Subset.rfl) v J i) hy
    refine sup_act.mpr ⟨hy',fun e => ?_⟩
    have hi' : i ∈ J := mem_filter.mpr ⟨hs,e.1 ▸ hy',e.2⟩
    simp [B,trim,excise,hi',e.1] at hy
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right maxp (mass_nn _)

def except (a : Label) := (univ : Finset Label).erase a
lemma except_size (a : Label) : (except a).card = 2 := by
  rw [except,card_erase_of_mem (mem_univ _)]
  simp [Label]

lemma sum_clear (t : Tests V I) (S : System V I) (v : V) :
    2 * Z t 38 (clear t S v) + Z t 38 S ≤
    ∑ a : Label, Z t 38 (suppress t S v (except a)) := by
  unfold Z mass
  rw [mul_sum,← sum_add_distrib,sum_comm (s := (univ : Finset Label))]
  apply sum_le_sum
  intro c _
  let g := fun a => mark (accepts t 38 (suppress t S v (except a)) c)
  change _ ≤ ∑ a : Label, g a
  rw [← add_sum_erase _ g (mem_univ (c v))]
  have e (a : Label) : mark (accepts t 38 S c) ≤ g a := by
    by_cases h : accepts t 38 S c
    · simp [g,mark,h,(sup_le t S v (except a)).live h]
    simpa [mark,h] using (show 0 ≤ g a from mark_nn _)
  rw [add_comm]
  refine add_le_add (e _) ?_
  have k : ((univ : Finset Label).erase (c v)).card = 2 := except_size _
  conv_lhs => rw [← Nat.cast_ofNat (R := ℝ) (n := 2),← k,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro a ha
  by_cases h : accepts t 38 (clear t S v) c
  · have hr := from_clear (L' := except a) h (mem_erase.mpr ⟨(mem_erase.mp ha).1.symm,mem_univ _⟩)
    simp [g,mark,h,hr]
  simpa [mark,h] using (show 0 ≤ g a from mark_nn _)

lemma three_cost (t : Tests V I) (S : System V I) (v : V) {r : ℝ}
    (h : ∀ L' : Finset Label, L'.card ≤ 2 → Z t 38 (suppress t S v L') ≤ r * Z t 38 S) :
    2 * Z t 38 (clear t S v) + Z t 38 S ≤ 3 * (r * Z t 38 S) := by
  refine (sum_clear t S v).trans ?_
  have k := sum_le_sum (s := univ) (fun a _ => h (except a) (except_size a).le)
  simpa [Label] using k

lemma free0 (ht : Setup t) (ih : Prior t n) (hf : Fits t S) (hn : S.keys.card ≤ n) (v : V) :
    Z t 38 (clear t S v) ≤ K0 * Z t 38 S := by
  have h := three_cost t S v (fun _ h => cost_two0 ht ih hf hn v h)
  have hz : 0 ≤ Z t 38 S := mass_nn _
  unfold K0
  unfold L0 at h
  linarith only [h,hz]

lemma site_prices (ht : Setup t) (ih : Prior t n) (hf : Fits t S) (hn : S.keys.card ≤ n)
    (hc : Cheap t S v) : Priced t S v := by
  intro L'
  have h : L'.card ≤ 3 := by simpa [Label] using card_le_univ L'
  by_cases he : L'.card = 3
  · have e : L' = univ := eq_of_subset_of_card_le (subset_univ _) (by simp [he,Label])
    rw [he,e,show Counts.up 3 = K by norm_num [K,Counts.up]]
    change Z t 38 (clear t S v) ≤ _
    have g := three_cost t S v (fun _ h => cost_two ht ih hf hn h hc)
    unfold K
    unfold L at g
    linarith only [g]
  by_cases h1 : L'.card = 1
  · rw [h1]; exact single_cost ht ih hf hn hc h1
  rw [show Counts.up L'.card = L by norm_num [Counts.up,Counts.fee,L,he,h1]]
  exact cost_two ht ih hf hn (by omega) hc

end
end RegularMajority.Paired

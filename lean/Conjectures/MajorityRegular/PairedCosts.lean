module

public import Conjectures.MajorityRegular.PairedOverlap

/-!
# Dropping rows and advancing the survival test
-/

@[expose] public section

namespace RegularMajority.Paired
open Finset
open RegularMajority.ListBound (Opposes)
open RegularMajority.Smooth (tally tally_cover)
noncomputable section
open scoped Classical
variable {V I : Type*} [Fintype V] {t : Tests V I} {S R : System V I} {v : V} {i j : I}
  {n : ℕ} {A U T D : Finset V} {M : Meter V}

def Away (t : Tests V I) (M : Meter V) (i : I) :=
  Opposes M.b (t.word i) M.A (insert (t.center i) (t.trials i))

omit [Fintype V] in
lemma prior_size (e : Less R S) (h : S.keys.card < n) : R.keys.card < n :=
  lt_of_le_of_lt (card_le_card e.keys) h

omit [Fintype V] in
lemma prev_length (ht : Setup t) (h : T ⊆ t.trials i) (hv : v ∈ t.trials i) (hne : v ∉ T) :
    T.card ≤ 76 := by
  have a : (insert v T).card ≤ 77 := (card_le_card (insert_subset hv h)).trans (ht.width i)
  rw [card_insert_of_notMem hne] at a
  omega

omit [Fintype V] in
lemma same_prev (ht : Setup t) (h : T ⊆ t.trials i) (hv : v ∈ t.trials i) (hne : v ∉ T)
    (hm : T.card = 76) : T = (ht.row (t.center i)).erase v := by
  have e : insert v T = ht.row (t.center i) := by
    refine eq_of_subset_of_card_le ((insert_subset hv h).trans (ht.subset i)) ?_
    rw [card_insert_of_notMem hne,ht.length,hm]
  rw [← e,erase_insert hne]

lemma whole_discount (ht : Setup t) (h : Controlled t 38 weight S)
    (hi : i ∉ S.keys) (hT : T ⊆ t.trials i) :
    mass (fun c => violation t 38 i T c ∧ accepts t 38 S c) ≤
      X * rho^(77-T.card) * Z t 38 S := by
  have pre : mass (fun c => violation t 38 i T c ∧ accepts t 38 S c) ≤
      (∑ m ∈ range T.card, weight m) * Z t 38 S := by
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
  have he : T.card ≤ 77 := (card_le_card hT).trans (ht.width i)
  cases e : T.card with
  | zero => simpa using mul_nonneg Xpos (pow_nonneg rhonn 77)
  | succ m =>
    have hm : m ≤ 76 := by omega
    rw [show 77-(m+1) = 76-m by omega]
    exact (discounts hm).2.1

lemma center_charge (ht : Setup t) (ih : Prior t n)
    (hT : T ⊆ t.trials i) (hf : Fits t S) (hn : S.keys.card < n) (hi : i ∉ S.keys)
    (cheap : ∀ x ∈ M.A, Cheap t S x) (ho : Away t M i) :
    tally M.f (fun c => violation t 38 i T c ∧ accepts t 38 S c) ≤ M.c * (X * Z t 38 S) := by
  have eq (D : Finset V) (R : System V I) :
      (fun c => violation t 38 i D c ∧ accepts t 38 R c) =
      watch t {i} {t.center i} D (fun j => 39 ≤ j) R := by
    funext c
    simp [watch,violation,fixedAt,reaches]
  rw [eq]
  have hop : ∀ l ∈ ({i} : Finset I),
      Opposes M.b (t.word l) M.A ({t.center i} ∪ T) := by
    intro l hl
    rw [mem_singleton] at hl
    subst l
    rw [singleton_union]
    exact fun x hx hh => ho x hx (insert_subset_insert _ hT hh)
  refine watch_charge ih M id (fun _ _ _ _ h => h) _ 77 Xpos ?_
    ((card_le_card hT).trans (ht.width i)) hf hn cheap hop
  intro D hd R hr
  rw [id_eq,← eq]
  exact whole_discount ht (ih R (hr.fits hf) (prior_size hr hn)).ctrl
    (fun h => hi (hr.keys h)) (hd.trans hT)

lemma trial_charge (ih : Prior t n)
    (hT : T ⊆ t.trials i) (hv : v ∈ t.trials i) (hv' : v ∉ T)
    (hf : Fits t S) (hn : S.keys.card < n) (hi : i ∉ S.keys)
    (cheap : ∀ x ∈ M.A, Cheap t S x) (ho : Away t M i)
    {B : ℝ} (m : ℕ) (hB : 0 ≤ B) (hm : T.card ≤ m)
    (bound : ∀ d ≤ m, boost * weight d ≤ B * rho^(m-d)) :
    tally M.f (strongEvent t S i T v) ≤ M.c * (B * Z t 38 S) := by
  have eq (D : Finset V) (R : System V I) :
      strongEvent t R i D v =
      watch t {i} {t.center i,v} D (fun j => j = 38) (clear t R v) := by
    funext c
    simp [strongEvent,pivot,watch,and_comm]
  have hop : ∀ l ∈ ({i} : Finset I),
      Opposes M.b (t.word l) M.A ({t.center i,v} ∪ T) := by
    intro l hl
    rw [mem_singleton] at hl
    subst l
    intro x hx h
    apply ho x hx
    rw [show ({t.center i,v} : Finset V) ∪ T = insert (t.center i) (insert v T) by
      ext; simp] at h
    exact insert_subset_insert _ (insert_subset hv hT) h
  rw [eq]
  refine watch_charge ih M (fun R => clear t R v) (fun _ _ _ _ e => clear_align v e)
    _ m hB ?_ hm hf hn cheap hop
  intro D hd R hr
  rw [← eq]
  exact ((ih R (hr.fits hf) (prior_size hr hn)).strong i (fun h => hi (hr.keys h)) D
    (hd.trans hT) v hv (fun h => hv' (hd h))).trans
    (mul_le_mul_of_nonneg_right (bound _ ((card_le_card hd).trans hm)) (mass_nn _))

lemma max_charge (ht : Setup t) (ih : Prior t n)
    (hT : T ⊆ t.trials i) (hv : v ∈ t.trials i) (hv' : v ∉ T)
    (hf : Fits t S) (hn : S.keys.card < n) (hi : i ∉ S.keys)
    (cheap : ∀ x ∈ M.A, Cheap t S x) (ho : Away t M i) :
    tally M.f (strongEvent t S i T v) ≤ M.c * (boost * W * Z t 38 S) := by
  refine trial_charge ih hT hv hv' hf hn hi cheap ho 76 (mul_nonneg bnn Wpos)
    (prev_length ht hT hv hv') (fun d hd => ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (discounts hd).1 bnn

lemma short_charge (ih : Prior t n)
    (hT : T ⊆ t.trials i) (hv : v ∈ t.trials i) (hv' : v ∉ T)
    (hf : Fits t S) (hn : S.keys.card < n) (hi : i ∉ S.keys)
    (cheap : ∀ x ∈ M.A, Cheap t S x) (ho : Away t M i) (hm : T.card ≤ 75) :
    tally M.f (strongEvent t S i T v) ≤ M.c * (Y * rho * Z t 38 S) := by
  refine trial_charge ih hT hv hv' hf hn hi cheap ho 75 (mul_nonneg Ypos rhonn)
    hm (fun d hd => ?_)
  rw [mul_assoc,← pow_succ',show 75-d+1 = 76-d by omega]
  exact (discounts (show d ≤ 76 by omega)).2.2 (by omega)

lemma joint_discount (h : Safe t S) (hi : i ∉ S.keys) (hj : j ∉ S.keys)
    (ne : i ≠ j) (hc : t.center i = t.center j) (ha : T ⊆ t.trials i) (hb : T ⊆ t.trials j)
    (hv : v ∈ t.trials i) (hw : v ∈ t.trials j) (hv' : v ∉ T) (hm : T.card ≤ 76) :
    mass (joint t S i j T v) ≤ 2 * Y * rho^(76-T.card) * Z t 38 S := by
  by_cases e : T.card = 76
  · rw [e,Nat.sub_self,pow_zero,mul_one]
    exact h.pair i j hi hj ne hc T ha hb v hv hw hv' e
  have le := mul_le_mul_of_nonneg_right ((discounts hm).2.2 e) (show 0 ≤ Z t 38 S from mass_nn _)
  refine le_trans ?_ ((add_le_add (h.strong i hi T ha v hv hv') (h.strong j hj T hb v hw hv')).trans ?_)
  · apply mass_cover
    intro c hc'
    exact hc'.1.imp (fun p => ⟨p,hc'.2⟩) (fun p => ⟨p,hc'.2⟩)
  linarith only [le]

lemma joint_charge (ih : Prior t n) (hf : Fits t S) (hn : S.keys.card < n)
    (hi : i ∉ S.keys) (hj : j ∉ S.keys) (ne : i ≠ j) (hc : t.center i = t.center j)
    (ha : T ⊆ t.trials i) (hb : T ⊆ t.trials j)
    (hv : v ∈ t.trials i) (hw : v ∈ t.trials j) (hv' : v ∉ T) (hm : T.card = 76)
    (cheap : ∀ x ∈ M.A, Cheap t S x) (hoa : Away t M i) (hob : Away t M j) :
    tally M.f (joint t S i j T v) ≤ M.c * (2 * Y * Z t 38 S) := by
  have eq (D : Finset V) (R : System V I) :
      joint t R i j D v =
      watch t {i,j} {t.center i,v} D (fun j => j = 38) (clear t R v) := by
    funext c
    simp [joint,pivot,watch,hc,and_comm]
  have hop : ∀ l ∈ ({i,j} : Finset I), Opposes M.b (t.word l) M.A ({t.center i,v} ∪ T) := by
    rw [show ({t.center i,v} : Finset V) ∪ T = insert (t.center i) (insert v T) by
      ext; simp]
    intro l hl x hx e
    simp only [mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl
    · exact hoa x hx (insert_subset_insert _ (insert_subset hv ha) e)
    · rw [hc] at e
      exact hob x hx (insert_subset_insert _ (insert_subset hw hb) e)
  rw [eq]
  refine watch_charge ih M (fun R => clear t R v) (fun _ _ _ _ e => clear_align v e)
    _ 76 (by have := Ypos; positivity) ?_ hm.le hf hn cheap hop
  intro D hd R hr
  rw [← eq]
  exact joint_discount (ih R (hr.fits hf) (prior_size hr hn))
    (fun h => hi (hr.keys h)) (fun h => hj (hr.keys h)) ne hc
    (hd.trans ha) (hd.trans hb) hv hw (fun h => hv' (hd h)) ((card_le_card hd).trans hm.le)

end
end RegularMajority.Paired

/-! Direct charging for a site. Group pivotal events by predecessor.
When both rows are full their previous sets agree. -/
namespace RegularMajority.Paired
open Finset
open RegularMajority.Smooth (tally tally_cover tally_mono)
noncomputable section
open scoped Classical

variable {V I : Type*} [Fintype V] {t : Tests V I} {S R : System V I} {v x : V}
  {i j : I} {n : ℕ} {A U T D : Finset V} {M : Meter V} {J : Finset I} {L' : Finset Label}

def centers (t : Tests V I) (S : System V I) (v : V) (L' : Finset Label) :=
  S.keys.filter (fun i => t.center i = v ∧ t.word i v ∈ L')

def preds (t : Tests V I) (S : System V I) (v : V) (L' : Finset Label) (x : V) :=
  S.keys.filter (fun i => t.center i = x ∧ v ∈ S.active i ∧ t.word i v ∈ L')

omit [Fintype V] in
lemma rows_card (ht : Setup t) (h : ∀ i ∈ J, t.center i = x ∧ t.word i v ∈ L') :
    J.card ≤ L'.card := by
  let f := fun i => t.word i v
  have inj : Set.InjOn f J := by
    intro i hi j hj eq
    exact of_not_not fun ne => ht.distinct i j ((h i hi).1.trans (h j hj).1.symm) ne v eq
  rw [← card_image_of_injOn inj]
  exact card_le_card (image_subset_iff.mpr fun i hi => (h i hi).2)

omit [Fintype V] in
lemma csize (ht : Setup t) : (centers t S v L').card ≤ L'.card :=
  rows_card ht (x := v) (v := v) (fun _ hi => (mem_filter.mp hi).2)

omit [Fintype V] in
lemma psize (ht : Setup t) : (preds t S v L' x).card ≤ L'.card :=
  rows_card ht (x := x) (v := v) (fun _ hi =>
    ⟨(mem_filter.mp hi).2.1,(mem_filter.mp hi).2.2.2⟩)

def prev (S : System V I) (i : I) (v : V) := (S.active i).erase v

def bunch (t : Tests V I) (S R : System V I) (v : V) (J : Finset I) (c : Draw V) :=
  ∃ i ∈ J, strongEvent t R i (prev S i v) v c

lemma one_short (ht : Setup t) (ih : Prior t n) (hf : Fits t R) (hn : R.keys.card < n)
    (cheap : ∀ x ∈ M.A, Cheap t R x) (hi : i ∉ R.keys) (hj : j ∉ R.keys)
    (hai : v ∈ S.active i) (haj : v ∈ S.active j)
    (hoa : Away t M i) (hob : Away t M j) (hs : Fits t S)
    (hm : (prev S j v).card ≤ 75) :
    tally M.f (bunch t S R v {i,j}) ≤ M.c * (2 * Y * Z t 38 R) := by
  have h1 := max_charge ht ih ((erase_subset v _).trans (hs i)) (hs i hai)
    (notMem_erase _ _) hf hn hi cheap hoa
  have h2 := short_charge ih ((erase_subset v _).trans (hs j)) (hs j haj)
    (notMem_erase _ _) hf hn hj cheap hob hm
  refine le_trans (tally_cover M.nn ?_) ((add_le_add h1 h2).trans ?_)
  · intro c hc
    simpa [bunch,prev] using hc
  · have e := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right two_price.2.2 (show 0 ≤ Z t 38 R from mass_nn _)) M.cn
    linarith only [e]

lemma two_rows (ht : Setup t) (ih : Prior t n) (hf : Fits t R) (hn : R.keys.card < n)
    (cheap : ∀ x ∈ M.A, Cheap t R x) (hi : i ∉ R.keys) (hj : j ∉ R.keys)
    (hai : v ∈ S.active i) (haj : v ∈ S.active j)
    (hoa : Away t M i) (hob : Away t M j) (hs : Fits t S)
    (ne : i ≠ j) (hc : t.center i = t.center j) :
    tally M.f (bunch t S R v {i,j}) ≤ M.c * (2 * Y * Z t 38 R) := by
  have a : prev S i v ⊆ t.trials i := (erase_subset _ _).trans (hs i)
  have b : prev S j v ⊆ t.trials j := (erase_subset _ _).trans (hs j)
  have hvi := hs i hai
  have hvj := hs j haj
  have la := prev_length ht a hvi (notMem_erase _ _)
  have lb := prev_length ht b hvj (notMem_erase _ _)
  by_cases ea : (prev S i v).card = 76
  · by_cases eb : (prev S j v).card = 76
    · have e : prev S i v = prev S j v := by
        rw [same_prev ht a hvi (notMem_erase _ _) ea,
          same_prev ht b hvj (notMem_erase _ _) eb,hc]
      rw [← e] at b
      refine le_trans (tally_mono M.nn ?_)
        (joint_charge ih hf hn hi hj ne hc a b hvi hvj (notMem_erase _ _) ea cheap hoa hob)
      intro c h
      obtain ⟨l,hl,g,hc'⟩ := h
      refine ⟨?_,hc'⟩
      simp only [mem_insert,mem_singleton] at hl
      rcases hl with rfl|rfl
      · exact Or.inl g
      · rw [e]; exact Or.inr g
    exact one_short ht ih hf hn cheap hi hj hai haj hoa hob hs (by omega)
  rw [pair_comm]
  exact one_short ht ih hf hn cheap hj hi haj hai hob hoa hs (by omega)

lemma row_group (ht : Setup t) (ih : Prior t n) (hf : Fits t R) (hn : R.keys.card < n)
    (cheap : ∀ x ∈ M.A, Cheap t R x) (hs : Fits t S)
    (all : ∀ i ∈ J, i ∉ R.keys ∧ t.center i = x ∧ v ∈ S.active i ∧ Away t M i)
    (hj : J.card ≤ 2) :
    tally M.f (bunch t S R v J) ≤ M.c * (2 * Y * Z t 38 R) := by
  rcases (show J.card = 0 ∨ J.card = 1 ∨ J.card = 2 by omega) with a|a|a
  · have h := mul_nonneg M.cn (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) Ypos)
      (show 0 ≤ Z t 38 R from mass_nn _))
    simpa [card_eq_zero.mp a,bunch,tally,mark] using h
  · obtain ⟨i,rfl⟩ := card_eq_one.mp a
    obtain ⟨hi,_,hv,ho⟩ := all i (mem_singleton_self i)
    have h := max_charge ht ih ((erase_subset v _).trans (hs i)) (hs i hv)
      (notMem_erase _ _) hf hn hi cheap ho
    have e : boost * W ≤ 2 * Y := by norm_num [boost,W,Y]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right e (show 0 ≤ Z t 38 R from mass_nn _)) M.cn)
    have e : bunch t S R v {i} = strongEvent t R i ((S.active i).erase v) v := by
      funext u; simp [bunch,prev]
    rwa [e]
  obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp a
  obtain ⟨hi,ei,hai,hoa⟩ := all i (by simp)
  obtain ⟨hj,ej,haj,hob⟩ := all j (by simp)
  exact two_rows ht ih hf hn cheap hi hj hai haj hoa hob hs ne (ei.trans ej.symm)

def activeGain (t : Tests V I) (S : System V I) (v : V) (L' : Finset Label) (x : V) :=
  bunch t S (excise S (preds t S v L' x)) v (preds t S v L' x)

def centerGain (t : Tests V I) (S : System V I) (i : I) (c : Draw V) :=
  violation t 38 i (S.active i) c ∧ accepts t 38 (excise S {i}) c

def Conflict (t : Tests V I) (M : Meter V) (v : V) (L' : Finset Label) :=
  ∀ i, v ∈ insert (t.center i) (t.trials i) → t.word i v ∈ L' → Away t M i

lemma active_bound (ht : Setup t) (ih : Prior t n) (hf : Fits t S) (hn : S.keys.card ≤ n)
    (cheap : ∀ x ∈ M.A, Cheap t S x) (ho : Conflict t M v L') (hl : L'.card ≤ 2) (x : V) :
    tally M.f (activeGain t S v L' x) ≤ M.c * (2 * Y * P^2 * Z t 38 S) := by
  let J := preds t S v L' x
  let R := excise S J
  have hj : J.card ≤ 2 := (psize ht).trans hl
  have e : Less R S := ⟨sdiff_subset,fun _ => Subset.rfl⟩
  have nn : 0 ≤ Z t 38 S := mass_nn _
  by_cases hj' : J = ∅
  · have p := mul_nonneg M.cn (mul_nonneg (mul_nonneg
      (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) Ypos) (sq_nonneg P)) nn)
    change tally M.f (bunch t S R v J) ≤ _
    simpa [hj',bunch,mark,tally] using p
  obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr hj'
  have hne : R.keys.card < n := by
    refine lt_of_lt_of_le (card_lt_card ⟨e.keys,?_⟩) hn
    exact fun he => (mem_sdiff.mp (he (mem_filter.mp hz).1)).2 hz
  have all : ∀ i ∈ J, i ∉ R.keys ∧ t.center i = x ∧ v ∈ S.active i ∧ Away t M i := by
    intro i hi
    obtain ⟨_,he,hv,hc⟩ := mem_filter.mp hi
    exact ⟨fun h => (mem_sdiff.mp h).2 hi,he,hv,ho _ (mem_insert_of_mem (hf _ hv)) hc⟩
  have q := row_group ht ih (e.fits hf) hne (fun y hy => (cheap y hy).down e) hf all hj
  have p : Z t 38 R ≤ P^2 * Z t 38 S :=
    (RegularMajority.excise_cost ht.toLimited account (Earlier_of ih) hf hn J).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ Pge hj) nn)
  refine q.trans (mul_le_mul_of_nonneg_left ?_ M.cn)
  rw [mul_assoc (2*Y)]
  exact mul_le_mul_of_nonneg_left p (mul_nonneg (by norm_num) Ypos)

lemma center_bound (ht : Setup t) (ih : Prior t n) (hf : Fits t S) (hn : S.keys.card ≤ n)
    (cheap : ∀ x ∈ M.A, Cheap t S x) (ho : Conflict t M v L')
    (hi : i ∈ centers t S v L') :
    tally M.f (centerGain t S i) ≤ M.c * (X * P * Z t 38 S) := by
  obtain ⟨hkey,he,hc⟩ := mem_filter.mp hi
  obtain ⟨hs,hi'⟩ := RegularMajority.ListBound.omitted hkey hn
  have hr : Less (excise S {i}) S := ⟨sdiff_subset,fun _ => Subset.rfl⟩
  have p : Z t 38 (excise S {i}) ≤ P * Z t 38 S :=
    RegularMajority.drop_cost ht.toLimited account (Earlier_of ih) hf hn i
  refine (center_charge ht ih (hf i) (hr.fits hf) hs hi'
    (fun y hy => (cheap y hy).down hr) (ho _ (mem_insert.mpr (Or.inl he.symm)) hc)).trans ?_
  rw [mul_assoc X]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p Xpos) M.cn

end
end RegularMajority.Paired

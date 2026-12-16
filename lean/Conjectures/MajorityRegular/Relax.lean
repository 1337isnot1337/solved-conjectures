module

public import Conjectures.MajorityRegular.System

/-!
# The cost of ignoring incompatible prescriptions at marked positions
-/

@[expose] public section

namespace RegularMajority
noncomputable section
open Finset
open scoped Classical
variable {V I : Type*} [Fintype V] {s B n : ℕ}
  {t : Tests V I} {S : System V I} {w : ℕ → ℝ} {X Y L : ℝ}

def Earlier (t : Tests V I) (s : ℕ) (w : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ S, Fits t S → S.keys.card < n → Controlled t s w S

def excise (S : System V I) (K : Finset I) : System V I where
  keys := S.keys \ K
  active := S.active

def trim (S : System V I) (v : V) (K : Finset I) : System V I where
  keys := S.keys
  active := fun i => if i ∈ K then (S.active i).erase v else S.active i

omit [Fintype V] in
lemma fits_trim (hf : Fits t S) (v : V) (K : Finset I) : Fits t (trim S v K) := by
  intro i
  simp only [trim]
  split
  · exact (erase_subset _ _).trans (hf i)
  exact hf i

lemma normalized_drop (ht : Limited t s B) (hb : Account s B w X Y L)
    (ih : Earlier t s w n) (hf : Fits t S) (hn : S.keys.card ≤ n) {i : I} (hi : i ∈ S.keys) :
    (1-X) * Z t s (excise S {i}) ≤ Z t s S := by
  let R := excise S {i}
  have lt' : R.keys.card < n := by
    apply lt_of_lt_of_le _ hn
    unfold R excise
    simp only [sdiff_singleton_eq_erase]
    exact card_erase_lt_of_mem hi
  have hi' : i ∉ R.keys := by simp [R,excise]
  have step := whole ht hb (ih R hf lt') hi' (hf i)
  have cover : Z t s R ≤ Z t s S +
      mass (fun c => violation t s i (S.active i) c ∧ accepts t s R c) := by
    apply mass_cover
    intro c hc
    by_cases hv : violation t s i (S.active i) c
    · exact Or.inr ⟨hv,hc⟩
    left
    intro j hj
    by_cases he : j = i
    · subst j; exact hv
    · exact hc j (mem_sdiff.mpr ⟨hj, by simpa only [mem_singleton] using he⟩)
  change (1-X) * Z t s R ≤ _
  linarith only [cover,step]

lemma drop_cost (ht : Limited t s B) (hb : Account s B w X Y L)
    (ih : Earlier t s w n) (hf : Fits t S) (hn : S.keys.card ≤ n) (i : I) :
    Z t s (excise S {i}) ≤ 1/(1-X) * Z t s S := by
  have hx : 0 < 1-X := sub_pos.mpr hb.small
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hx, mul_comm]
  by_cases hi : i ∈ S.keys
  · exact normalized_drop ht hb ih hf hn hi
  have h : excise S {i} = S := by simp [excise,sdiff_singleton_eq_erase,erase_eq_of_notMem hi]
  rw [h]
  exact mul_le_of_le_one_left (mass_nn _) (sub_le_self _ hb.nx)

/-- Deactivation costs only the conditional pivotal probability at the
new row length, divided by the one-constraint survival bound. -/
lemma trim_cost (ht : Limited t s B) (hb : Account s B w X Y L)
    (ih : Earlier t s w n) (hf : Fits t S) (hn : S.keys.card ≤ n) (v : V) (i : I) :
    Z t s (trim S v {i}) ≤ (1 + Y/(1-X)) * Z t s S := by
  have hx : 0 < 1-X := sub_pos.mpr hb.small
  rw [add_mul, one_mul]
  by_cases he : i ∈ S.keys ∧ v ∈ S.active i
  · obtain ⟨hi,hv⟩ := he
    let R := excise S {i}
    let T := (S.active i).erase v
    have lt' : R.keys.card < n := by
      apply lt_of_lt_of_le _ hn
      simp only [R,excise,sdiff_singleton_eq_erase]
      exact card_erase_lt_of_mem hi
    have hi' : i ∉ R.keys := by simp [R,excise]
    have ht' : T ⊆ t.trials i := (erase_subset _ _).trans (hf i)
    have hv' : v ∉ T := notMem_erase _ _
    have hb' : T.card ≤ 2*s := by
      have : (S.active i).card ≤ 2*s+1 := (card_le_card (hf i)).trans (ht.width i)
      simp only [T,card_erase_of_mem hv]; omega
    have cond := ih R hf lt' i hi' T ht' v (hf i hv) hv'
    have bound : mass (fun c => pivot t s i T v c ∧ accepts t s R c) ≤
        Y / (1-X) * Z t s S := by
      refine cond.trans (mul_le_mul (hb.largest T.card hb') (drop_cost ht hb ih hf hn i)
        (mass_nn _) hb.ny |>.trans ?_)
      exact le_of_eq (by field_simp)
    refine le_trans ?_ (add_le_add le_rfl bound)
    apply mass_cover
    intro c hc
    have other : accepts t s R c := by
      intro j hj
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hj
      have htj := hc j h1
      simpa only [trim,ite_eq_right h2,R,excise] using htj
    have no : ¬violation t s i T c := by simpa [T,trim] using hc i hi
    by_cases h : violation t s i (S.active i) c
    · right
      have eq : insert v T = S.active i := insert_erase hv
      exact ⟨(new_violation hv' (eq.symm ▸ h : violation t s i (insert v T) c)).resolve_left no,other⟩
    · left
      intro j hj
      by_cases hji : j = i
      · subst j; exact h
      exact other j (mem_sdiff.mpr ⟨hj, by simp [hji]⟩)
  · refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (div_nonneg hb.ny hx.le) (mass_nn _)))
    apply mass_mono
    intro c hc j hj
    have htj := hc j hj
    by_cases hji : j = i
    · subst j
      have no : v ∉ S.active i := fun h => he ⟨hj,h⟩
      simpa [trim,erase_eq_of_notMem no] using htj
    · simpa [trim,hji] using htj

lemma excise_cost (ht : Limited t s B) (hb : Account s B w X Y L)
    (ih : Earlier t s w n) (hf : Fits t S) (hn : S.keys.card ≤ n) (K : Finset I) :
    Z t s (excise S K) ≤ (1/(1-X))^K.card * Z t s S := by
  induction K using Finset.induction_on with
  | empty => simp [excise]
  | @insert i K hi hk =>
    have eq : excise S (insert i K) = excise (excise S K) {i} := by
      simp only [excise,System.mk.injEq,and_true]
      ext j
      simp
      tauto
    have hn' : (excise S K).keys.card ≤ n := (card_le_card sdiff_subset).trans hn
    rw [eq, card_insert_of_notMem hi, pow_succ', mul_assoc]
    exact (drop_cost ht hb ih (S := excise S K) hf hn' i).trans
      (mul_le_mul_of_nonneg_left hk (div_nonneg zero_le_one (sub_nonneg.mpr hb.small.le)))

lemma deactivate_cost (ht : Limited t s B) (hb : Account s B w X Y L)
    (ih : Earlier t s w n) (hf : Fits t S) (hn : S.keys.card ≤ n) (v : V) (K : Finset I) :
    Z t s (trim S v K) ≤ (1+Y/(1-X))^K.card * Z t s S := by
  induction K using Finset.induction_on with
  | empty => simp [trim]
  | @insert i K hi hk =>
    have eq : trim S v (insert i K) = trim (trim S v K) v {i} := by
      simp only [trim,System.mk.injEq,true_and]
      funext j
      by_cases hj : j = i
      · subst j; simp [hi]
      · simp [hj]
    rw [eq, card_insert_of_notMem hi, pow_succ', mul_assoc]
    exact (trim_cost ht hb ih (fits_trim hf v K) hn v i).trans
      (mul_le_mul_of_nonneg_left hk (add_nonneg zero_le_one
        (div_nonneg hb.ny (sub_nonneg.mpr hb.small.le))))

/-- A relaxed system uses only a subset of the old tests and trials.
All remaining prescriptions in W agree with the reference word. -/
structure Aligned (t : Tests V I) (b : Draw V) (W : Finset V)
    (S R : System V I) : Prop where
  keys : R.keys ⊆ S.keys
  active : ∀ i, R.active i ⊆ S.active i
  agree : ∀ i ∈ R.keys, ∀ v ∈ W, (t.center i = v ∨ v ∈ R.active i) → t.word i v = b v

theorem align_sites (ht : Limited t s B) (hb : Account s B w X Y L)
    (ih : Earlier t s w n) (hf : Fits t S) (hn : S.keys.card ≤ n) (b : Draw V) (W : Finset V) :
    ∃ R, Aligned t b W S R ∧ Z t s R ≤ L^W.card * Z t s S := by
  induction W using Finset.induction_on with
  | empty =>
    exact ⟨S,⟨Subset.rfl,fun _ => Subset.rfl,by simp⟩,by simp⟩
  | @insert v W hv hw =>
    obtain ⟨R,hr,hcost⟩ := hw
    have hfr : Fits t R := fun i => (hr.active i).trans (hf i)
    have hnr := (card_le_card hr.keys).trans hn
    obtain ⟨J,hj,cen⟩ := ht.centers v (b v)
    obtain ⟨K,hk,tri⟩ := ht.trials v (b v)
    let A := trim R v K
    let D := excise A J
    have hsub (i : I) : D.active i ⊆ R.active i := by
      simp only [D,excise,A,trim]
      split
      · exact erase_subset _ _
      exact Subset.rfl
    refine ⟨D,⟨(show D.keys ⊆ R.keys from sdiff_subset).trans hr.keys,
      fun i => (hsub i).trans (hr.active i),?_⟩,?_⟩
    · intro i hi x hx hc
      obtain ⟨hi',hj'⟩ := mem_sdiff.mp hi
      rcases mem_insert.mp hx with he|hm
      · subst x
        by_contra hne
        rcases hc with h|h
        · exact hj' (cen i h hne)
        · have hki := tri i (hfr i (hsub i h)) hne
          simp [D,excise,A,trim,hki] at h
      · exact hr.agree i hi' x hm (hc.imp_right (fun hx => hsub i hx))
    · have hx : 0 < 1-X := sub_pos.mpr hb.small
      have hp : 1 ≤ 1 / (1-X) := (le_div_iff₀ hx).mpr (by linarith [hb.nx])
      have hq : 1 ≤ 1 + Y/(1-X) := le_add_of_nonneg_right (div_nonneg hb.ny hx.le)
      have step : Z t s D ≤ L * Z t s R := by
        have a := excise_cost ht hb ih (fits_trim hfr v K) hnr J
        have c := deactivate_cost ht hb ih hfr hnr v K
        refine a.trans ((mul_le_mul_of_nonneg_left c
          (pow_nonneg (zero_le_one.trans hp) _)).trans ?_)
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (mass_nn _)
        refine le_trans ?_ hb.cost
        exact mul_le_mul (pow_le_pow_right₀ hp hj) (pow_le_pow_right₀ hq hk)
          (pow_nonneg (zero_le_one.trans hq) _) (sq_nonneg _)
      rw [card_insert_of_notMem hv,pow_succ',mul_assoc]
      exact step.trans (mul_le_mul_of_nonneg_left hcost (zero_le_one.trans hb.large))

omit [Fintype V] in
lemma accepts_after {U D : Finset V} {R : System V I} {c c' b : Draw V}
    (h : Aligned t b (U ∪ D) S R) (hc : accepts t s S c)
    (hu : fixedAt b U c) (ho : outside (U ∪ D) c c')
    (hf : ∀ x ∈ D, c x ≠ b x → c x = c' x) : accepts t s R c' := by
  intro i hi hh
  have back (x : V) (hs : t.center i = x ∨ x ∈ R.active i)
      (he : c' x = t.word i x) : c x = t.word i x := by
    by_cases hm : x ∈ U ∪ D
    · have ha := h.agree i hi x hm hs
      rcases mem_union.mp hm with hx|hx
      · exact (hu x hx).trans ha.symm
      by_cases hb : c x = b x
      · exact hb.trans ha.symm
      exact (hf x hx hb).trans he
    · exact (ho x hm).trans he
  apply hc i (h.keys hi)
  refine ⟨back _ (Or.inl rfl) hh.1,le_trans hh.2 (card_le_card ?_)⟩
  intro x hx
  obtain ⟨hx',he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h.active i hx',back x (Or.inr hx') he⟩

/-- The extra single-site relaxation is applied to the system already
aligned on U ∪ D. Its increase in mass pays for the transfer on T \ D. -/
lemma marked_pivot (ht : Limited t s B) (hb : Account s B w X Y L)
    (ih : Earlier t s w n) (hs : Fits t S) (hn : S.keys.card ≤ n)
    {U T : Finset V} {d : ℕ} {g : ℕ → ℝ} {H : ℝ}
    (hu : Disjoint U T) (hd : d ≤ T.card) (hds : d ≤ s)
    (p : Shift (T.card-d) (s-d) g H) (b : Draw V) :
    (3:ℝ)^U.card * levelCount T.card s *
      mass (fun c => hits T b c = s ∧ fixedAt b U c ∧ accepts t s S c) ≤
      layer T.card s * (((1 + ((T.card-d : ℕ) : ℝ) * H * (L-1)) * L^(U.card+d)) * Z t s S) := by
  choose R ha hz using fun D : Finset V => align_sites ht hb ih hs hn b (U ∪ D)
  apply weighted_crossing b hu hd hds p (accepts t s S) (fun D => accepts t s (R D))
  · intro D hD
    obtain ⟨hsD,hcD⟩ := mem_powersetCard.mp hD
    have hfr : Fits t (R D) := fun i => ((ha D).active i).trans (hs i)
    have hnr := (card_le_card (ha D).keys).trans hn
    refine (rate_cost (T \ D) b p.bounds (accepts t s (R D)) L ?_).trans ?_
    · intro v _
      obtain ⟨A,ha',hz'⟩ := align_sites ht hb ih hfr hnr b (∅ ∪ {v})
      refine ⟨accepts t s A,by simpa [Z] using hz',?_,?_⟩
      · intro c h
        exact accepts_after ha' h (by simp [fixedAt]) (fun _ _ => rfl) (fun _ _ _ => rfl)
      · intro c h
        apply accepts_after ha' h (by simp [fixedAt])
        · intro x hx
          have e : x ∉ ({v} : Finset V) := fun hm => hx (mem_union_right _ hm)
          simp [splice,e]
        · intro x hx he
          simp [splice,hx] at he
    · have hH := (p.bounds 0).1.trans (p.bounds 0).2
      have hL := sub_nonneg.mpr hb.large
      rw [card_sdiff_of_subset hsD,hcD,mul_assoc _ (L^_)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (hz D).trans (mul_le_mul_of_nonneg_right ?_ (mass_nn _))
      apply pow_le_pow_right₀ hb.large
      rw [← hcD]
      exact card_union_le _ _
  · intro D _ _ _ hc hf ho he
    exact accepts_after (ha D) hc hf ho he

end
end RegularMajority

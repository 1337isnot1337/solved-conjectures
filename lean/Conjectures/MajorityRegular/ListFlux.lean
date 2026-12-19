module

public import Conjectures.MajorityRegular.ListEvents
public import Conjectures.MajorityRegular.Flux

/-!
# Telescoping the prices of conflicting occurrences
-/

@[expose] public section

namespace RegularMajority.ListBound
open Finset
open RegularMajority.Smooth (tally tally_cover edge transfer_tally)

/-! ## Telescoping the prices of the conflicting occurrences

A gain bound has two parts. Its ordinary price r bounds the change in Z.
The weighted increase is charged at r-1. Composition multiplies prices,
so the total weighted increase at a site is charged at most L-1.
-/

noncomputable section
open scoped Classical

variable {θ : Window} {V I : Type*} [Fintype V] {t : Tests V I} {S R D : System V I}
  {n m : ℕ} {A T : Finset V} {b : Draw V} {i : I} {v : V}
  {W : Draw V → ℝ} {r s : ℝ}

/-- Tests with different colors disagree on every common position. -/
structure Separated (t : Tests V I) (s B : ℕ) : Prop extends Limited t s B where
  separate : ∀ i j v, v ∈ t.trials i → v ∈ insert (t.center j) (t.trials j) →
    t.word j v ≠ t.word i v →
    Opposes (t.word i) (t.word j) (t.trials i) (insert (t.center j) (t.trials j))

abbrev Setup (θ : Window) (t : Tests V I) := Separated t θ.s (2*θ.s+2)

def Gain (θ : Window) (t : Tests V I) (m : ℕ) (W : Draw V → ℝ)
    (S R : System V I) (r : ℝ) : Prop :=
  Z t θ.s R ≤ r * Z t θ.s S ∧
  m * (tally W (accepts t θ.s R) - tally W (accepts t θ.s S)) ≤
    cap m * (r-1) * Z t θ.s S

lemma Gain.trans (h : Gain θ t m W S R r) (h' : Gain θ t m W R D s) (hs : 1 ≤ s) :
    Gain θ t m W S D (s*r) := by
  constructor
  · rw [mul_assoc]
    exact h'.1.trans (mul_le_mul_of_nonneg_left h.1 (zero_le_one.trans hs))
  · have he := mul_le_mul_of_nonneg_left h.1
      (mul_nonneg (Nat.cast_nonneg (cap m) (α := ℝ)) (sub_nonneg.mpr hs))
    linarith only [h.2,h'.2,he]

lemma Gain.weaken (h : Gain θ t m W S R r) (hr : r ≤ s) :
    Gain θ t m W S R s := by
  have hz : 0 ≤ Z t θ.s S := mass_nn _
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hr hz),
    h.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub hr le_rfl) (Nat.cast_nonneg _)) hz)⟩

/-- Apply relaxations indexed by a finite set, in any order. -/
lemma Gain.many (hr : 1 ≤ r) (F : Finset I → System V I) (K : Finset I)
    (step : ∀ J ⊆ K, ∀ i ∈ K, i ∉ J → Gain θ t m W (F J) (F (insert i J)) r) :
    Gain θ t m W (F ∅) (F K) (r^K.card) := by
  induction K using Finset.induction_on with
  | empty => simp [Gain]
  | @insert i K hi ih =>
    have sub := subset_insert i K
    rw [card_insert_of_notMem hi,pow_succ']
    exact (ih (fun J hj j h => step J (hj.trans sub) j (sub h))).trans
      (step K sub i (mem_insert_self _ _) hi) hr

/-- Charge an event evaluated with the triggering key omitted.
The survival factor P converts its budget into exactly the increment. -/
lemma Gain.of_event {E : Draw V → Prop} {B : ℝ} (hB : 0 ≤ B) (he : B * P = r-1)
    (hw : ∀ c, 0 ≤ W c) (hz : Z t θ.s R ≤ r * Z t θ.s S)
    (hd : Z t θ.s D ≤ P * Z t θ.s S)
    (bound : m * tally W E ≤ cap m * (B * Z t θ.s D))
    (cover : ∀ c, accepts t θ.s R c → accepts t θ.s S c ∨ E c) :
    Gain θ t m W S R r := by
  have gain := sub_le_iff_le_add'.mpr (tally_cover hw cover)
  refine ⟨hz,(mul_le_mul_of_nonneg_left gain (Nat.cast_nonneg m)).trans
    (bound.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hB)
      (Nat.cast_nonneg (cap m))).trans ?_))⟩
  rw [← mul_assoc B,he,← mul_assoc]

omit [Fintype V] in
lemma omitted (hi : i ∈ S.keys) (hn : S.keys.card ≤ n) :
    (excise S {i}).keys.card < n ∧ i ∉ (excise S {i}).keys := by
  simp only [excise,sdiff_singleton_eq_erase]
  exact ⟨lt_of_lt_of_le (card_erase_lt_of_mem hi) hn,notMem_erase _ _⟩

/-- A center relaxation is charged to a whole secondary event. -/
lemma drop_gain (ht : Limited t θ.s (2*θ.s+2)) (ih : Earlier t θ.s (weight θ) n)
    (hf : Fits t S) (hn : S.keys.card ≤ n) (hi : i ∈ S.keys)
    (ho : Opposes b (t.word i) A (insert (t.center i) (t.trials i)))
    (hm : 2*θ.s-1 ≤ m) (hm' : m ≤ 2*θ.s) (ha : A.card = m-1) :
    Gain θ t m (edge A b (g m θ.s)) S (excise S {i}) P := by
  obtain ⟨hs,hi'⟩ := omitted hi hn
  have hd := drop_cost ht (account θ) ih hf hn i
  have hop : Opposes b (t.word i) A ({t.center i} ∪ S.active i) := by
    rw [singleton_union]
    exact fun x hx hh => ho x hx (insert_subset_insert _ (hf i) hh)
  have bound := center_cost (S := excise S {i}) ht ih (hf i) hf hs hi' hop hm hm' ha
  refine Gain.of_event Xpos (by norm_num [P,X]) (fun _ => ((long_row hm hm').2.1.bounds _).1)
    hd hd bound ?_
  intro c hc
  by_cases h : violation t θ.s i (S.active i) c
  · exact Or.inr ⟨h,hc⟩
  left
  intro j hj
  by_cases he : j = i
  · subst j; exact h
  exact hc j (mem_sdiff.mpr ⟨hj,by simp [he]⟩)

/-- A single deactivation admits only a pivotal secondary event. -/
lemma trim_gain (ht : Limited t θ.s (2*θ.s+2)) (ih : Earlier t θ.s (weight θ) n)
    (hf : Fits t S) (hn : S.keys.card ≤ n) (hi : i ∈ S.keys) (hv : v ∈ S.active i)
    (ho : Opposes b (t.word i) A (insert (t.center i) (t.trials i)))
    (hm : 2*θ.s-1 ≤ m) (hm' : m ≤ 2*θ.s) (ha : A.card = m-1) :
    Gain θ t m (edge A b (g m θ.s)) S (trim S v {i}) (Q θ) := by
  obtain ⟨hs,hi'⟩ := omitted hi hn
  let T := (S.active i).erase v
  have hT := (erase_subset v _).trans (hf i)
  have hv' : v ∉ T := notMem_erase _ _
  have hop : Opposes b (t.word i) A ({t.center i,v} ∪ T) := by
    intro y hy hh
    apply ho y hy
    rcases mem_union.mp hh with h|h
    · rcases mem_insert.mp h with e|e
      · exact mem_insert.mpr (Or.inl e)
      · exact mem_insert_of_mem ((mem_singleton.mp e).symm ▸ hf i hv)
    exact mem_insert_of_mem (hT h)
  have bound := trial_cost (S := excise S {i}) ht ih hT (hf i hv) hv' hf hs hi' hop hm hm' ha
  refine Gain.of_event (Ypos θ) (by cases θ <;> norm_num [P,Q,X,Y,Window.y]) (fun _ => ((long_row hm hm').2.1.bounds _).1)
    (trim_cost ht (account θ) ih hf hn v i)
    (drop_cost ht (account θ) ih hf hn i) bound ?_
  intro c hc
  have other : accepts t θ.s (excise S {i}) c := by
    intro j hj
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hj
    simpa only [trim,ite_eq_right h2,excise] using hc j h1
  by_cases h : violation t θ.s i (S.active i) c
  · have no : ¬violation t θ.s i T c := by simpa [T,trim] using hc i hi
    have eq : insert v T = S.active i := insert_erase hv
    exact Or.inr ⟨(new_violation hv' (eq.symm ▸ h : violation t θ.s i (insert v T) c)).resolve_left no,
      other⟩
  left
  intro j hj
  by_cases he : j = i
  · subst j; exact h
  exact other j (mem_sdiff.mpr ⟨hj,by simp [he]⟩)

lemma trim_all (ht : Limited t θ.s (2*θ.s+2)) (ih : Earlier t θ.s (weight θ) n)
    (hf : Fits t S) (hn : S.keys.card ≤ n) (K : Finset I)
    (hK : ∀ j ∈ K, j ∈ S.keys ∧ v ∈ S.active j ∧
      Opposes b (t.word j) A (insert (t.center j) (t.trials j)))
    (hm : 2*θ.s-1 ≤ m) (hm' : m ≤ 2*θ.s) (ha : A.card = m-1) :
    Gain θ t m (edge A b (g m θ.s)) S (trim S v K) ((Q θ)^K.card) := by
  have e : trim S v ∅ = S := by simp [trim]
  suffices h : Gain θ t m (edge A b (g m θ.s)) (trim S v ∅) (trim S v K) ((Q θ)^K.card) by
    rwa [e] at h
  apply Gain.many (Qge θ) (fun J => trim S v J)
  intro J _ j hj hj'
  obtain ⟨hk,hv,ho⟩ := hK j hj
  have eq : trim S v (insert j J) = trim (trim S v J) v {j} := by
    simp only [trim,System.mk.injEq,true_and]
    funext l
    by_cases he : l = j
    · subst l; simp [hj']
    · simp [he]
  rw [eq]
  exact trim_gain ht ih (fits_trim hf v J) hn hk (by simpa [trim,hj'] using hv) ho hm hm' ha

lemma drop_all (ht : Limited t θ.s (2*θ.s+2)) (ih : Earlier t θ.s (weight θ) n)
    (hf : Fits t S) (hn : S.keys.card ≤ n) (K : Finset I)
    (hK : ∀ j ∈ K, j ∈ S.keys ∧ Opposes b (t.word j) A (insert (t.center j) (t.trials j)))
    (hm : 2*θ.s-1 ≤ m) (hm' : m ≤ 2*θ.s) (ha : A.card = m-1) :
    Gain θ t m (edge A b (g m θ.s)) S (excise S K) (P^K.card) := by
  have e : excise S ∅ = S := by simp [excise]
  suffices h : Gain θ t m (edge A b (g m θ.s)) (excise S ∅) (excise S K) (P^K.card) by
    rwa [e] at h
  apply Gain.many Pge (excise S)
  intro J _ j hj hj'
  obtain ⟨hk,ho⟩ := hK j hj
  have eq : excise S (insert j J) = excise (excise S J) {j} := by
    simp only [excise,System.mk.injEq,and_true]
    ext l
    simp
    tauto
  rw [eq]
  exact drop_gain (S := excise S J) ht ih hf ((card_le_card sdiff_subset).trans hn)
    (mem_sdiff.mpr ⟨hk,hj'⟩) ho hm hm' ha

/-- Align a single site by successively trimming trials and dropping
centers. Only the genuinely conflicting occurrences are relaxed. -/
theorem site_gain (ht : Setup θ t) (ih : Earlier t θ.s (weight θ) n)
    (hf : Fits t S) (hn : S.keys.card ≤ n) (hT : T ⊆ t.trials i)
    (hm : 2*θ.s-1 ≤ T.card) (hm' : T.card ≤ 2*θ.s) (hv : v ∈ T) :
    ∃ R, Aligned t (t.word i) (∅ ∪ {v}) S R ∧
      Gain θ t T.card (edge (T.erase v) (t.word i) (g T.card θ.s)) S R L := by
  let b := t.word i
  let A := T.erase v
  have ha : A.card = T.card-1 := card_erase_of_mem hv
  have opp (j) (hj : v ∈ insert (t.center j) (t.trials j)) (he : t.word j v ≠ b v) :
      Opposes b (t.word j) A (insert (t.center j) (t.trials j)) :=
    fun y hy => ht.separate i j v (hT hv) hj he y (hT (mem_erase.mp hy).2)
  obtain ⟨J,hj,cen⟩ := ht.centers v (b v)
  obtain ⟨K,hk,tri⟩ := ht.trials v (b v)
  let U := J.filter fun j => j ∈ S.keys ∧ t.center j = v ∧ t.word j v ≠ b v
  let D := K.filter fun j => j ∈ S.keys ∧ v ∈ S.active j ∧ t.word j v ≠ b v
  let R := trim S v D
  let F := excise R U
  have sub (j : I) : F.active j ⊆ S.active j := by
    simp only [F,excise,R,trim]
    split
    · exact erase_subset _ _
    exact Subset.rfl
  refine ⟨F,⟨sdiff_subset,sub,?_⟩,?_⟩
  · intro j h x hx he
    obtain ⟨hjs,hju⟩ := mem_sdiff.mp h
    have eq : x = v := by simpa using hx
    subst x
    by_contra ne
    rcases he with e|e
    · exact hju (mem_filter.mpr ⟨cen _ e ne,hjs,e,ne⟩)
    · have hD : j ∈ D := mem_filter.mpr ⟨tri j (hf j (sub j e)) ne,hjs,sub j e,ne⟩
      simp [F,excise,R,trim,hD] at e
  · have hd (j) (h : j ∈ D) : j ∈ S.keys ∧ v ∈ S.active j ∧
        Opposes b (t.word j) A (insert (t.center j) (t.trials j)) := by
      obtain ⟨_,hjs,hv',he⟩ := mem_filter.mp h
      exact ⟨hjs,hv',opp j (mem_insert_of_mem (hf j hv')) he⟩
    have hu (j) (h : j ∈ U) : j ∈ R.keys ∧
        Opposes b (t.word j) A (insert (t.center j) (t.trials j)) := by
      obtain ⟨_,hjs,hv',he⟩ := mem_filter.mp h
      exact ⟨hjs,opp j (mem_insert.mpr (Or.inl hv'.symm)) he⟩
    have h1 := trim_all ht.toLimited ih hf hn D hd hm hm' ha
    have h2 := drop_all ht.toLimited ih (fits_trim hf v D) hn U hu hm hm' ha
    refine (h1.trans h2 (one_le_pow₀ Pge)).weaken (le_trans ?_ (prices θ))
    have hU : U.card ≤ 2 := (card_filter_le _ _).trans hj
    have hD : D.card ≤ 2*(2*θ.s+2) := (card_filter_le _ _).trans hk
    exact mul_le_mul (pow_le_pow_right₀ Pge hU) (pow_le_pow_right₀ (Qge θ) hD)
      (pow_nonneg (zero_le_one.trans (Qge θ)) _) (sq_nonneg _)

lemma flux_bound (ht : Setup θ t) (ih : Earlier t θ.s (weight θ) n)
    (hf : Fits t S) (hn : S.keys.card ≤ n) (hT : T ⊆ t.trials i)
    (hm : 2*θ.s-1 ≤ T.card) (hm' : T.card ≤ 2*θ.s) (hv : v ∈ T) :
    T.card * (∑ c, flux T (t.word i) (g T.card θ.s) v c * mark (accepts t θ.s S c)) ≤
      cap T.card * (L-1) * Z t θ.s S := by
  obtain ⟨R,ha,hg⟩ := site_gain ht ih hf hn hT hm hm' hv
  refine le_trans (mul_le_mul_of_nonneg_left
    (transfer_tally hv (t.word i) (fun j => ((long_row hm hm').2.1.bounds j).1)
      (accepts t θ.s S) (accepts t θ.s R) ?_ ?_) (Nat.cast_nonneg _)) hg.2
  · intro c hc
    exact accepts_after ha hc (by simp [fixedAt]) (fun _ _ => rfl) (fun _ _ _ => rfl)
  · intro c hc
    apply accepts_after ha hc (by simp [fixedAt])
    · intro x hx
      have e : x ∉ ({v} : Finset V) := fun he => hx (mem_union_right _ he)
      simp [splice,e]
    · intro x hx he
      simp [splice,hx] at he

theorem long_rate (ht : Setup θ t) (ih : Earlier t θ.s (weight θ) n)
    (hf : Fits t S) (hn : S.keys.card ≤ n) (hT : T ⊆ t.trials i)
    (hm : 2*θ.s-1 ≤ T.card) (hm' : T.card ≤ 2*θ.s) :
    ∑ c, rate T.card (g T.card θ.s) (hits T (t.word i) c) * mark (accepts t θ.s S c) ≤
      (1 + cap T.card * (L-1)) * Z t θ.s S := by
  have bounds := θ.bounds
  simp_rw [rate_eq,add_mul,one_mul,sum_mul]
  rw [sum_add_distrib,sum_comm (s := univ) (t := T)]
  apply add_le_add le_rfl
  have h := sum_le_sum fun v (hv : v ∈ T) => flux_bound ht ih hf hn hT hm hm' hv
  rw [← mul_sum,sum_const,nsmul_eq_mul] at h
  exact le_of_mul_le_mul_left h (by exact_mod_cast (show 0 < T.card by omega))

end

end RegularMajority.ListBound

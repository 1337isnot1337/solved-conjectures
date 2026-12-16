module

public import Conjectures.MajorityRegular.ListEvents
public import Conjectures.MajorityRegular.Flux

/-!
# Charging a missing alternative to a conflicting occurrence
-/

@[expose] public section

namespace RegularMajority.ListBound
open Finset
open RegularMajority.Smooth (tally tally_cover edge transfer_tally)

noncomputable section
open scoped Classical

variable {V I : Type*} [Fintype V] {t : Tests V I} {S : System V I}
  {n : ℕ} {A T : Finset V} {b : Draw V} {i : I} {v : V}

/-- In list tests any two different colors disagree on all shared positions. -/
structure Setup (t : Tests V I) : Prop extends Limited t 40 82 where
  separate : ∀ i j v, v ∈ t.trials i → v ∈ insert (t.center j) (t.trials j) →
    t.word j v ≠ t.word i v →
    Opposes (t.word i) (t.word j) (t.trials i) (insert (t.center j) (t.trials j))

omit [Fintype V] in
lemma obstruction {c : Draw V} (h : violation t 40 i T c)
    (hn : ¬violation t 40 i T (splice {v} b c)) :
    t.word i v ≠ b v ∧ (t.center i = v ∨
      (v ∈ T ∧ pivot t 40 i (T.erase v) v c)) := by
  constructor
  · intro he
    apply hn
    have keep (x : V) (hx : c x = t.word i x) : splice {v} b c x = t.word i x := by
      by_cases e : x = v
      · simp [splice,e,he]
      · simp [splice,e,hx]
    exact ⟨keep _ h.1,reaches_mono (fun x _ => keep x) h.2⟩
  by_cases he : t.center i = v
  · exact Or.inl he
  right
  have no : ¬violation t 40 i (T.erase v) c := by
    intro hc
    apply hn
    refine ⟨by simpa [splice,he] using hc.1,le_trans hc.2 (card_le_card ?_)⟩
    intro x hx
    obtain ⟨hm,hh⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_erase.mp hm).2,by simp [splice,(mem_erase.mp hm).1,hh]⟩
  have hv : v ∈ T := by
    by_contra ht
    exact no (by rwa [erase_eq_of_notMem ht])
  refine ⟨hv,(new_violation (notMem_erase v T) (show
    violation t 40 i (insert v (T.erase v)) c by rwa [insert_erase hv])).resolve_left no⟩

lemma tally_union (W : Draw V → ℝ) (hn : ∀ c, 0 ≤ W c) (J : Finset I)
    (E : I → Draw V → Prop) :
    tally W (fun c => ∃ i ∈ J, E i c) ≤ ∑ i ∈ J, tally W (E i) := by
  unfold tally
  rw [sum_comm (s := J)]
  apply sum_le_sum
  intro c _
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hn _)
  by_cases h : ∃ i ∈ J, E i c
  · rw [show mark (∃ i ∈ J, E i c) = 1 by simp [mark,h]]
    obtain ⟨i,hi,he⟩ := h
    exact le_trans (show (1:ℝ) ≤ mark (E i c) by simp [mark,he])
      (single_le_sum (f := fun i => mark (E i c)) (fun _ _ => mark_nn _) hi)
  · simp [mark,h]

lemma bill (W : Draw V → ℝ) (hn : ∀ c, 0 ≤ W c) (J : Finset I)
    (E : I → Draw V → Prop) {r : ℝ} {m : ℕ} (hr : 0 ≤ r)
    (hj : J.card ≤ m) (h : ∀ i ∈ J, 80 * tally W (E i) ≤ r) :
    80 * tally W (fun c => ∃ i ∈ J, E i c) ≤ m * r := by
  refine (mul_le_mul_of_nonneg_left (tally_union W hn J E) (by norm_num : (0:ℝ) ≤ 80)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hr

/-- Price of each of the positions used in the 80-trial transfer. -/
theorem flux_bound (ht : Setup t) (ih : Earlier t 40 weight n)
    (hf : Fits t S) (hn : S.keys.card ≤ n) (hT : T ⊆ t.trials i)
    (hm : T.card = 80) (hv : v ∈ T) :
    80 * (∑ c, flux T (t.word i) g v c * mark (accepts t 40 S c)) ≤
      overhead * Z t 40 S := by
  let b := t.word i
  let A := T.erase v
  have hA : A.card = 79 := by rw [show A = T.erase v from rfl,card_erase_of_mem hv,hm]
  have opp (j) (hj : v ∈ insert (t.center j) (t.trials j)) (he : t.word j v ≠ b v) :
      Opposes b (t.word j) A (insert (t.center j) (S.active j)) := by
    intro y hy hh
    exact ht.separate i j v (hT hv) hj he y (hT (mem_erase.mp hy).2)
      (insert_subset_insert _ (hf j) hh)
  obtain ⟨C,hc,cen⟩ := ht.centers v (b v)
  obtain ⟨J,hj,tri⟩ := ht.trials v (b v)
  let D := C.filter fun j => j ∈ S.keys ∧ t.center j = v ∧ t.word j v ≠ b v
  let K := J.filter fun j => j ∈ S.keys ∧ v ∈ S.active j ∧ t.word j v ≠ b v
  -- R j omits j even if several tests failed in the original draw.
  -- It is only used for j in S.keys, so the size drops strictly.
  choose R ha hz using fun j => align_sites ht.toLimited account ih
    (S := excise S {j}) hf ((card_le_card sdiff_subset).trans hn) b (∅ ∪ {v})
  have data (j : I) (h : j ∈ S.keys) : Fits t (R j) ∧ (R j).keys.card < n ∧
      j ∉ (R j).keys ∧ Z t 40 (R j) ≤ L * (P * Z t 40 S) := by
    refine ⟨fun a => ((ha j).active a).trans (hf a),?_,?_,?_⟩
    · refine lt_of_le_of_lt (card_le_card (ha j).keys) (lt_of_lt_of_le ?_ hn)
      simp only [excise,sdiff_singleton_eq_erase]
      exact card_erase_lt_of_mem h
    · intro he
      exact (mem_sdiff.mp ((ha j).keys he)).2 (mem_singleton_self _)
    · have c := drop_cost ht.toLimited account ih hf hn j
      exact (show Z t 40 (R j) ≤ L * Z t 40 (excise S {j}) by simpa using hz j).trans
        (mul_le_mul_of_nonneg_left c (zero_le_one.trans Lge))
  let W := edge A b g
  have hw (c) : 0 ≤ W c := (last_shift.bounds _).1
  let EC := fun j c => violation t 40 j (S.active j) c ∧ accepts t 40 (R j) c
  let ET := fun j c => pivot t 40 j ((S.active j).erase v) v c ∧ accepts t 40 (R j) c
  let Z' := L * (P * Z t 40 S)
  have hz' : 0 ≤ Z' := mul_nonneg (zero_le_one.trans Lge) (mul_nonneg Ppos (mass_nn _))
  have centers : 80 * tally W (fun c => ∃ j ∈ D, EC j c) ≤
      (2:ℕ) * (factor * (X * Z')) := by
    apply bill W hw D EC (mul_nonneg fpos (mul_nonneg Xpos hz')) ((card_filter_le _ _).trans hc)
    intro j hj'
    obtain ⟨_,hjS,hjv,he⟩ := mem_filter.mp hj'
    obtain ⟨hf',hn',hi',hzr⟩ := data j hjS
    have ho := opp j (mem_insert.mpr (Or.inl hjv.symm)) he
    refine (center_cost ht.toLimited ih (hf j) hf' hn' hi' ?_ hA (b := b)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzr Xpos) fpos)
    simpa using ho
  have trials : 80 * tally W (fun c => ∃ j ∈ K, ET j c) ≤
      (164:ℕ) * (factor * (Y * Z')) := by
    apply bill W hw K ET (mul_nonneg fpos (mul_nonneg Ypos hz')) ((card_filter_le _ _).trans hj)
    intro j hj'
    obtain ⟨_,hjS,hjv,he⟩ := mem_filter.mp hj'
    obtain ⟨hf',hn',hi',hzr⟩ := data j hjS
    have ho := opp j (mem_insert_of_mem (hf j hjv)) he
    refine (trial_cost ht.toLimited ih ((erase_subset v _).trans (hf j)) (hf j hjv)
      (notMem_erase _ _) hf' hn' hi' ?_ hA (b := b)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzr Ypos) fpos)
    intro y hy hy'
    apply ho y hy
    rcases mem_union.mp hy' with hy'|hy'
    · rcases mem_insert.mp hy' with e|e
      · exact mem_insert.mpr (Or.inl e)
      · exact mem_insert_of_mem ((mem_singleton.mp e).symm ▸ hjv)
    · exact mem_insert_of_mem (mem_erase.mp hy').2
  -- Every missing alternative to a surviving hit lies in this union.
  let gain := fun c => (∃ j ∈ D, EC j c) ∨ (∃ j ∈ K, ET j c)
  let Q := fun c => accepts t 40 S c ∨ gain c
  have cover (c) (h : accepts t 40 S (splice {v} b c)) : Q c := by
    by_cases h' : accepts t 40 S c
    · exact Or.inl h'
    unfold accepts at h'
    push Not at h'
    obtain ⟨j,hjs,hviol⟩ := h'
    have rel : accepts t 40 (R j) c := by
      have prev : accepts t 40 (excise S {j}) (splice {v} b c) :=
        fun l hl => h l (mem_sdiff.mp hl).1
      apply accepts_after (ha j) prev (by simp [fixedAt])
      · intro x hx
        have he : x ∉ ({v} : Finset V) := fun ht => hx (mem_union_right _ ht)
        simp [splice,he]
      · intro x hx he
        simp [splice,hx] at he
    obtain ⟨ne,he⟩ := obstruction hviol (h j hjs)
    rcases he with e|⟨hm',hp⟩
    · exact Or.inr (Or.inl ⟨j,mem_filter.mpr ⟨cen j e ne,hjs,e,ne⟩,hviol,rel⟩)
    · exact Or.inr (Or.inr ⟨j,mem_filter.mpr ⟨tri j (hf j hm') ne,hjs,hm',ne⟩,hp,rel⟩)
  have trans := transfer_tally hv b (fun j => (last_shift.bounds j).1)
    (accepts t 40 S) Q (fun _ h => Or.inl h) cover
  have le : tally W Q ≤ tally W (accepts t 40 S) + (tally W (fun c => ∃ j ∈ D, EC j c) +
      tally W (fun c => ∃ j ∈ K, ET j c)) :=
    (tally_cover hw (B := accepts t 40 S) (C := gain) (fun _ h => h)).trans
      (add_le_add le_rfl (tally_cover hw (fun _ h => h)))
  change 80 * (∑ c, flux T b g v c * mark (accepts t 40 S c)) ≤ _
  change _ ≤ tally W Q - tally W (accepts t 40 S) at trans
  norm_num only [Nat.cast_ofNat] at centers trials
  unfold Z' at centers trials
  unfold overhead
  linarith only [trans,le,centers,trials]

theorem last_rate (ht : Setup t) (ih : Earlier t 40 weight n)
    (hf : Fits t S) (hn : S.keys.card ≤ n) (hT : T ⊆ t.trials i)
    (hm : T.card = 80) :
    ∑ c, rate T.card g (hits T (t.word i) c) * mark (accepts t 40 S c) ≤
      (1 + overhead) * Z t 40 S := by
  simp_rw [rate_eq,add_mul,one_mul,sum_mul]
  rw [sum_add_distrib,sum_comm (s := univ) (t := T)]
  apply add_le_add le_rfl
  have h := sum_le_sum fun v (hv : v ∈ T) => flux_bound ht ih hf hn hT hm hv
  rw [← mul_sum,sum_const,nsmul_eq_mul,hm,Nat.cast_ofNat] at h
  exact le_of_mul_le_mul_left h (by norm_num)

end
end RegularMajority.ListBound

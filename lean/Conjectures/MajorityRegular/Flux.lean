module

public import Conjectures.MajorityRegular.Exceptions

/-!
# The improved transfer estimate at a fixed set of marks
-/

@[expose] public section

namespace RegularMajority.Smooth
noncomputable section
open Finset
open scoped Classical

variable {V I : Type*} [Fintype V] {t : Tests V I} {S : System V I} {n : ℕ}

section Flux
variable {A : Finset V} {v : V} {g : ℕ → ℝ} {H : ℝ}

/-- Keep the actual edge weight on the gain, before taking any supremum. -/
lemma transfer_tally (hv : v ∈ A) (b : Draw V) (hg : ∀ j, 0 ≤ g j)
    (R U : Draw V → Prop) (hp : ∀ c, R c → U c)
    (hq : ∀ c, R (splice {v} b c) → U c) :
    ∑ c, flux A b g v c * mark (R c) ≤
      tally (edge (A.erase v) b g) U - tally (edge (A.erase v) b g) R := by
  let E := fun c => R (splice {v} b c)
  have he : ignores {v} E := by
    intro c d h
    have e : splice {v} b c = splice {v} b d := by
      funext x
      by_cases hx : x ∈ ({v} : Finset V)
      · simp [splice,hx]
      · simp [splice,hx,h x hx]
    simp only [E,e]
  conv_rhs => rw [← zero_add (_ - _), ← neutral hv b g E he]
  unfold tally
  rw [← sum_sub_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro c _
  have hW : 0 ≤ edge (A.erase v) b g c := hg _
  by_cases hc : c v = b v
  · have e : E c ↔ R c := by
      have eq : splice {v} b c = c := by
        funext x
        by_cases hx : x = v <;> simp [splice,hx,hc]
      simp only [E,eq]
    rw [e]
    apply le_add_of_nonneg_right
    rw [← mul_sub]
    apply mul_nonneg hW
    by_cases h : R c
    · simp [mark,h,hp c h]
    · simpa [mark,h] using mark_nn (U c)
  · have hflux : flux A b g v c = -edge (A.erase v) b g c := by
      have eh : hits A b c = hits (A.erase v) b c := by
        conv_lhs => rw [← insert_erase hv,hits,filter_insert]
        simp [hc,hits]
      simp [flux,hc,edge,eh]
    have heq : E c → U c := hq c
    rw [hflux]
    by_cases hR : R c
    · by_cases hE : E c <;> simp [mark,hR,hE,hp c hR,hW]
    · by_cases hE : E c
      · simp [mark,hR,hE,heq hE]
      · simpa [mark,hR,hE] using mul_nonneg hW (mark_nn (U c))

/-- All full conflicting tests except the charged occurrences have
enough sites outside their scope for smoothing. -/
def Room (t : Tests V I) (S : System V I) (A : Finset V) (b : Draw V)
    (F : V → I → Prop) : Prop :=
  ∀ v ∈ A, ∃ J : Finset I, J.card ≤ 168 ∧
    (∀ i, v ∈ t.trials i → t.word i v ≠ b v → i ∈ J) ∧
    ∀ i ∈ J, ¬F v i → i ∈ S.keys → (S.active i).card = 83 →
      9 ≤ (A.erase v \ insert (t.center i) (t.trials i)).card

variable {T D U : Finset V}

omit [Fintype V] in
lemma outside_room {R : Finset V} (h : 28 < (T \ R).card) (hd : D.card = 18) (v x : V) :
    9 ≤ ((T \ D).erase v \ insert x R).card := by
  let A := (T \ D).erase v \ insert x R
  have sub : T \ R ⊆ D ∪ insert v (insert x A) := by
    intro y hy
    obtain ⟨hT,hR⟩ := mem_sdiff.mp hy
    by_cases hD : y ∈ D
    · exact mem_union_left _ hD
    apply mem_union_right
    by_cases hv : y = v
    · exact mem_insert.mpr (Or.inl hv)
    apply mem_insert_of_mem
    by_cases hx : y = x
    · exact mem_insert.mpr (Or.inl hx)
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv,mem_sdiff.mpr ⟨hT,hD⟩⟩,
      fun hm => (mem_insert.mp hm).elim hx hR⟩)
  have le := (card_le_card sub).trans (card_union_le _ _)
  change 9 ≤ A.card
  have hv := card_insert_le v (insert x A)
  have hx := card_insert_le x A
  omega

omit [Fintype V] in
lemma room_after (ht : Setup t) (hf : Fits t S)
    {R : System V I} {b : Draw V} (ha : Aligned t b (U ∪ D) S R)
    (hd : D ∈ T.powersetCard 18) :
    Room t R (T \ D) b (costly t T b D) := by
  intro v hv
  obtain ⟨J,hj,htri⟩ := ht.trials v (b v)
  let J' := J.filter fun i => v ∈ t.trials i ∧ t.word i v ≠ b v
  refine ⟨J',(card_filter_le _ _).trans hj,?_,?_⟩
  · intro i hi he
    exact mem_filter.mpr ⟨htri i hi he,hi,he⟩
  intro i hi hnot hkey hfull
  have eq : R.active i = t.trials i :=
    eq_of_subset_of_card_le ((ha.active i).trans (hf i)) (by rw [hfull]; exact ht.width i)
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hd
  have sub : D ⊆ T \ clash t T b i := by
    intro x hx
    refine mem_sdiff.mpr ⟨hsub hx,fun hx' => ?_⟩
    obtain ⟨_,hxi,hne⟩ := mem_filter.mp hx'
    exact hne (ha.agree i hkey x (mem_union_right _ hx) (Or.inr (eq.symm ▸ hxi)))
  apply outside_room _ hcard
  by_contra! h
  exact hnot ⟨h,sub,mem_filter.mpr ⟨(mem_sdiff.mp hv).1,(mem_filter.mp hi).2⟩⟩

lemma excise_gain (ht : Setup t) (ih : Earlier t 41 weight n)
    (hf : Fits t S) (hn : S.keys.card ≤ n)
    (J : Finset I) (hj : J.card ≤ 2) (W : Draw V → ℝ) (hw : ∀ c, W c ≤ H)
    (hH : 0 ≤ H) :
    tally W (accepts t 41 (excise S J)) - tally W (accepts t 41 S) ≤
      H * ((P^2-1) * Z t 41 S) := by
  have h : Z t 41 (excise S J) ≤ P^2 * Z t 41 S :=
    (excise_cost ht.toLimited account ih hf hn J).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ Pge hj) (Znn _ _))
  refine (tally_difference hw (fun _ hc => weakens (R := excise S J)
    sdiff_subset (fun _ => Subset.rfl) hc)).trans ?_
  rw [sub_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_sub h le_rfl) hH

lemma flux_gain [Fintype I] {F : V → I → Prop} (ht : Setup t) (ih : Earlier t 41 weight n)
    (hf : Fits t S) (hn : S.keys.card ≤ n) (b : Draw V)
    (hroom : Room t S A b F) (hg : ∀ j, 0 ≤ g j ∧ g j ≤ H) (henv : Envelope g H)
    (hv : v ∈ A) :
    ∑ c, flux A b g v c * mark (accepts t 41 S c) ≤
      H * (goodInc + fee * ∑ i, mark (F v i)) * Z t 41 S := by
  obtain ⟨J,hj,htri,ha⟩ := hroom v hv
  obtain ⟨C,hc,hcen⟩ := ht.centers v (b v)
  let R := trim S v J
  let U := excise R C
  let W := edge (A.erase v) b g
  have hH := (hg 0).1.trans (hg 0).2
  have hsub (i : I) : U.active i ⊆ S.active i := by
    simp only [U,excise,R,trim]
    split
    · exact erase_subset _ _
    exact Subset.rfl
  have align : Aligned t b (∅ ∪ {v}) S U := by
    refine ⟨sdiff_subset,hsub,?_⟩
    intro i hi x hx he
    obtain ⟨_,hnc⟩ := mem_sdiff.mp hi
    have eq : x = v := by simpa using hx
    subst x
    by_contra h
    rcases he with e|e
    · exact hnc (hcen _ e h)
    · have hj' := htri i (hf i (hsub i e)) h
      simp [U,R,excise,trim,hj'] at e
  have rel (c : Draw V) (h : accepts t 41 S (splice {v} b c)) : accepts t 41 U c := by
    apply accepts_after align h (by simp [fixedAt])
    · intro x hx
      have e : x ∉ ({v} : Finset V) := fun hm => hx (mem_union_right _ hm)
      simp [splice,e]
    · intro x hx he
      simp [splice,hx] at he
  have hR : Z t 41 R ≤ Q^168 * Z t 41 S :=
    (deactivate_cost ht.toLimited account ih hf hn v J).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ Qge hj) (Znn _ _))
  have center : tally W (accepts t 41 U) - tally W (accepts t 41 R) ≤
      H * ((P^2-1) * (Q^168 * Z t 41 S)) :=
    (excise_gain ht ih (fits_trim hf v J) hn C hc W (fun _ => (hg _).2) hH).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR
        (sub_nonneg.mpr (one_le_pow₀ Pge))) hH)
  have le : ∑ i ∈ J, mark (F v i) ≤ ∑ i, mark (F v i) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun _ _ _ => mark_nn _)
  have trial : tally W (accepts t 41 R) ≤ tally W (accepts t 41 S) +
      H * (rho * (Q^168-1) + fee * ∑ i, mark (F v i)) * Z t 41 S :=
    (trim_many ht ih hf hn v J hj (F v) ha hg henv b).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (sub_le_sub (pow_le_pow_right₀ Qge hj) le_rfl) rhonn)
        (mul_le_mul_of_nonneg_left le feenn)) hH) (Znn _ _)))
  refine (transfer_tally hv b (fun j => (hg j).1) (accepts t 41 S) (accepts t 41 U)
    (fun _ h => weakens align.keys align.active h) rel).trans ?_
  have price := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left prices.2.2.1 hH) (Znn t S)
  change tally W _ - tally W _ ≤ _
  linarith only [center,trial,price]

theorem refined_rate [Fintype I] (ht : Setup t) (ih : Earlier t 41 weight n)
    (hf : Fits t S) (hn : S.keys.card ≤ n) (b : Draw V)
    (hroom : Room t S (T \ D) b (costly t T b D)) (hg : ∀ j, 0 ≤ g j ∧ g j ≤ H)
    (henv : Envelope g H) :
    ∑ c, rate (T \ D).card g (hits (T \ D) b c) * mark (accepts t 41 S c) ≤
      (1 + (T \ D).card * H * goodInc + H * fee * extra t T b D) * Z t 41 S := by
  simp_rw [rate_eq, add_mul, one_mul, sum_mul]
  rw [sum_add_distrib, sum_comm (s := univ) (t := T \ D)]
  have le := sum_le_sum fun v (hv : v ∈ T \ D) => flux_gain ht ih hf hn b hroom hg henv hv
  rw [← sum_mul,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at le
  refine (add_le_add le_rfl le).trans ?_
  have cmp : (∑ v ∈ T \ D, ∑ i, mark (costly t T b D v i)) ≤ extra t T b D :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => sum_nonneg (fun _ _ => mark_nn _))
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cmp
    (mul_nonneg ((hg 0).1.trans (hg 0).2) feenn)) (Znn t S)
  change Z t 41 S + _ ≤ _
  linarith only [h]
end Flux

end
end RegularMajority.Smooth

module

public import Conjectures.MajorityRegular.Average

/-!
# The cost of adding one trial with a weight
-/

@[expose] public section

namespace RegularMajority.Smooth
noncomputable section
open Finset
open scoped Classical

variable {V I : Type*} [Fintype V] {t : Tests V I} {S : System V I} {n : ℕ}

section Gains
variable {g : ℕ → ℝ} {H : ℝ} {A : Finset V} {b : Draw V}

def edge (A : Finset V) (b : Draw V) (g : ℕ → ℝ) (c : Draw V) :=
  g (hits A b c + 1)

/-- A short test is inexpensive already. For a full test charge the
grid, averaged over the nine available sites. -/
lemma smoothed_pivot (ht : Setup t) (ih : Earlier t 41 weight n)
    (hf : Fits t S) (hn : S.keys.card < n)
    {i : I} (hi : i ∉ S.keys) {T : Finset V} {v : V} (hT : T ⊆ t.trials i)
    (hv : v ∈ t.trials i) (hvt : v ∉ T) (hsize : T.card ≤ 82)
    (ha : T.card = 82 → 9 ≤ (A \ insert (t.center i) (t.trials i)).card)
    (hg : ∀ j, 0 ≤ g j ∧ g j ≤ H) (henv : Envelope g H) (b : Draw V) :
    tally (edge A b g) (fun c => pivot t 41 i T v c ∧ accepts t 41 S c) ≤
      H * (rho * Y * Z t 41 S) := by
  have hH := (hg 0).1.trans (hg 0).2
  rcases hsize.eq_or_lt with hfull|hshort
  · have main := smooth_aux ht ih hT hv hvt hsize b 9 le_rfl hf hn hi (ha hfull)
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 100000 by norm_num)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left main hH).trans ?_)
    · unfold tally edge
      rw [mul_sum,mul_sum]
      apply sum_le_sum
      intro c _
      rw [← mul_assoc,← mul_assoc,mul_comm H]
      exact mul_le_mul_of_nonneg_right (henv _) (mark_nn _)
    · refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right tariff_bound (mul_nonneg Ynn (Znn _ _))) hH).trans ?_
      exact le_of_eq (by ring)
  · refine (tally_cap (fun c => (hg _).2) _).trans (mul_le_mul_of_nonneg_left ?_ hH)
    exact (ih S hf hn i hi T hT v hv hvt).trans
      (mul_le_mul_of_nonneg_right (short hshort) (Znn _ _))

/-- Weighted gain at a single conflicting trial occurrence. -/
lemma trim_one (ht : Setup t) (ih : Earlier t 41 weight n)
    (hf : Fits t S) (hn : S.keys.card ≤ n) (v : V) (i : I)
    (ha : i ∈ S.keys → (S.active i).card = 83 →
      9 ≤ (A \ insert (t.center i) (t.trials i)).card)
    (hg : ∀ j, 0 ≤ g j ∧ g j ≤ H) (henv : Envelope g H) (b : Draw V) :
    tally (edge A b g) (accepts t 41 (trim S v {i})) ≤ tally (edge A b g) (accepts t 41 S) +
      H * rho * (Q-1) * Z t 41 S := by
  have hH := (hg 0).1.trans (hg 0).2
  have hw (c) : 0 ≤ edge A b g c := (hg _).1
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
    have hb' : (S.active i).card ≤ 83 := (card_le_card (hf i)).trans (ht.width i)
    have eq : insert v T = S.active i := insert_erase hv
    have hcard : T.card+1 = (S.active i).card := by rw [← card_insert_of_notMem hv',eq]
    have cond := smoothed_pivot ht ih (S := R) hf lt' hi' ht' (hf i hv) hv' (by omega)
      (fun h => ha hi (by omega)) hg henv b
    refine le_trans ?_ (add_le_add le_rfl (cond.trans ?_))
    · apply tally_cover hw
      intro c hc
      have other : accepts t 41 R c := by
        intro j hj
        obtain ⟨h1,h2⟩ := mem_sdiff.mp hj
        have htj := hc j h1
        simpa only [trim,ite_eq_right h2,R,excise] using htj
      have no : ¬violation t 41 i T c := by simpa [T,trim] using hc i hi
      by_cases h : violation t 41 i (S.active i) c
      · right
        exact ⟨(new_violation hv' (eq.symm ▸ h : violation t 41 i (insert v T) c)).resolve_left no,
          other⟩
      · left
        intro j hj
        by_cases hji : j = i
        · subst j; exact h
        exact other j (mem_sdiff.mpr ⟨hj, by simp [hji]⟩)
    · have drop := drop_cost ht.toLimited account ih hf hn i
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left drop
        (mul_nonneg rhonn Ynn)) hH).trans ?_
      unfold Q
      exact le_of_eq (by ring)
  · refine le_trans ?_ (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (mul_nonneg hH rhonn) (sub_nonneg.mpr Qge)) (Znn _ _)))
    apply tally_mono hw
    intro c hc j hj
    have htj := hc j hj
    by_cases hji : j = i
    · subst j
      have no : v ∉ S.active i := fun h => he ⟨hj,h⟩
      simpa [trim,erase_eq_of_notMem no] using htj
    · simpa [trim,hji] using htj

/-- In the exceptional case the ordinary trim cost applies. The fee
already includes the cost of all preceding trims at this site. -/
lemma trim_many (ht : Setup t) (ih : Earlier t 41 weight n)
    (hf : Fits t S) (hn : S.keys.card ≤ n) (v : V) (J : Finset I)
    (hsize : J.card ≤ 168) (F : I → Prop)
    (ha : ∀ i ∈ J, ¬F i → i ∈ S.keys → (S.active i).card = 83 →
      9 ≤ (A \ insert (t.center i) (t.trials i)).card)
    (hg : ∀ j, 0 ≤ g j ∧ g j ≤ H) (henv : Envelope g H) (b : Draw V) :
    tally (edge A b g) (accepts t 41 (trim S v J)) ≤ tally (edge A b g) (accepts t 41 S) +
      H * (rho * (Q^J.card-1) + fee * ∑ i ∈ J, mark (F i)) * Z t 41 S := by
  have hH := (hg 0).1.trans (hg 0).2
  induction J using Finset.induction_on with
  | empty => simp [trim]
  | @insert i J hi hj =>
    have eq : trim S v (insert i J) = trim (trim S v J) v {i} := by
      simp only [trim,System.mk.injEq,true_and]
      funext j
      by_cases e : j = i
      · subst j; simp [hi]
      · simp [e]
    rw [card_insert_of_notMem hi] at hsize
    have small : J.card ≤ 168 := by omega
    let R := trim S v J
    let W := edge A b g
    have cost : Z t 41 R ≤ Q^J.card * Z t 41 S :=
      deactivate_cost ht.toLimited account ih hf hn v J
    have step : tally W (accepts t 41 (trim R v {i})) - tally W (accepts t 41 R) ≤
        H * (rho * (Q-1) * Q^J.card + fee * mark (F i)) * Z t 41 S := by
      by_cases he : F i
      · have weak (j : I) : (trim R v {i}).active j ⊆ R.active j := by
          simp only [trim]
          split
          · exact erase_subset _ _
          exact Subset.rfl
        have basic : Z t 41 (trim R v {i}) ≤ Q * Z t 41 R :=
          trim_cost ht.toLimited account ih (fits_trim hf v J) hn v i
        have diff := tally_difference (W := W) (H := H) (fun _ => (hg _).2)
          (fun c hc => weakens (c := c) (t := t) (R := trim R v {i}) (S := R) Subset.rfl weak hc)
        have main : Z t 41 (trim R v {i}) - Z t 41 R ≤ (Q-1)*(Q^J.card*Z t 41 S) := by
          refine le_trans ?_ (mul_le_mul_of_nonneg_left cost (sub_nonneg.mpr Qge))
          linarith only [basic]
        have fee' := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ Qge small)
          (mul_nonneg (sub_nonneg.mpr rho_le) (sub_nonneg.mpr Qge))).trans prices.2.2.2
        refine diff.trans ((mul_le_mul_of_nonneg_left main hH).trans ?_)
        rw [show mark (F i) = 1 by simp [mark,he]]
        linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left fee' hH) (Znn t S)]
      · have hA : R.active i = S.active i := by simp [R,trim,hi]
        have step := trim_one ht ih (fits_trim hf v J) hn v i
          (fun h he' => ha i (mem_insert_self _ _) he h (by rw [hA] at he'; exact he')) hg henv b
        have c := mul_le_mul_of_nonneg_left cost
          (mul_nonneg (mul_nonneg hH rhonn) (sub_nonneg.mpr Qge))
        rw [show mark (F i) = 0 by simp [mark,he]]
        unfold W R at *
        linarith only [step,c]
    rw [eq,card_insert_of_notMem hi,pow_succ,sum_insert hi]
    have prev := hj small (fun j h => ha j (mem_insert_of_mem h))
    unfold W R at step
    linarith only [step,prev]
end Gains

end
end RegularMajority.Smooth

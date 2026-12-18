module

public import Conjectures.MajorityRegular.Grid
public import Conjectures.MajorityRegular.Relax

/-!
# Averaging over positions outside a pivotal event
-/

@[expose] public section

namespace RegularMajority.Smooth
noncomputable section
open Finset
open scoped Classical

variable {V I : Type*} [Fintype V] {t : Tests V I} {S : System V I} {n : ℕ}

lemma feenn : 0 ≤ fee := by norm_num [fee]

lemma goodnn : 0 ≤ goodInc := by norm_num [goodInc]

lemma rho_le : rho ≤ 1 := by norm_num [rho]

/-- Full incidence bounds allow us to free all colors at a site. -/
structure Setup (t : Tests V I) : Prop extends Limited t 41 84 where
  allCenters : ∀ v, ∃ J : Finset I, J.card ≤ 3 ∧ ∀ i, t.center i = v → i ∈ J
  allTrials : ∀ v, ∃ J : Finset I, J.card ≤ 252 ∧ ∀ i, v ∈ t.trials i → i ∈ J

lemma Znn (t : Tests V I) (A : System V I) : 0 ≤ Z t 41 A := mass_nn _

omit [Fintype V] in
lemma weakens {R : System V I} (hk : R.keys ⊆ S.keys) (ha : ∀ i, R.active i ⊆ S.active i)
    {c : Draw V} (hc : accepts t 41 S c) : accepts t 41 R c := by
  intro i hi h
  apply hc i (hk hi)
  exact ⟨h.1,le_trans h.2 (card_le_card (filter_subset_filter _ (ha i)))⟩

/-- Suppress all three labels at x. -/
lemma free_site (ht : Setup t) (ih : Earlier t 41 weight n)
    (hf : Fits t S) (hn : S.keys.card < n) (x : V) :
    ∃ R : System V I, Fits t R ∧ R.keys ⊆ S.keys ∧ Z t 41 R ≤ K * Z t 41 S ∧
      (∀ c, accepts t 41 S c → accepts t 41 R c) ∧ ignores {x} (accepts t 41 R) := by
  obtain ⟨J,hj,hcen⟩ := ht.allCenters x
  obtain ⟨D,hd,htri⟩ := ht.allTrials x
  let R := excise (trim S x D) J
  have hsub (i : I) : R.active i ⊆ S.active i := by
    simp only [R,excise,trim]
    split
    · exact erase_subset _ _
    exact Subset.rfl
  have hk : R.keys ⊆ S.keys := sdiff_subset
  refine ⟨R,fits_trim hf x D,hk,?_,fun _ hc => weakens hk hsub hc,?_⟩
  · have a : Z t 41 R ≤ P^J.card * Z t 41 (trim S x D) :=
      excise_cost ht.toLimited account ih (fits_trim hf x D) hn.le J
    have b : Z t 41 (trim S x D) ≤ Q^D.card * Z t 41 S :=
      deactivate_cost ht.toLimited account ih hf hn.le x D
    refine a.trans ((mul_le_mul_of_nonneg_left b (pow_nonneg (zero_le_one.trans Pge) _)).trans ?_)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Znn _ _)
    refine le_trans ?_ prices.2.1
    exact mul_le_mul (pow_le_pow_right₀ Pge hj) (pow_le_pow_right₀ Qge hd)
      (pow_nonneg (zero_le_one.trans Qge) _) (pow_nonneg (zero_le_one.trans Pge) _)
  · intro c c' ho
    have he (i : I) (hi : i ∈ R.keys) : violation t 41 i (R.active i) c ↔
        violation t 41 i (R.active i) c' := by
      have e : t.center i ∉ ({x} : Finset V) :=
        fun h => (mem_sdiff.mp hi).2 (hcen i (mem_singleton.mp h))
      have hx : x ∉ R.active i := by
        intro h
        have hD := htri i (hf i (hsub i h))
        simp [R,excise,trim,hD] at h
      have eq : hits (R.active i) (t.word i) c = hits (R.active i) (t.word i) c' := by
        unfold hits
        congr 1
        exact filter_congr fun y hy => by
          rw [ho y (fun h => hx ((mem_singleton.mp h) ▸ hy))]
      rw [violation,violation,reaches,reaches,ho _ e,eq]
    exact forall_congr' fun i => forall_congr' fun hi => not_congr (he i hi)

/-! ## Smoothing at sites outside a pivotal event -/

section Tally
variable {Ω : Type*} [Fintype Ω] {W : Ω → ℝ} {A B C : Ω → Prop} {H : ℝ}

def tally (W : Ω → ℝ) (A : Ω → Prop) : ℝ := ∑ c, W c * mark (A c)

lemma tally_mono (h : ∀ c, 0 ≤ W c) (hAB : ∀ c, A c → B c) :
    tally W A ≤ tally W B := by
  apply sum_le_sum
  intro c _
  apply mul_le_mul_of_nonneg_left _ (h c)
  by_cases ha : A c
  · simp [mark,ha,hAB c ha]
  · simpa [mark,ha] using mark_nn (B c)

lemma tally_cover (h : ∀ c, 0 ≤ W c) (hABC : ∀ c, A c → B c ∨ C c) :
    tally W A ≤ tally W B + tally W C := by
  unfold tally
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro c _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (h c)
  by_cases ha : A c
  · rcases hABC c ha with hb|hc
    · simpa [mark,ha,hb] using mark_nn (C c)
    · simpa [mark,ha,hc] using mark_nn (B c)
  · simpa [mark,ha] using add_nonneg (mark_nn (B c)) (mark_nn (C c))

lemma tally_cap (h : ∀ c, W c ≤ H) (A : Ω → Prop) : tally W A ≤ H * mass A := by
  unfold tally mass
  rw [mul_sum]
  exact sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (h c) (mark_nn _)

lemma tally_difference (h : ∀ c, W c ≤ H) (hAB : ∀ c, A c → B c) :
    tally W B - tally W A ≤ H * (mass B - mass A) := by
  unfold tally mass
  rw [← sum_sub_distrib,← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro c _
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_right (h c)
  apply sub_nonneg.mpr
  by_cases ha : A c
  · simp [mark,ha,hAB c ha]
  · simpa [mark,ha] using mark_nn (B c)

end Tally

section Smooth
variable {A : Finset V} {x : V}

/-- Average a weight over one coordinate that the event ignores. -/
lemma average_site (hx : x ∈ A) (b : Draw V) (E : Draw V → Prop) (hE : ignores {x} E)
    (f g : ℕ → ℝ) (hfg : ∀ j, 2 * f j + f (j+1) ≤ 3 * g j) :
    tally (fun c => f (hits A b c)) E ≤ tally (fun c => g (hits (A.erase x) b c)) E := by
  let j := fun c => hits (A.erase x) b c
  let F := fun c => (f (j c + 1) - f (j c)) * mark (E c)
  have ind : ∀ c d : Draw V, (∀ y, y ≠ x → c y = d y) → F c = F d := by
    intro c d h
    have e : j c = j d := by
      unfold j hits
      congr 1
      exact filter_congr fun y hy => by rw [h y (mem_erase.mp hy).1]
    unfold F
    rw [e,hE c d (fun y hy => h y (by simpa using hy))]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 3 by norm_num)
  conv_rhs => rw [← add_zero (3 * _),← balanced x (b x) F ind]
  unfold tally
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro c _
  have e : hits A b c = if c x = b x then j c + 1 else j c := by
    conv_lhs => rw [← insert_erase hx, hits, filter_insert]
    by_cases he : c x = b x <;> simp [j,hits,he]
  have h := mul_le_mul_of_nonneg_right (hfg (j c)) (mark_nn (E c))
  change 3 * (f (hits A b c) * _) ≤ 3 * (g (j c) * _) + _
  unfold F
  rw [e]
  split <;> linarith only [h]

lemma grid_step (i j : ℕ) :
    2 * ((grid i j - floorAt i : ℕ) : ℝ) + ((grid i (j+1) - floorAt i : ℕ) : ℝ) ≤
      3 * (grid (i+1) j : ℝ) := by
  exact_mod_cast (show 2 * (grid i j - floorAt i) + (grid i (j+1) - floorAt i) ≤
    3 * grid (i+1) j by rw [grid]; omega)

/-- Split off a constant on the original survivors. Only the positive
remainder is charged on the larger event. -/
lemma smooth_step (hx : x ∈ A) (b : Draw V) (i : ℕ) (E R : Draw V → Prop)
    (he : ∀ c, E c → R c) (hr : ignores {x} R) :
    tally (fun c => grid i (hits A b c)) E ≤ (floorAt i : ℝ) * mass E +
      tally (fun c => grid (i+1) (hits (A.erase x) b c)) R := by
  let f := fun j => ((grid i j - floorAt i : ℕ) : ℝ)
  refine le_trans ?_ (add_le_add le_rfl ((tally_mono
    (W := fun c => f (hits A b c)) (fun _ => by unfold f; positivity) he).trans
    (average_site hx b R hr f _ (grid_step i))))
  unfold mass tally
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro c _
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (mark_nn _)
  unfold f
  dsimp only
  exact_mod_cast (show grid i (hits A b c) ≤ floorAt i + (grid i (hits A b c) - floorAt i) by
    omega)

omit [Fintype V] in
lemma pivot_ignores {i : I} {T : Finset V} {v : V}
    (h : x ∉ insert (t.center i) (t.trials i)) (hT : T ⊆ t.trials i) (hv : v ∈ t.trials i) :
    ignores {x} (pivot t 41 i T v) := by
  intro c d ho
  have e : hits T (t.word i) c = hits T (t.word i) d := by
    unfold hits
    congr 1
    exact filter_congr fun y hy => by
      rw [ho y (fun h' => h ((mem_singleton.mp h') ▸ mem_insert_of_mem (hT hy)))]
  unfold pivot fixedAt
  rw [e]
  apply and_congr_right'
  apply forall_congr'
  intro y
  apply forall_congr'
  intro hy
  have h' : y ∈ insert (t.center i) (t.trials i) := by
    rcases mem_insert.mp hy with he|hm
    · exact mem_insert.mpr (Or.inl he)
    · exact mem_insert_of_mem ((mem_singleton.mp hm).symm ▸ hv)
  rw [ho y (fun h'' => h ((mem_singleton.mp h'') ▸ h'))]

/-- Every recursive call uses the same missing test and still has
strictly fewer keys than the outer system. -/
lemma smooth_aux (ht : Setup t) (ih : Earlier t 41 weight n)
    {i : I} {T : Finset V} {v : V} (hT : T ⊆ t.trials i)
    (hv : v ∈ t.trials i) (hvt : v ∉ T) (hsize : T.card ≤ 82) (b : Draw V)
    (k : ℕ) (hk : k ≤ 9) (hf : Fits t S) (hn : S.keys.card < n) (hi : i ∉ S.keys)
    (ha : k ≤ (A \ insert (t.center i) (t.trials i)).card) :
    tally (fun c => grid (9-k) (hits A b c))
        (fun c => pivot t 41 i T v c ∧ accepts t 41 S c) ≤
      tariff k * (Y * Z t 41 S) := by
  have control (R : System V I) (hr : Fits t R) (hl : R.keys.card < n) (hi' : i ∉ R.keys) :
      mass (fun c => pivot t 41 i T v c ∧ accepts t 41 R c) ≤ Y * Z t 41 R :=
    (ih R hr hl i hi' T hT v hv hvt).trans
      (mul_le_mul_of_nonneg_right (account.largest _ hsize) (Znn _ _))
  induction k generalizing S A with
  | zero =>
    have le (j : ℕ) : grid 9 j ≤ floorAt 9 := by
      by_cases hj : j < 23
      · simpa only [decide_eq_true_eq] using checked grid_check hj
      · rw [grid_zero _ _ (by omega)]
        exact Nat.zero_le _
    refine (tally_cap (H := tariff 0) (fun c => ?_) _).trans
      (mul_le_mul_of_nonneg_left (control S hf hn hi) (tariff_nn _))
    rw [tariff]
    exact_mod_cast le (hits A b c)
  | succ k rec =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A \ insert (t.center i) (t.trials i)).card by omega)
    obtain ⟨hxa,hxt⟩ := mem_sdiff.mp hx
    obtain ⟨R,hr,hrk,hcost,he,hrx⟩ := free_site ht ih hf hn x
    have size : k ≤ (A.erase x \ insert (t.center i) (t.trials i)).card := by
      have e : A.erase x \ insert (t.center i) (t.trials i) =
          (A \ insert (t.center i) (t.trials i)).erase x := by
        ext y
        simp [and_assoc]
      rw [e,card_erase_of_mem hx]
      omega
    have hi' : i ∉ R.keys := fun h => hi (hrk h)
    have lt' := lt_of_le_of_lt (card_le_card hrk) hn
    have step := smooth_step hxa b (8-k) (fun c => pivot t 41 i T v c ∧ accepts t 41 S c)
      (fun c => pivot t 41 i T v c ∧ accepts t 41 R c)
      (fun c h => ⟨h.1,he c h.2⟩)
      (fun c d h => and_congr (pivot_ignores hxt hT hv c d h) (hrx c d h))
    rw [show 9-(k+1) = 8-k by omega,tariff,add_mul]
    rw [show 8-k+1 = 9-k by omega] at step
    refine step.trans (add_le_add (mul_le_mul_of_nonneg_left (control S hf hn hi)
      (by positivity)) ((rec (by omega) hr lt' hi' size).trans ?_))
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcost Ynn) (tariff_nn _)).trans ?_
    exact le_of_eq (by ring)

end Smooth

end
end RegularMajority.Smooth

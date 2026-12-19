import Conjectures.YanPengSparsePerfection.Greedy
import Conjectures.YanPengSparsePerfection.Injection
import Conjectures.YanPengSparsePerfection.LLL

/-!
# Finishing the embedding: bad prescriptions, loads, and the local lemma (steps 2 and 3)
-/

open Finset

set_option linter.unusedSectionVars false

namespace YanPengSparsePerfection

section

variable {α V : Type*} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]

/-- The defining property of a bad event. -/
def evPred (Miss : Finset (Finset V)) (U : Finset α) (f₀ : α → V) (W : Finset V)
    (i : Finset α × (α → V)) : Prop :=
  ¬ i.1 ⊆ U ∧ (∀ u : α, (u ∉ i.1 ∨ u ∈ U) → i.2 u = f₀ u) ∧ (∀ u ∈ i.1, u ∉ U → i.2 u ∈ W) ∧
    i.1.image i.2 ∈ Miss

instance (Miss : Finset (Finset V)) (U : Finset α) (f₀ : α → V) (W : Finset V) :
    DecidablePred (evPred Miss U f₀ W) := fun i => by unfold evPred; infer_instance

/-- Bad events: an edge with an unmapped vertex together with a prescription of its
unmapped vertices into `W` completing a missing set. -/
def evs (Miss : Finset (Finset V)) (F : Finset (Finset α)) (U : Finset α) (f₀ : α → V)
    (W : Finset V) : Finset (Finset α × (α → V)) :=
  (F ×ˢ (univ : Finset (α → V))).filter (evPred Miss U f₀ W)

theorem mem_evs {Miss : Finset (Finset V)} {F : Finset (Finset α)} {U : Finset α} {f₀ : α → V}
    {W : Finset V} {i : Finset α × (α → V)} :
    i ∈ evs Miss F U f₀ W ↔ i.1 ∈ F ∧ ¬ i.1 ⊆ U ∧
      (∀ u : α, (u ∉ i.1 ∨ u ∈ U) → i.2 u = f₀ u) ∧ (∀ u ∈ i.1, u ∉ U → i.2 u ∈ W) ∧
      i.1.image i.2 ∈ Miss := by
  unfold evs
  rw [mem_filter, mem_product]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, mem_univ _⟩, h.2⟩⟩

/-- The event of a prescription. -/
def Aev (U : Finset α) (f₀ : α → V) (W : Finset V) (i : Finset α × (α → V)) : Finset (α → V) :=
  Ωh U f₀ W (i.1 \ U) i.2

theorem mem_avoid {X ι : Type*} [DecidableEq X] {Ω : Finset X} {A : ι → Finset X}
    {S : Finset ι} {g : X} : g ∈ avoid Ω A S ↔ g ∈ Ω ∧ ∀ j ∈ S, g ∉ A j := by
  unfold avoid; rw [mem_filter]

theorem finish_of_avoid {r : ℕ} {T : Finset V} {Miss G : Finset (Finset V)}
    {F : Finset (Finset α)} (hF : IsUniform r F)
    (hMiss : ∀ M, M ⊆ T → M.card = r → M ∉ G → M ∈ Miss)
    {U : Finset α} {f₀ : α → V} (hinj : Set.InjOn f₀ ↑U) (hT : ∀ u ∈ U, f₀ u ∈ T)
    (hcl : Clique Miss (U.image f₀)) {W : Finset V} (hWT : W ⊆ T) (hBW : ∀ u ∈ U, f₀ u ∉ W)
    (h : (avoid (Ωset U f₀ W) (Aev U f₀ W) (evs Miss F U f₀ W)).Nonempty) :
    ∃ φ : α → V, Function.Injective φ ∧ ∀ e ∈ F, e.image φ ∈ G := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨hgΩ, hgav⟩ := mem_avoid.1 hg
  obtain ⟨g1, g2, g3⟩ := mem_Ωset.1 hgΩ
  have ginj : Function.Injective g := by
    intro a b hab
    by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
    · exact hinj ha hb (by rw [← g1 a ha, ← g1 b hb]; exact hab)
    · exact absurd (g2 b hb) (by rw [← hab, g1 a ha]; exact hBW a ha)
    · exact absurd (g2 a ha) (by rw [hab, g1 b hb]; exact hBW b hb)
    · exact g3 a ha b hb hab
  refine ⟨g, ginj, fun e he => ?_⟩
  by_contra hG
  have hgT : ∀ u, g u ∈ T := by
    intro u
    by_cases hu : u ∈ U
    · rw [g1 u hu]; exact hT u hu
    · exact hWT (g2 u hu)
  have hMe : e.image g ∈ Miss := hMiss _
    (fun y hy => by obtain ⟨u, _, rfl⟩ := mem_image.1 hy; exact hgT u)
    (by rw [card_image_of_injective _ ginj, hF e he]) hG
  by_cases heU : e ⊆ U
  · apply hcl _ hMe
    intro y hy
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hy
    exact mem_image.2 ⟨u, heU hu, (g1 u (heU hu)).symm⟩
  · obtain ⟨h, hh⟩ : ∃ h : α → V, h = fun u => if u ∈ e ∧ u ∉ U then g u else f₀ u :=
      ⟨_, rfl⟩
    have himg : e.image h = e.image g := by
      apply image_congr
      intro u hu
      rw [hh]
      by_cases huU : u ∈ U
      · simp only [huU, not_true_eq_false, and_false, ite_false]; exact (g1 u huU).symm
      · simp only [huU, not_false_eq_true, and_true, (mem_coe.1 hu), ite_true]
    have hev : (e, h) ∈ evs Miss F U f₀ W := by
      rw [mem_evs]
      refine ⟨he, heU, fun u hu => ?_, fun u hu huU => ?_, by rw [himg]; exact hMe⟩
      · rw [hh]
        have : ¬ (u ∈ e ∧ u ∉ U) := by tauto
        simp only [this, ite_false]
      · rw [hh]; simp only [hu, huU, not_false_eq_true, and_self, ite_true]; exact g2 u huU
    apply hgav _ hev
    rw [Aev, mem_Ωh]
    refine ⟨hgΩ, fun u hu => ?_⟩
    obtain ⟨hue, huU⟩ := mem_sdiff.1 hu
    rw [hh]; simp only [hue, huU, not_false_eq_true, and_self, ite_true]

theorem avoid_nonempty_of_sum {X ι : Type*} [DecidableEq X] (Ω : Finset X) (I : Finset ι)
    (A : ι → Finset X) (h : ∑ i ∈ I, (A i).card < Ω.card) : (avoid Ω A I).Nonempty := by
  rw [← card_pos]
  have h1 : Ω.filter (fun g => ¬ ∀ j ∈ I, g ∉ A j) ⊆ I.biUnion A := by
    intro g hg
    have := (mem_filter.1 hg).2
    push Not at this
    obtain ⟨j, hj, hgj⟩ := this
    exact mem_biUnion.2 ⟨j, hj, hgj⟩
  have h2 := (card_le_card h1).trans card_biUnion_le
  have h3 := card_filter_add_card_filter_not (s := Ω) (fun g => ∀ j ∈ I, g ∉ A j)
  unfold avoid
  omega

theorem Ωset_nonempty {U : Finset α} {f₀ : α → V} {W : Finset V}
    (hcard : (univ \ U).card ≤ W.card) : (Ωset U f₀ W).Nonempty := by
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le (α := {u // u ∈ univ \ U})
    (β := {y // y ∈ W}) (by simp only [Fintype.card_coe]; exact hcard)
  have hmem : ∀ u, u ∉ U → u ∈ univ \ U := fun u hu => mem_sdiff.2 ⟨mem_univ u, hu⟩
  refine ⟨fun u => if hu : u ∈ U then f₀ u else (emb ⟨u, hmem u hu⟩).1, ?_⟩
  rw [mem_Ωset]
  refine ⟨fun u hu => by simp only [hu, dite_true], fun u hu => by
    simp only [hu, dite_false]; exact (emb _).2, ?_⟩
  intro u hu v hv huv
  simp only [hu, hv, dite_false] at huv
  have := emb.injective (Subtype.ext huv)
  exact congrArg Subtype.val this

theorem fiber_card {r : ℕ} (hr : 1 ≤ r) {Miss : Finset (Finset V)}
    (hMc : ∀ M ∈ Miss, M.card = r) {F : Finset (Finset α)} {U : Finset α} {f₀ : α → V}
    {W : Finset V} {e : Finset α} (he : e.card = r) (Q : (α → V) → Prop) [DecidablePred Q]
    (Pred : Finset V → Prop) [DecidablePred Pred]
    (hQ : ∀ h, (e, h) ∈ evs Miss F U f₀ W → Q h → Pred (e.image h)) :
    (univ.filter (fun h => (e, h) ∈ evs Miss F U f₀ W ∧ Q h)).card ≤
      r ^ r * (Miss.filter (fun M => img U f₀ e ⊆ M ∧ Pred M)).card := by
  apply card_le_mul_card_image_of_maps_to (f := fun h => e.image h)
  · intro h hh
    obtain ⟨hev, hq⟩ := (mem_filter.1 hh).2
    obtain ⟨_, _, h3, _, h5⟩ := mem_evs.1 hev
    refine mem_filter.2 ⟨h5, ?_, hQ h hev hq⟩
    intro y hy
    unfold img at hy
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hy
    obtain ⟨hue, huU⟩ := mem_inter.1 hu
    exact mem_image.2 ⟨u, hue, h3 u (Or.inr huU)⟩
  · intro M hM
    have hMr : M.card = r := hMc M (mem_filter.1 hM).1
    calc _ ≤ (Fintype.piFinset (fun u => if u ∈ e ∧ u ∉ U then M else {f₀ u})).card := by
          apply card_le_card
          intro h hh
          obtain ⟨hh1, hh2⟩ := mem_filter.1 hh
          obtain ⟨hev, _⟩ := (mem_filter.1 hh1).2
          obtain ⟨_, _, h3, _, _⟩ := mem_evs.1 hev
          rw [Fintype.mem_piFinset]
          intro u
          by_cases hu : u ∈ e ∧ u ∉ U
          · rw [iteT hu, ← hh2]; exact mem_image_of_mem h hu.1
          · rw [iteF hu]
            apply mem_singleton.2
            apply h3
            tauto
      _ ≤ r ^ r := by
          rw [Fintype.card_piFinset]
          calc ∏ u, (if u ∈ e ∧ u ∉ U then M else {f₀ u}).card
              = ∏ u, (if u ∈ e ∧ u ∉ U then r else 1) := by
                apply prod_congr rfl
                intro u _
                by_cases hu : u ∈ e ∧ u ∉ U
                · rw [iteT hu, iteT hu, hMr]
                · rw [iteF hu, iteF hu, card_singleton]
            _ = r ^ (univ.filter (fun u => u ∈ e ∧ u ∉ U)).card := by
                rw [prod_ite, prod_const, prod_const_one, mul_one]
            _ ≤ r ^ r := pow_le_pow_right₀ hr (by
                calc _ ≤ e.card := card_le_card (fun u hu => (mem_filter.1 hu).2.1)
                  _ = r := he)

theorem img_card {U : Finset α} {f₀ : α → V} (hinj : Set.InjOn f₀ ↑U) (e : Finset α) :
    (img U f₀ e).card + (e \ U).card = e.card := by
  unfold img
  rw [card_image_of_injOn (hinj.mono (by intro x hx; exact (mem_inter.1 hx).2)),
    card_inter_add_card_sdiff]

/-- Total probability of the prescriptions of one edge. -/
theorem edge_sum {r N : ℕ} (hr : 1 ≤ r) (hNpos : 0 < N) {Miss : Finset (Finset V)}
    (hMc : ∀ M ∈ Miss, M.card = r) {F : Finset (Finset α)} {U : Finset α} {f₀ : α → V}
    {W : Finset V} (hw : (N : ℝ) / 2 ≤ W.card + 1 - r) {e : Finset α} (he : e.card = r)
    (Q : (α → V) → Prop) [DecidablePred Q] (Pred : Finset V → Prop) [DecidablePred Pred]
    (hQ : ∀ h, (e, h) ∈ evs Miss F U f₀ W → Q h → Pred (e.image h)) :
    ∑ _h ∈ univ.filter (fun h => (e, h) ∈ evs Miss F U f₀ W ∧ Q h),
        1 / (W.card.descFactorial (e \ U).card : ℝ) ≤
      (r : ℝ) ^ r * 2 ^ r * (Miss.filter (fun M => img U f₀ e ⊆ M ∧ Pred M)).card /
        (N : ℝ) ^ (e \ U).card := by
  rw [sum_const, nsmul_eq_mul]
  have hj : (e \ U).card ≤ r := he ▸ card_le_card sdiff_subset
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hjw : (e \ U).card ≤ W.card + 1 := by
    have : (r : ℝ) < W.card + 1 := by linarith
    have : r < W.card + 1 := by exact_mod_cast this
    omega
  have hdesc : ((N : ℝ) / 2) ^ (e \ U).card ≤ (W.card.descFactorial (e \ U).card : ℝ) := by
    have h1 := Nat.pow_sub_le_descFactorial W.card (e \ U).card
    have h2 : (((W.card + 1 - (e \ U).card : ℕ) : ℝ)) ^ (e \ U).card ≤
        (W.card.descFactorial (e \ U).card : ℝ) := by exact_mod_cast h1
    have h3 : (N : ℝ) / 2 ≤ ((W.card + 1 - (e \ U).card : ℕ) : ℝ) := by
      rw [Nat.cast_sub hjw]; push_cast
      have : ((e \ U).card : ℝ) ≤ r := by exact_mod_cast hj
      linarith
    exact (pow_le_pow_left₀ (by positivity) h3 _).trans h2
  have hfib := fiber_card hr hMc he Q Pred hQ (F := F) (W := W)
  have hfib' : ((univ.filter (fun h => (e, h) ∈ evs Miss F U f₀ W ∧ Q h)).card : ℝ) ≤
      (r : ℝ) ^ r * (Miss.filter (fun M => img U f₀ e ⊆ M ∧ Pred M)).card := by
    exact_mod_cast hfib
  have hp : 1 / (W.card.descFactorial (e \ U).card : ℝ) ≤ 2 ^ r / (N : ℝ) ^ (e \ U).card := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hdesc) (by positivity), one_mul]
    calc (N : ℝ) ^ (e \ U).card = 2 ^ (e \ U).card * ((N : ℝ) / 2) ^ (e \ U).card := by
          rw [div_pow]; field_simp
      _ ≤ 2 ^ r * (W.card.descFactorial (e \ U).card : ℝ) := by
          apply mul_le_mul (pow_le_pow_right₀ (by norm_num) hj) hdesc (by positivity)
            (by positivity)
  calc ((univ.filter (fun h => (e, h) ∈ evs Miss F U f₀ W ∧ Q h)).card : ℝ) *
        (1 / (W.card.descFactorial (e \ U).card : ℝ))
      ≤ ((r : ℝ) ^ r * (Miss.filter (fun M => img U f₀ e ⊆ M ∧ Pred M)).card) *
        (2 ^ r / (N : ℝ) ^ (e \ U).card) :=
        mul_le_mul hfib' hp (by positivity) (by positivity)
    _ = _ := by ring

theorem sum_evs_filter {Miss : Finset (Finset V)} {F : Finset (Finset α)} {U : Finset α}
    {f₀ : α → V} {W : Finset V} (P : Finset α × (α → V) → Prop) [DecidablePred P]
    (f : Finset α × (α → V) → ℝ) :
    ∑ i ∈ (evs Miss F U f₀ W).filter P, f i =
      ∑ e ∈ F, ∑ h ∈ univ.filter (fun h => (e, h) ∈ evs Miss F U f₀ W ∧ P (e, h)), f (e, h) := by
  have : (evs Miss F U f₀ W).filter P =
      (F ×ˢ (univ : Finset (α → V))).filter (fun i => i ∈ evs Miss F U f₀ W ∧ P i) := by
    ext i
    simp only [mem_filter, mem_product, mem_univ, and_true]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(mem_evs.1 h1).1, h1, h2⟩
    · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  rw [this, sum_filter, sum_product]
  apply sum_congr rfl
  intro e _
  rw [sum_filter]

theorem cnt_mem_sum {r : ℕ} {T : Finset V} {Miss : Finset (Finset V)}
    (hM : ∀ M ∈ Miss, M ⊆ T ∧ M.card = r) (S : Finset V) :
    ∑ y ∈ T, (Miss.filter (fun M => S ⊆ M ∧ y ∈ M)).card ≤ r * cnt Miss S := by
  unfold cnt
  have h1 : ∀ y ∈ T, (Miss.filter (fun M => S ⊆ M ∧ y ∈ M)).card =
      ∑ M ∈ Miss.filter (fun M => S ⊆ M), if y ∈ M then 1 else 0 := by
    intro y _
    rw [sum_boole, filter_filter, Nat.cast_id]
  rw [sum_congr rfl h1, sum_comm, card_eq_sum_ones (filter _ _), mul_sum]
  apply sum_le_sum
  intro M hM'
  rw [sum_boole, Nat.cast_id, mul_one]
  calc _ ≤ M.card := card_le_card (fun y hy => (mem_filter.1 hy).2)
    _ = r := (hM M (mem_filter.1 hM').1).2


/-- Probability of a prescription event. -/
noncomputable def pev (U : Finset α) (W : Finset V) (i : Finset α × (α → V)) : ℝ :=
  1 / (W.card.descFactorial (i.1 \ U).card : ℝ)

theorem pev_nonneg (U : Finset α) (W : Finset V) (i : Finset α × (α → V)) : 0 ≤ pev U W i := by
  unfold pev; positivity

/-- Raw load of a host vertex. -/
noncomputable def rawload (r N : ℕ) (Miss : Finset (Finset V)) (F : Finset (Finset α))
    (U : Finset α) (f₀ : α → V) (y : V) : ℝ :=
  ∑ e ∈ F, (r : ℝ) ^ r * 2 ^ r * (Miss.filter (fun M => img U f₀ e ⊆ M ∧ y ∈ M)).card /
    (N : ℝ) ^ (e \ U).card

theorem rawload_nonneg (r N : ℕ) (Miss : Finset (Finset V)) (F : Finset (Finset α))
    (U : Finset α) (f₀ : α → V) (y : V) : 0 ≤ rawload r N Miss F U f₀ y := by
  unfold rawload; exact sum_nonneg (fun _ _ => by positivity)

theorem qv_img {r N : ℕ} {Miss : Finset (Finset V)} {U : Finset α} {f₀ : α → V}
    (hinj : Set.InjOn f₀ ↑U) {e : Finset α} (he : e.card = r) :
    qv r N Miss (img U f₀ e) = cnt Miss (img U f₀ e) / (N : ℝ) ^ (e \ U).card := by
  unfold qv
  have := img_card hinj e
  rw [show r - (img U f₀ e).card = (e \ U).card by omega]

theorem sum_qv_le_Pot (r N : ℕ) (hr : 1 ≤ r) (Miss : Finset (Finset V)) (F : Finset (Finset α))
    (U : Finset α) (f₀ : α → V) :
    ∑ e ∈ F, qv r N Miss (img U f₀ e) ≤ Pot r N (8 * r) Miss F U f₀ := by
  unfold Pot
  apply sum_le_sum
  intro e _
  have h1 : (1 : ℝ) ≤ 8 * r := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  calc qv r N Miss (img U f₀ e) = 1 * qv r N Miss (img U f₀ e) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (one_le_pow₀ h1) (qv_nonneg _ _ _ _)

theorem sum_rawload {r N : ℕ} {T : Finset V} {Miss : Finset (Finset V)}
    (hM : ∀ M ∈ Miss, M ⊆ T ∧ M.card = r) {F : Finset (Finset α)} (hF : IsUniform r F)
    {U : Finset α} {f₀ : α → V} (hinj : Set.InjOn f₀ ↑U) :
    ∑ y ∈ T, rawload r N Miss F U f₀ y ≤
      (r : ℝ) ^ (r + 1) * 2 ^ r * ∑ e ∈ F, qv r N Miss (img U f₀ e) := by
  unfold rawload
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro e he
  rw [← sum_div, ← mul_sum, qv_img hinj (hF e he)]
  have h1 : (∑ y ∈ T, ((Miss.filter (fun M => img U f₀ e ⊆ M ∧ y ∈ M)).card : ℝ)) ≤
      r * cnt Miss (img U f₀ e) := by exact_mod_cast cnt_mem_sum hM _
  calc (r : ℝ) ^ r * 2 ^ r * (∑ y ∈ T, ((Miss.filter (fun M => img U f₀ e ⊆ M ∧ y ∈ M)).card : ℝ))
        / (N : ℝ) ^ (e \ U).card
      ≤ (r : ℝ) ^ r * 2 ^ r * (r * cnt Miss (img U f₀ e)) / (N : ℝ) ^ (e \ U).card := by
        gcongr
    _ = _ := by ring

theorem ev_facts {r : ℕ} {Miss : Finset (Finset V)} (hMc : ∀ M ∈ Miss, M.card = r)
    {F : Finset (Finset α)} (hF : IsUniform r F) {U : Finset α} {f₀ : α → V} {W : Finset V}
    {i : Finset α × (α → V)} (hi : i ∈ evs Miss F U f₀ W) :
    i.1.card = r ∧ Set.InjOn i.2 ↑i.1 ∧ (i.1 \ U).Nonempty ∧ (∀ u ∈ i.1 \ U, i.2 u ∈ W) := by
  obtain ⟨heF, heU, _, h4, h5⟩ := mem_evs.1 hi
  have hc : i.1.card = r := hF _ heF
  refine ⟨hc, ?_, ?_, fun u hu => h4 u (mem_sdiff.1 hu).1 (mem_sdiff.1 hu).2⟩
  · apply card_image_iff.1; rw [hMc _ h5, hc]
  · rw [sdiff_nonempty]; exact heU

theorem Aev_card {r : ℕ} {Miss : Finset (Finset V)} (hMc : ∀ M ∈ Miss, M.card = r)
    {F : Finset (Finset α)} (hF : IsUniform r F) {U : Finset α} {f₀ : α → V} {W : Finset V}
    (hBW : ∀ u ∈ U, f₀ u ∉ W) {i : Finset α × (α → V)} (hi : i ∈ evs Miss F U f₀ W) :
    (Ωset U f₀ W).card = (Aev U f₀ W i).card * W.card.descFactorial (i.1 \ U).card := by
  obtain ⟨_, hinj, _, hW⟩ := ev_facts hMc hF hi
  exact (prescription_bounds hBW (fun u hu => (mem_sdiff.1 hu).2)
    (hinj.mono (by intro x hx; exact (mem_sdiff.1 (mem_coe.1 hx)).1)) hW (Ωset U f₀ W)
    subset_rfl (fun g hg hgC => absurd hg hgC)).1

theorem dload_le {r N : ℕ} (hr : 1 ≤ r) (hNpos : 0 < N) {Miss : Finset (Finset V)}
    (hMc : ∀ M ∈ Miss, M.card = r) {F : Finset (Finset α)} (hF : IsUniform r F)
    {U : Finset α} {f₀ : α → V} (hinj : Set.InjOn f₀ ↑U) {W : Finset V}
    (hw : (N : ℝ) / 2 ≤ W.card + 1 - r) (u : α) :
    ∑ j ∈ (evs Miss F U f₀ W).filter (fun j => u ∈ j.1 \ U), pev U W j ≤
      (r : ℝ) ^ r * 2 ^ r * load r N Miss F U f₀ u := by
  rw [sum_evs_filter]
  unfold load
  rw [mul_sum, sum_filter]
  apply sum_le_sum
  intro e he
  by_cases hue : u ∈ e
  · rw [iteT hue]
    have h := edge_sum hr hNpos hMc hw (hF e he) (fun h => u ∈ (e, h).1 \ U) (fun _ => True)
      (fun _ _ _ => trivial) (F := F) (U := U) (f₀ := f₀)
    have hfl : Miss.filter (fun M => img U f₀ e ⊆ M ∧ True) = Miss.filter (fun M => img U f₀ e ⊆ M) :=
      filter_congr (fun M _ => by rw [and_true])
    rw [hfl] at h
    rw [qv_img hinj (hF e he)]
    unfold cnt
    calc _ ≤ _ := h
      _ = _ := by ring
  · rw [iteF hue]
    apply le_of_eq
    apply sum_eq_zero
    intro h hh
    exact absurd (mem_sdiff.1 (mem_filter.1 hh).2.2).1 hue

theorem iload_le {r N : ℕ} (hr : 1 ≤ r) (hNpos : 0 < N) {Miss : Finset (Finset V)}
    (hMc : ∀ M ∈ Miss, M.card = r) {F : Finset (Finset α)} (hF : IsUniform r F)
    {U : Finset α} {f₀ : α → V} {W : Finset V}
    (hw : (N : ℝ) / 2 ≤ W.card + 1 - r) (y : V) :
    ∑ j ∈ (evs Miss F U f₀ W).filter (fun j => y ∈ (j.1 \ U).image j.2), pev U W j ≤
      rawload r N Miss F U f₀ y := by
  rw [sum_evs_filter]
  unfold rawload
  apply sum_le_sum
  intro e he
  exact edge_sum hr hNpos hMc hw (hF e he) (fun h => y ∈ ((e, h).1 \ U).image (e, h).2)
    (fun M => y ∈ M) (fun h _ hq => image_subset_image sdiff_subset hq) (F := F) (U := U) (f₀ := f₀)


/-- Steps 2 and 3 of the embedding lemma: delete heavily loaded images and apply the
local lemma to the uniform random injection of the remaining vertices. -/
theorem finish_lll {r N K : ℕ} (hr : 3 ≤ r) {T : Finset V} {Miss G : Finset (Finset V)}
    (hM : ∀ M ∈ Miss, M ⊆ T ∧ M.card = r) (hMiss : ∀ M, M ⊆ T → M.card = r → M ∉ G → M ∈ Miss)
    (hN : T.card = N) (hNpos : 0 < N) {F : Finset (Finset α)} (hF : IsUniform r F)
    (hK1 : 2 * ((8 * r : ℝ) ^ r * F.card * qv r N Miss ∅) ≤
      K * (8 * r) * (1 / (8 * r * r ^ r * 2 ^ r)))
    (hK3 : ((4 * r ^ 2 + 1) * K + r : ℝ) ≤ N / 2) (hK4 : 4 * r ^ 2 * K + Fintype.card α ≤ N)
    {U : Finset α} {f₀ : α → V} (hinj : Set.InjOn f₀ ↑U) (hT : ∀ u ∈ U, f₀ u ∈ T)
    (hcl : Clique Miss (U.image f₀)) (hk : U.card ≤ K)
    (hP : Pot r N (8 * r) Miss F U f₀ ≤ (8 * r : ℝ) ^ r * F.card * qv r N Miss ∅)
    (hload : ∀ v, v ∉ U → load r N Miss F U f₀ v ≤ 1 / (8 * r * r ^ r * 2 ^ r)) :
    ∃ φ : α → V, Function.Injective φ ∧ ∀ e ∈ F, e.image φ ∈ G := by
  have hMc : ∀ M ∈ Miss, M.card = r := fun M hM' => (hM M hM').2
  have hr1 : 1 ≤ r := by omega
  obtain ⟨P₀, hP₀⟩ : ∃ P : ℝ, P = (8 * r : ℝ) ^ r * F.card * qv r N Miss ∅ := ⟨_, rfl⟩
  rw [← hP₀] at hK1 hP
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (r : ℝ) ^ r * 2 ^ r := ⟨_, rfl⟩
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hc0 : 0 < c := by rw [hc]; positivity
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hK1' : 2 * (c * P₀) ≤ K := by
    have e1 : (K : ℝ) * (8 * r) * (1 / (8 * r * r ^ r * 2 ^ r)) = K / c := by
      rw [hc]; field_simp
    rw [e1] at hK1
    have := mul_le_mul_of_nonneg_left hK1 hc0.le
    rw [mul_div_cancel₀ _ hc0.ne'] at this
    linarith
  obtain ⟨B, hB⟩ : ∃ B, B = U.image f₀ := ⟨_, rfl⟩
  have hBT : B ⊆ T := by
    rw [hB]; intro y hy; obtain ⟨u, hu, rfl⟩ := mem_image.1 hy; exact hT u hu
  have hBc : B.card = U.card := by rw [hB]; exact card_image_of_injOn hinj
  obtain ⟨Y, hY⟩ : ∃ Y : Finset V,
      Y = T.filter (fun y => 1 / (8 * r) < rawload r N Miss F U f₀ y) := ⟨_, rfl⟩
  have hYc : (Y.card : ℝ) ≤ 4 * r ^ 2 * K := by
    have h1 := card_filter_lt_mul_le T (rawload r N Miss F U f₀)
      (fun y _ => rawload_nonneg r N Miss F U f₀ y) (1 / (8 * r))
    rw [← hY] at h1
    have h2 := sum_rawload hM hF hinj (N := N)
    have h3 := (sum_qv_le_Pot r N hr1 Miss F U f₀).trans hP
    have h4 : (r : ℝ) ^ (r + 1) * 2 ^ r = r * c := by rw [hc]; ring
    have h5 : (Y.card : ℝ) * (1 / (8 * r)) ≤ r * (c * P₀) := by
      calc (Y.card : ℝ) * (1 / (8 * r)) ≤ _ := h1.trans h2
        _ ≤ r * c * P₀ := by rw [h4]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = r * (c * P₀) := by ring
    have h6 : (Y.card : ℝ) = (Y.card : ℝ) * (1 / (8 * r)) * (8 * r) := by field_simp
    rw [h6]
    have h7 : (r : ℝ) * (c * P₀) * (8 * r) ≤ (r : ℝ) * (K / 2) * (8 * r) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hr0.le
      linarith
    calc (Y.card : ℝ) * (1 / (8 * r)) * (8 * r) ≤ r * (c * P₀) * (8 * r) :=
          mul_le_mul_of_nonneg_right h5 (by positivity)
      _ ≤ (r : ℝ) * (K / 2) * (8 * r) := h7
      _ = 4 * r ^ 2 * K := by ring
  obtain ⟨W, hW⟩ : ∃ W : Finset V, W = (T \ B) \ Y := ⟨_, rfl⟩
  have hWT : W ⊆ T := by rw [hW]; exact sdiff_subset.trans sdiff_subset
  have hBW : ∀ u ∈ U, f₀ u ∉ W := by
    intro u hu h
    rw [hW] at h
    exact (mem_sdiff.1 (mem_sdiff.1 h).1).2 (by rw [hB]; exact mem_image_of_mem f₀ hu)
  have hWc : ((T \ B).card : ℝ) - Y.card ≤ W.card := by
    have := le_card_sdiff Y (T \ B)
    rw [← hW] at this
    have h2 : (T \ B).card ≤ W.card + Y.card := by omega
    have h3 : ((T \ B).card : ℝ) ≤ W.card + Y.card := by exact_mod_cast h2
    linarith
  have hTB : ((T \ B).card : ℝ) = N - U.card := by
    rw [card_sdiff_of_subset hBT, hN, hBc]
    have : U.card ≤ N := by
      have := card_le_card hBT; omega
    rw [Nat.cast_sub this]
  have hkR : (U.card : ℝ) ≤ K := by exact_mod_cast hk
  have hw : (N : ℝ) / 2 ≤ W.card + 1 - r := by
    have : (0 : ℝ) ≤ K := by positivity
    nlinarith
  have hcardU : (univ \ U).card ≤ W.card := by
    have h1 : ((univ \ U).card : ℝ) = Fintype.card α - U.card := by
      rw [card_sdiff_of_subset (subset_univ U), card_univ]
      rw [Nat.cast_sub (by exact card_le_univ U)]
    have h2 : (4 * r ^ 2 * K + Fintype.card α : ℝ) ≤ N := by exact_mod_cast hK4
    have : ((univ \ U).card : ℝ) ≤ W.card := by linarith
    exact_mod_cast this
  apply finish_of_avoid hF hMiss hinj hT (hB ▸ hcl) hWT hBW
  -- the local lemma
  have hΩ : 0 < (Ωset U f₀ W).card := card_pos.2 (Ωset_nonempty hcardU)
  have hd : ∀ u, ∑ j ∈ (evs Miss F U f₀ W).filter (fun j => u ∈ j.1 \ U), pev U W j ≤
      1 / (8 * r) := by
    intro u
    by_cases huU : u ∈ U
    · rw [sum_eq_zero (fun j hj => absurd huU (mem_sdiff.1 (mem_filter.1 hj).2).2)]
      positivity
    · calc _ ≤ (r : ℝ) ^ r * 2 ^ r * load r N Miss F U f₀ u :=
            dload_le hr1 hNpos hMc hF hinj hw u
        _ ≤ (r : ℝ) ^ r * 2 ^ r * (1 / (8 * r * r ^ r * 2 ^ r)) :=
            mul_le_mul_of_nonneg_left (hload u huU) (by positivity)
        _ = 1 / (8 * r) := by field_simp
  have hi : ∀ y ∈ W,
      ∑ j ∈ (evs Miss F U f₀ W).filter (fun j => y ∈ (j.1 \ U).image j.2), pev U W j ≤
        1 / (8 * r) := by
    intro y hy
    refine (iload_le hr1 hNpos hMc hF hw y).trans ?_
    have hyT : y ∈ T := hWT hy
    have hyY : y ∉ Y := by rw [hW] at hy; exact (mem_sdiff.1 hy).2
    by_contra hlt
    push Not at hlt
    exact hyY (by rw [hY]; exact mem_filter.2 ⟨hyT, hlt⟩)
  have hsum : ∀ i ∈ evs Miss F U f₀ W,
      ∑ j ∈ (evs Miss F U f₀ W).filter (fun j => ¬ Disjoint (i.1 \ U) (j.1 \ U) ∨
        ¬ Disjoint ((i.1 \ U).image i.2) ((j.1 \ U).image j.2)), pev U W j ≤ 1 / 4 := by
    intro i hi'
    obtain ⟨hic, _, _, hiW⟩ := ev_facts hMc hF hi'
    have hDc : (i.1 \ U).card ≤ r := hic ▸ card_le_card sdiff_subset
    have hIc : ((i.1 \ U).image i.2).card ≤ r := card_image_le.trans hDc
    calc _ ≤ ∑ j ∈ (evs Miss F U f₀ W).filter (fun j => ¬ Disjoint (i.1 \ U) (j.1 \ U) ∨
            ¬ Disjoint ((i.1 \ U).image i.2) ((j.1 \ U).image j.2)),
            pev U W j * (((i.1 \ U) ∩ (j.1 \ U)).card +
              (((i.1 \ U).image i.2) ∩ ((j.1 \ U).image j.2)).card) := by
          apply sum_le_sum
          intro j hj
          have hnb := (mem_filter.1 hj).2
          have h1 : (1 : ℝ) ≤ (((i.1 \ U) ∩ (j.1 \ U)).card +
              (((i.1 \ U).image i.2) ∩ ((j.1 \ U).image j.2)).card : ℕ) := by
            have : 1 ≤ ((i.1 \ U) ∩ (j.1 \ U)).card +
                (((i.1 \ U).image i.2) ∩ ((j.1 \ U).image j.2)).card := by
              rcases hnb with h | h
              · have := card_pos.2 (not_disjoint_iff_nonempty_inter.1 h); omega
              · have := card_pos.2 (not_disjoint_iff_nonempty_inter.1 h); omega
            exact_mod_cast this
          push_cast at h1
          have := pev_nonneg U W j
          nlinarith
      _ ≤ ∑ j ∈ evs Miss F U f₀ W, pev U W j * (((i.1 \ U) ∩ (j.1 \ U)).card +
              (((i.1 \ U).image i.2) ∩ ((j.1 \ U).image j.2)).card) := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          intro j _ _
          exact mul_nonneg (pev_nonneg U W j) (by positivity)
      _ = ∑ u ∈ i.1 \ U, ∑ j ∈ (evs Miss F U f₀ W).filter (fun j => u ∈ j.1 \ U), pev U W j +
          ∑ y ∈ (i.1 \ U).image i.2,
            ∑ j ∈ (evs Miss F U f₀ W).filter (fun j => y ∈ (j.1 \ U).image j.2), pev U W j := by
          have e1 : ∀ j ∈ evs Miss F U f₀ W, pev U W j * (((i.1 \ U) ∩ (j.1 \ U)).card +
              (((i.1 \ U).image i.2) ∩ ((j.1 \ U).image j.2)).card) =
              ∑ u ∈ i.1 \ U, (if u ∈ j.1 \ U then pev U W j else 0) +
              ∑ y ∈ (i.1 \ U).image i.2, (if y ∈ (j.1 \ U).image j.2 then pev U W j else 0) := by
            intro j _
            rw [← filter_mem_eq_inter, ← filter_mem_eq_inter, card_filter, card_filter]
            push_cast
            rw [mul_add, mul_sum, mul_sum]
            congr 1 <;> apply sum_congr rfl <;> intro x _ <;> split_ifs <;> ring
          rw [sum_congr rfl e1, sum_add_distrib, sum_comm, sum_comm (s := evs Miss F U f₀ W)]
          congr 1 <;> apply sum_congr rfl <;> intro x _ <;> rw [sum_filter]
      _ ≤ ∑ _u ∈ i.1 \ U, 1 / (8 * (r : ℝ)) + ∑ _y ∈ (i.1 \ U).image i.2, 1 / (8 * (r : ℝ)) := by
          apply add_le_add
          · exact sum_le_sum (fun u _ => hd u)
          · apply sum_le_sum
            intro y hy
            obtain ⟨u, hu, rfl⟩ := mem_image.1 hy
            exact hi _ (hiW u hu)
      _ ≤ (r : ℝ) * (1 / (8 * r)) + (r : ℝ) * (1 / (8 * r)) := by
          rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
          have a1 : ((i.1 \ U).card : ℝ) ≤ r := by exact_mod_cast hDc
          have a2 : (((i.1 \ U).image i.2).card : ℝ) ≤ r := by exact_mod_cast hIc
          have a3 : (0 : ℝ) ≤ 1 / (8 * r) := by positivity
          nlinarith
      _ = 1 / 4 := by field_simp; ring
  have hlll := lll (Ωset U f₀ W) (evs Miss F U f₀ W) (Aev U f₀ W)
    (fun i j => ¬ Disjoint (i.1 \ U) (j.1 \ U) ∨
      ¬ Disjoint ((i.1 \ U).image i.2) ((j.1 \ U).image j.2)) (pev U W) hΩ ?_ ?_ hsum ?_
  · exact hlll
  · -- event probabilities
    intro i hi'
    have hAc := Aev_card hMc hF hBW hi'
    have hsub : Aev U f₀ W i ⊆ Ωset U f₀ W := Ωh_subset _ _ _ _ _
    rw [inter_eq_left.2 hsub]
    have hpos : 0 < W.card.descFactorial (i.1 \ U).card := by
      rcases Nat.eq_zero_or_pos (W.card.descFactorial (i.1 \ U).card) with h | h
      · rw [h, mul_zero] at hAc; omega
      · exact h
    unfold pev
    have : ((Ωset U f₀ W).card : ℝ) = (Aev U f₀ W i).card * W.card.descFactorial (i.1 \ U).card := by
      exact_mod_cast hAc
    rw [this]
    have hp : (0 : ℝ) < W.card.descFactorial (i.1 \ U).card := by exact_mod_cast hpos
    field_simp
    exact le_refl _
  · -- each probability is small
    intro i hi'
    obtain ⟨_, _, hne, _⟩ := ev_facts hMc hF hi'
    refine le_trans ?_ (hsum i hi')
    apply single_le_sum (fun j _ => pev_nonneg U W j)
    refine mem_filter.2 ⟨hi', Or.inl ?_⟩
    rw [not_disjoint_iff_nonempty_inter, inter_self]
    exact hne
  · -- negative dependence on non-neighbours
    intro i hi' S hS hiS hnb
    obtain ⟨_, hinji, _, hiW⟩ := ev_facts hMc hF hi'
    have hsub : Aev U f₀ W i ⊆ Ωset U f₀ W := Ωh_subset _ _ _ _ _
    rw [inter_eq_left.2 hsub]
    have key := (prescription_bounds hBW (fun u hu => (mem_sdiff.1 hu).2)
      (hinji.mono (by intro x hx; exact (mem_sdiff.1 (mem_coe.1 hx)).1)) hiW
      (avoid (Ωset U f₀ W) (Aev U f₀ W) S) (avoid_subset _ _ _) ?_).2
    · exact_mod_cast key
    intro g hgΩ hgC v hv
    have hex : ∃ j ∈ S, g ∈ Aev U f₀ W j := by
      by_contra hne
      push Not at hne
      exact hgC (mem_avoid.2 ⟨hgΩ, hne⟩)
    obtain ⟨j, hjS, hgj⟩ := hex
    have hnbj := hnb j hjS
    push Not at hnbj
    obtain ⟨hdD, hdI⟩ := hnbj
    obtain ⟨_, _, _, hjW⟩ := ev_facts hMc hF (hS hjS)
    intro hsw
    apply (mem_avoid.1 hsw).2 j hjS
    rw [Aev, mem_Ωh] at hgj ⊢
    have hvU : v ∉ U := (mem_sdiff.1 hv).2
    refine ⟨swap_mem_Ωset hBW hgΩ ((mem_Ωset.1 hgΩ).2.1 v hvU) (hiW v hv), fun u hu => ?_⟩
    have huU : u ∉ U := (mem_sdiff.1 hu).2
    have h1 : g u ≠ g v := by
      intro h
      have := (mem_Ωset.1 hgΩ).2.2 u huU v hvU h
      subst this
      exact disjoint_left.1 hdD hv hu
    have h2 : g u ≠ i.2 v := by
      intro h
      rw [hgj.2 u hu] at h
      exact disjoint_left.1 hdI (mem_image_of_mem i.2 hv) (h ▸ mem_image_of_mem j.2 hu)
    show Equiv.swap (g v) (i.2 v) (g u) = j.2 u
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2, hgj.2 u hu]

/-- The union-bound case of the embedding lemma. -/
theorem finish_union {r N : ℕ} (hr : 2 ≤ r) {T : Finset V} {Miss G : Finset (Finset V)}
    (hM : ∀ M ∈ Miss, M ⊆ T ∧ M.card = r) (hMiss : ∀ M, M ⊆ T → M.card = r → M ∉ G → M ∈ Miss)
    (hN : T.card = N) (hNpos : 0 < N) {F : Finset (Finset α)} (hF : IsUniform r F)
    (hNr : 2 * r ≤ N) (ht : Fintype.card α ≤ N)
    (hsmall : (F.card : ℝ) * r ^ r * 2 ^ r * qv r N Miss ∅ < 1) (y₀ : V) :
    ∃ φ : α → V, Function.Injective φ ∧ ∀ e ∈ F, e.image φ ∈ G := by
  have hMc : ∀ M ∈ Miss, M.card = r := fun M hM' => (hM M hM').2
  have hr1 : 1 ≤ r := by omega
  have hBW : ∀ u ∈ (∅ : Finset α), (fun _ : α => y₀) u ∉ T := fun u hu => absurd hu (notMem_empty u)
  have hcl : Clique Miss ((∅ : Finset α).image (fun _ : α => y₀)) := by
    intro M hMm hsub
    have h1 := hMc M hMm
    rw [image_empty, subset_empty] at hsub
    subst hsub
    rw [card_empty] at h1
    omega
  apply finish_of_avoid (U := ∅) (f₀ := fun _ : α => y₀) (W := T) hF hMiss (by simp) (by simp)
    hcl subset_rfl hBW
  apply avoid_nonempty_of_sum
  have hw : (N : ℝ) / 2 ≤ T.card + 1 - r := by
    rw [hN]
    have : (2 * r : ℝ) ≤ N := by exact_mod_cast hNr
    linarith
  have hΩ : 0 < (Ωset (∅ : Finset α) (fun _ : α => y₀) T).card := by
    apply card_pos.2 (Ωset_nonempty _)
    rw [sdiff_empty, card_univ, hN]; exact ht
  have hNr' : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hA : ∀ i ∈ evs Miss F (∅ : Finset α) (fun _ : α => y₀) T,
      ((Aev (∅ : Finset α) (fun _ : α => y₀) T i).card : ℝ) = (Ωset (∅ : Finset α) (fun _ : α => y₀) T).card * pev (∅ : Finset α) T i := by
    intro i hi
    have hAc := Aev_card hMc hF hBW hi
    have hpos : 0 < T.card.descFactorial (i.1 \ ∅).card := by
      rcases Nat.eq_zero_or_pos (T.card.descFactorial (i.1 \ ∅).card) with h | h
      · rw [h, mul_zero] at hAc; omega
      · exact h
    have hp : (0 : ℝ) < T.card.descFactorial (i.1 \ ∅).card := by exact_mod_cast hpos
    have : ((Ωset (∅ : Finset α) (fun _ : α => y₀) T).card : ℝ) =
        (Aev (∅ : Finset α) (fun _ : α => y₀) T i).card * T.card.descFactorial (i.1 \ ∅).card := by
      exact_mod_cast hAc
    rw [this]; unfold pev; field_simp
  have hsum : ∑ i ∈ evs Miss F (∅ : Finset α) (fun _ : α => y₀) T, pev (∅ : Finset α) T i < 1 := by
    have h0 : evs Miss F (∅ : Finset α) (fun _ : α => y₀) T = (evs Miss F (∅ : Finset α) (fun _ : α => y₀) T).filter (fun _ => True) :=
      (filter_true_of_mem (fun _ _ => trivial)).symm
    rw [h0, sum_evs_filter]
    calc _ ≤ ∑ e ∈ F, (r : ℝ) ^ r * 2 ^ r * cnt Miss ∅ / (N : ℝ) ^ r := by
          apply sum_le_sum
          intro e he
          have h := edge_sum hr1 hNpos hMc hw (hF e he) (fun _ => True) (fun _ => True)
            (fun _ _ _ => trivial) (F := F) (U := ∅) (f₀ := fun _ => y₀)
          have himg : img ∅ (fun _ : α => y₀) e = ∅ := by unfold img; rw [inter_empty, image_empty]
          refine le_trans h (le_of_eq ?_)
          have hfl : Miss.filter (fun M => (∅ : Finset V) ⊆ M ∧ True) =
              Miss.filter (fun M => (∅ : Finset V) ⊆ M) :=
            filter_congr (fun M _ => by rw [and_true])
          rw [himg, sdiff_empty, hF e he, hfl]
          rfl
      _ = (F.card : ℝ) * r ^ r * 2 ^ r * qv r N Miss ∅ := by
          rw [sum_const, nsmul_eq_mul]; unfold qv; rw [card_empty, Nat.sub_zero]; ring
      _ < 1 := hsmall
  have : (∑ i ∈ evs Miss F (∅ : Finset α) (fun _ : α => y₀) T, ((Aev (∅ : Finset α) (fun _ : α => y₀) T i).card : ℝ)) <
      (Ωset (∅ : Finset α) (fun _ : α => y₀) T).card := by
    rw [sum_congr rfl hA, ← mul_sum]
    have : (0 : ℝ) < (Ωset (∅ : Finset α) (fun _ : α => y₀) T).card := by exact_mod_cast hΩ
    nlinarith
  exact_mod_cast this

end

end YanPengSparsePerfection

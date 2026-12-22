import Conjectures.YanPengSparsePerfection.Basic

/-!
# The greedy start of the embedding (step 1 of the embedding lemma)

Weights are normalised as `qv S = c(S) / N^(r - |S|)`, where `c(S)` counts missing
`r`-sets of the host containing `S`.  The averaging identity then reads
`∑_{y ∉ S} qv (S ∪ {y}) ≤ r N qv S`, which is why the potential uses the base `8 r`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace YanPengSparsePerfection

section

variable {α V : Type*} [Fintype α] [DecidableEq α] [DecidableEq V]

/-- Number of missing sets containing `S`. -/
def cnt (Miss : Finset (Finset V)) (S : Finset V) : ℕ := (Miss.filter (fun M => S ⊆ M)).card

/-- Normalised conditional failure weight. -/
noncomputable def qv (r N : ℕ) (Miss : Finset (Finset V)) (S : Finset V) : ℝ :=
  (cnt Miss S : ℝ) / (N : ℝ) ^ (r - S.card)

theorem qv_nonneg (r N : ℕ) (Miss : Finset (Finset V)) (S : Finset V) : 0 ≤ qv r N Miss S := by
  unfold qv; positivity

theorem cnt_insert_sum {r : ℕ} {T : Finset V} {Miss : Finset (Finset V)}
    (hM : ∀ M ∈ Miss, M ⊆ T ∧ M.card = r) (S : Finset V) :
    ∑ y ∈ T \ S, cnt Miss (insert y S) ≤ r * cnt Miss S := by
  unfold cnt
  have h1 : ∀ y ∈ T \ S, (Miss.filter (fun M => insert y S ⊆ M)).card =
      ∑ M ∈ Miss.filter (fun M => S ⊆ M), if y ∈ M then 1 else 0 := by
    intro y _
    rw [sum_boole, filter_filter, Nat.cast_id]
    congr 1
    apply filter_congr
    intro M _
    rw [insert_subset_iff]; tauto
  rw [sum_congr rfl h1, sum_comm, card_eq_sum_ones (filter _ _), mul_sum]
  apply sum_le_sum
  intro M hM'
  rw [sum_boole, Nat.cast_id, mul_one]
  calc _ ≤ M.card := card_le_card (fun y hy => (mem_filter.1 hy).2)
    _ = r := (hM M (mem_filter.1 hM').1).2

theorem sum_qv_insert {r N : ℕ} {T : Finset V} {Miss : Finset (Finset V)}
    (hM : ∀ M ∈ Miss, M ⊆ T ∧ M.card = r) (hNpos : 0 < N) (S : Finset V) (hS : S.card < r) :
    ∑ y ∈ T \ S, qv r N Miss (insert y S) ≤ r * N * qv r N Miss S := by
  have hcard : ∀ y ∈ T \ S, (insert y S).card = S.card + 1 :=
    fun y hy => card_insert_of_notMem (mem_sdiff.1 hy).2
  have hpow : (N : ℝ) ^ (r - S.card) = N * (N : ℝ) ^ (r - (S.card + 1)) := by
    rw [← pow_succ']; congr 1; omega
  have e1 : ∑ y ∈ T \ S, qv r N Miss (insert y S) =
      (∑ y ∈ T \ S, (cnt Miss (insert y S) : ℝ)) / (N : ℝ) ^ (r - (S.card + 1)) := by
    rw [sum_div]
    apply sum_congr rfl
    intro y hy
    unfold qv; rw [hcard y hy]
  have hc' : (∑ y ∈ T \ S, (cnt Miss (insert y S) : ℝ)) ≤ r * cnt Miss S := by
    exact_mod_cast cnt_insert_sum hM S
  have hNp : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hP : (0 : ℝ) < (N : ℝ) ^ (r - (S.card + 1)) := by positivity
  rw [e1, div_le_iff₀ hP]
  have : (r : ℝ) * N * qv r N Miss S * (N : ℝ) ^ (r - (S.card + 1)) = r * cnt Miss S := by
    unfold qv; rw [hpow]; field_simp
  linarith

theorem card_filter_lt_mul_le {β : Type*} (s : Finset β) (f : β → ℝ) (hf : ∀ x ∈ s, 0 ≤ f x)
    (a : ℝ) : ((s.filter (fun x => a < f x)).card : ℝ) * a ≤ ∑ x ∈ s, f x := by
  calc ((s.filter (fun x => a < f x)).card : ℝ) * a = ∑ x ∈ s.filter (fun x => a < f x), a := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ s.filter (fun x => a < f x), f x := sum_le_sum (fun x hx => (mem_filter.1 hx).2.le)
    _ ≤ ∑ x ∈ s, f x :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x hx _ => hf x hx)

/-- Image of the mapped part of an edge. -/
def img (U : Finset α) (f₀ : α → V) (e : Finset α) : Finset V := (e ∩ U).image f₀

/-- The potential `P`. -/
noncomputable def Pot (r N : ℕ) (κ : ℝ) (Miss : Finset (Finset V)) (F : Finset (Finset α))
    (U : Finset α) (f₀ : α → V) : ℝ :=
  ∑ e ∈ F, κ ^ (e \ U).card * qv r N Miss (img U f₀ e)

/-- The load of an unmapped vertex. -/
noncomputable def load (r N : ℕ) (Miss : Finset (Finset V)) (F : Finset (Finset α))
    (U : Finset α) (f₀ : α → V) (v : α) : ℝ :=
  ∑ e ∈ F.filter (fun e => v ∈ e), qv r N Miss (img U f₀ e)

/-- The clique potential `Q`. -/
noncomputable def Qp (r N : ℕ) (L : ℝ) (Miss : Finset (Finset V)) (B : Finset V) : ℝ :=
  ∑ S ∈ B.powerset.filter (fun S => S.card ≤ r - 1), L ^ (r - 1 - S.card) * qv r N Miss S

/-- No missing set lies inside `B`. -/
def Clique (Miss : Finset (Finset V)) (B : Finset V) : Prop := ∀ M ∈ Miss, ¬ M ⊆ B

theorem Pot_nonneg (r N : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) (Miss : Finset (Finset V))
    (F : Finset (Finset α)) (U : Finset α) (f₀ : α → V) : 0 ≤ Pot r N κ Miss F U f₀ :=
  sum_nonneg (fun _ _ => mul_nonneg (pow_nonneg hκ _) (qv_nonneg _ _ _ _))

theorem Qp_nonneg (r N : ℕ) {L : ℝ} (hL : 0 ≤ L) (Miss : Finset (Finset V)) (B : Finset V) :
    0 ≤ Qp r N L Miss B :=
  sum_nonneg (fun _ _ => mul_nonneg (pow_nonneg hL _) (qv_nonneg _ _ _ _))

theorem Qp_insert (r N : ℕ) (L : ℝ) (Miss : Finset (Finset V)) {B : Finset V} {y : V}
    (hy : y ∉ B) :
    Qp r N L Miss (insert y B) = Qp r N L Miss B +
      ∑ S ∈ B.powerset.filter (fun S => S.card + 1 ≤ r - 1),
        L ^ (r - 1 - (S.card + 1)) * qv r N Miss (insert y S) := by
  unfold Qp
  rw [powerset_insert, filter_union, sum_union]
  · congr 1
    rw [filter_image, sum_image]
    · apply sum_congr
      · apply filter_congr
        intro S hS
        rw [card_insert_of_notMem (fun h => hy (mem_powerset.1 hS h))]
      · intro S hS
        rw [card_insert_of_notMem (fun h => hy (mem_powerset.1 (mem_filter.1 hS).1 h))]
    · intro S hS S' hS' h
      have h1 : y ∉ S := fun h' => hy (mem_powerset.1 (mem_filter.1 hS).1 h')
      have h2 : y ∉ S' := fun h' => hy (mem_powerset.1 (mem_filter.1 hS').1 h')
      have := congrArg (fun X => X.erase y) h
      simp only [erase_insert h1, erase_insert h2] at this
      exact this
  · rw [disjoint_left]
    intro S hS hS'
    obtain ⟨hS1, _⟩ := mem_filter.1 hS
    obtain ⟨hS2, _⟩ := mem_filter.1 hS'
    obtain ⟨S', _, rfl⟩ := mem_image.1 hS2
    exact hy (mem_powerset.1 hS1 (mem_insert_self y S'))

theorem image_update_insert {U : Finset α} {f₀ : α → V} {v : α} (hv : v ∉ U) (y : V) :
    (insert v U).image (Function.update f₀ v y) = insert y (U.image f₀) := by
  rw [image_insert, Function.update_self]
  congr 1
  apply image_congr
  intro u hu
  exact Function.update_of_ne (by rintro rfl; exact hv hu) _ _

theorem injOn_update_insert {U : Finset α} {f₀ : α → V} (hinj : Set.InjOn f₀ ↑U) {v : α}
    (hv : v ∉ U) {y : V} (hy : y ∉ U.image f₀) :
    Set.InjOn (Function.update f₀ v y) ↑(insert v U) := by
  intro a ha b hb hab
  simp only [coe_insert, Set.mem_insert_iff, mem_coe] at ha hb
  have hupd : ∀ u ∈ U, Function.update f₀ v y u = f₀ u :=
    fun u hu => Function.update_of_ne (by rintro rfl; exact hv hu) _ _
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · rfl
  · rw [Function.update_self, hupd b hb] at hab
    exact absurd (mem_image.2 ⟨b, hb, hab.symm⟩) hy
  · rw [Function.update_self, hupd a ha] at hab
    exact absurd (mem_image.2 ⟨a, ha, hab⟩) hy
  · rw [hupd a ha, hupd b hb] at hab
    exact hinj ha hb hab

theorem img_update_of_mem {U : Finset α} {f₀ : α → V} {v : α} (hv : v ∉ U) (y : V)
    {e : Finset α} (he : v ∈ e) :
    img (insert v U) (Function.update f₀ v y) e = insert y (img U f₀ e) := by
  unfold img
  rw [inter_insert_of_mem he, image_insert, Function.update_self]
  congr 1
  apply image_congr
  intro u hu
  exact Function.update_of_ne (by rintro rfl; exact hv (mem_inter.1 hu).2) _ _

theorem img_update_of_notMem {U : Finset α} {f₀ : α → V} {v : α} (y : V)
    {e : Finset α} (he : v ∉ e) :
    img (insert v U) (Function.update f₀ v y) e = img U f₀ e := by
  unfold img
  rw [inter_insert_of_notMem he]
  apply image_congr
  intro u hu
  exact Function.update_of_ne (by rintro rfl; exact he (mem_inter.1 hu).1) _ _

theorem Pot_update {r N : ℕ} {κ : ℝ} {Miss : Finset (Finset V)} {F : Finset (Finset α)}
    {U : Finset α} {f₀ : α → V} {v : α} (hv : v ∉ U) (y : V) :
    Pot r N κ Miss F (insert v U) (Function.update f₀ v y) =
      Pot r N κ Miss F U f₀ - ∑ e ∈ F.filter (fun e => v ∈ e), κ ^ (e \ U).card * qv r N Miss (img U f₀ e)
      + ∑ e ∈ F.filter (fun e => v ∈ e), κ ^ ((e \ U).card - 1) * qv r N Miss (insert y (img U f₀ e)) := by
  unfold Pot
  rw [← sum_filter_add_sum_filter_not F (fun e => v ∈ e),
    ← sum_filter_add_sum_filter_not F (fun e => v ∈ e)]
  have h1 : ∑ e ∈ F.filter (fun e => v ∈ e),
      κ ^ (e \ insert v U).card * qv r N Miss (img (insert v U) (Function.update f₀ v y) e) =
      ∑ e ∈ F.filter (fun e => v ∈ e), κ ^ ((e \ U).card - 1) * qv r N Miss (insert y (img U f₀ e)) := by
    apply sum_congr rfl
    intro e he
    have he' := (mem_filter.1 he).2
    rw [img_update_of_mem hv y he', sdiff_insert, card_erase_of_mem (mem_sdiff.2 ⟨he', hv⟩)]
  have h2 : ∑ e ∈ F.filter (fun e => ¬ v ∈ e),
      κ ^ (e \ insert v U).card * qv r N Miss (img (insert v U) (Function.update f₀ v y) e) =
      ∑ e ∈ F.filter (fun e => ¬ v ∈ e), κ ^ (e \ U).card * qv r N Miss (img U f₀ e) := by
    apply sum_congr rfl
    intro e he
    have he' := (mem_filter.1 he).2
    rw [img_update_of_notMem y he', sdiff_insert_of_notMem he']
  rw [h1, h2]; ring


theorem extend_step {r N K : ℕ} (hr : 2 ≤ r) {T : Finset V} {Miss : Finset (Finset V)}
    (hM : ∀ M ∈ Miss, M ⊆ T ∧ M.card = r) (hN : T.card = N) (hNpos : 0 < N)
    {F : Finset (Finset α)} (hF : IsUniform r F) (hK : 1 ≤ K) (h8K : 8 * K ≤ N)
    {U : Finset α} {f₀ : α → V} (hinj : Set.InjOn f₀ ↑U) (hT : ∀ u ∈ U, f₀ u ∈ T)
    (hcl : Clique Miss (U.image f₀)) (hk : U.card ≤ K)
    (hQ : Qp r N (8 * r * K) Miss (U.image f₀) ≤ 1 / 8)
    {v : α} (hv : v ∉ U) {ε : ℝ} (hε : 0 < ε) (hload : ε < load r N Miss F U f₀ v) :
    ∃ y ∈ T, y ∉ U.image f₀ ∧ Clique Miss (insert y (U.image f₀)) ∧
      Qp r N (8 * r * K) Miss (insert y (U.image f₀)) ≤
        Qp r N (8 * r * K) Miss (U.image f₀) + 1 / (16 * K) ∧
      Pot r N (8 * r) Miss F (insert v U) (Function.update f₀ v y) ≤
        Pot r N (8 * r) Miss F U f₀ - 8 * r * ε / 2 := by
  obtain ⟨B, hB⟩ : ∃ B, B = U.image f₀ := ⟨_, rfl⟩
  rw [← hB] at hcl hQ ⊢
  have hBT : B ⊆ T := by
    rw [hB]; intro y hy; obtain ⟨u, hu, rfl⟩ := mem_image.1 hy; exact hT u hu
  have hBc : B.card = U.card := by rw [hB]; exact card_image_of_injOn hinj
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have h8KN : (8 : ℝ) * K ≤ N := by exact_mod_cast h8K
  have hkK : (U.card : ℝ) ≤ K := by exact_mod_cast hk
  -- incident potential
  obtain ⟨Pv, hPv⟩ : ∃ Pv : ℝ, Pv = ∑ e ∈ F.filter (fun e => v ∈ e),
      (8 * r : ℝ) ^ (e \ U).card * qv r N Miss (img U f₀ e) := ⟨_, rfl⟩
  have hSe : ∀ e ∈ F.filter (fun e => v ∈ e),
      img U f₀ e ⊆ B ∧ (img U f₀ e).card < r ∧ 1 ≤ (e \ U).card := by
    intro e he
    obtain ⟨heF, hve⟩ := mem_filter.1 he
    refine ⟨?_, ?_, ?_⟩
    · rw [hB]; exact image_subset_image inter_subset_right
    · calc (img U f₀ e).card ≤ (e ∩ U).card := card_image_le
        _ < e.card := card_lt_card ⟨inter_subset_left, fun h => hv (mem_inter.1 (h hve)).2⟩
        _ = r := hF e heF
    · exact card_pos.2 ⟨v, mem_sdiff.2 ⟨hve, hv⟩⟩
  have h8r : (1 : ℝ) ≤ 8 * r := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
    linarith
  have hPvload : 8 * r * load r N Miss F U f₀ v ≤ Pv := by
    rw [hPv]; unfold load; rw [mul_sum]
    apply sum_le_sum; intro e he
    apply mul_le_mul_of_nonneg_right _ (qv_nonneg _ _ _ _)
    exact le_self_pow₀ h8r (by have := (hSe e he).2.2; omega)
  have hεPv : 8 * r * ε < Pv := by
    have : 8 * r * ε < 8 * r * load r N Miss F U f₀ v :=
      mul_lt_mul_of_pos_left hload (by positivity)
    linarith
  have hPvpos : 0 < Pv := by
    have : 0 < 8 * r * ε := by positivity
    linarith
  -- new incident potential
  obtain ⟨newinc, hni⟩ : ∃ f : V → ℝ, ∀ y, f y = ∑ e ∈ F.filter (fun e => v ∈ e),
      (8 * r : ℝ) ^ ((e \ U).card - 1) * qv r N Miss (insert y (img U f₀ e)) :=
    ⟨_, fun _ => rfl⟩
  have hni0 : ∀ y ∈ T \ B, 0 ≤ newinc y := by
    intro y _; rw [hni]
    exact sum_nonneg (fun e _ => mul_nonneg (by positivity) (qv_nonneg _ _ _ _))
  have hX2sum : ∑ y ∈ T \ B, newinc y ≤ N * Pv / 8 := by
    rw [sum_congr rfl (fun y _ => hni y), sum_comm, hPv, mul_sum, sum_div]
    apply sum_le_sum; intro e he
    obtain ⟨h1, h2, h3⟩ := hSe e he
    rw [← mul_sum]
    have hs : ∑ y ∈ T \ B, qv r N Miss (insert y (img U f₀ e)) ≤
        ∑ y ∈ T \ img U f₀ e, qv r N Miss (insert y (img U f₀ e)) :=
      sum_le_sum_of_subset_of_nonneg (sdiff_subset_sdiff (subset_refl T) h1)
        (fun _ _ _ => qv_nonneg _ _ _ _)
    have hq := sum_qv_insert hM hNpos _ h2
    have hpow : (8 * r : ℝ) ^ (e \ U).card = 8 * r * (8 * r : ℝ) ^ ((e \ U).card - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hpow]
    calc (8 * r : ℝ) ^ ((e \ U).card - 1) * ∑ y ∈ T \ B, qv r N Miss (insert y (img U f₀ e))
        ≤ (8 * r : ℝ) ^ ((e \ U).card - 1) * (r * N * qv r N Miss (img U f₀ e)) :=
          mul_le_mul_of_nonneg_left (hs.trans hq) (by positivity)
      _ = N * (8 * r * (8 * r : ℝ) ^ ((e \ U).card - 1) * qv r N Miss (img U f₀ e)) / 8 := by
          ring
  obtain ⟨X2, hX2⟩ : ∃ X, X = (T \ B).filter (fun y => Pv / 2 < newinc y) := ⟨_, rfl⟩
  have hX2c : (X2.card : ℝ) ≤ N / 4 := by
    have := card_filter_lt_mul_le (T \ B) newinc hni0 (Pv / 2)
    rw [← hX2] at this
    have h2 : (X2.card : ℝ) * (Pv / 2) ≤ N / 4 * (Pv / 2) := by nlinarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  -- clique potential increment
  obtain ⟨dQ, hdQ⟩ : ∃ f : V → ℝ, ∀ y, f y = ∑ S ∈ B.powerset.filter (fun S => S.card + 1 ≤ r - 1),
      (8 * r * K : ℝ) ^ (r - 1 - (S.card + 1)) * qv r N Miss (insert y S) := ⟨_, fun _ => rfl⟩
  have hdQ0 : ∀ y ∈ T \ B, 0 ≤ dQ y := by
    intro y _; rw [hdQ]
    exact sum_nonneg (fun S _ => mul_nonneg (by positivity) (qv_nonneg _ _ _ _))
  have hX3sum : ∑ y ∈ T \ B, dQ y ≤ N / (64 * K) := by
    rw [sum_congr rfl (fun y _ => hdQ y), sum_comm]
    calc ∑ S ∈ B.powerset.filter (fun S => S.card + 1 ≤ r - 1), ∑ y ∈ T \ B,
          (8 * r * K : ℝ) ^ (r - 1 - (S.card + 1)) * qv r N Miss (insert y S)
        ≤ ∑ S ∈ B.powerset.filter (fun S => S.card + 1 ≤ r - 1),
          (8 * r * K : ℝ) ^ (r - 1 - (S.card + 1)) * (r * N * qv r N Miss S) := by
          apply sum_le_sum; intro S hS
          obtain ⟨hS1, hS2⟩ := mem_filter.1 hS
          rw [← mul_sum]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hs : ∑ y ∈ T \ B, qv r N Miss (insert y S) ≤ ∑ y ∈ T \ S, qv r N Miss (insert y S) :=
            sum_le_sum_of_subset_of_nonneg (sdiff_subset_sdiff (subset_refl T) (mem_powerset.1 hS1))
              (fun _ _ _ => qv_nonneg _ _ _ _)
          exact hs.trans (sum_qv_insert hM hNpos S (by omega))
      _ = N / (8 * K) * ∑ S ∈ B.powerset.filter (fun S => S.card + 1 ≤ r - 1),
          (8 * r * K : ℝ) ^ (r - 1 - S.card) * qv r N Miss S := by
          rw [mul_sum]; apply sum_congr rfl; intro S hS
          have hc := (mem_filter.1 hS).2
          rw [show r - 1 - S.card = (r - 1 - (S.card + 1)) + 1 by omega, pow_succ]
          field_simp
      _ ≤ N / (8 * K) * Qp r N (8 * r * K) Miss B := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          unfold Qp
          apply sum_le_sum_of_subset_of_nonneg
          · intro S hS
            obtain ⟨hS1, hS2⟩ := mem_filter.1 hS
            exact mem_filter.2 ⟨hS1, by omega⟩
          · intro S _ _; exact mul_nonneg (by positivity) (qv_nonneg _ _ _ _)
      _ ≤ N / (8 * K) * (1 / 8) := mul_le_mul_of_nonneg_left hQ (by positivity)
      _ = N / (64 * K) := by field_simp; ring
  obtain ⟨X3, hX3⟩ : ∃ X, X = (T \ B).filter (fun y => 1 / (16 * K) < dQ y) := ⟨_, rfl⟩
  have hX3c : (X3.card : ℝ) ≤ N / 4 := by
    have := card_filter_lt_mul_le (T \ B) dQ hdQ0 (1 / (16 * K))
    rw [← hX3] at this
    have h2 : (X3.card : ℝ) * (1 / (16 * K)) ≤ N / 4 * (1 / (16 * K)) := by
      have : N / (64 * K) = N / 4 * (1 / (16 * (K : ℝ))) := by field_simp; ring
      linarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  -- clique spoilers
  obtain ⟨X4, hX4⟩ : ∃ X : Finset V, X = (T \ B).filter
      (fun y : V => ((B.powersetCard (r - 1)).filter (fun S => insert y S ∈ Miss)).Nonempty) := ⟨_, rfl⟩
  have hX4n : X4.card ≤ ∑ S ∈ B.powersetCard (r - 1), cnt Miss S := by
    calc X4.card ≤ ((B.powersetCard (r - 1)).biUnion
          (fun S => (T \ B).filter (fun y => insert y S ∈ Miss))).card := by
          apply card_le_card
          intro y hy
          rw [hX4] at hy
          obtain ⟨hyTB, S, hS'⟩ := mem_filter.1 hy
          obtain ⟨hS, hMS⟩ := mem_filter.1 hS'
          exact mem_biUnion.2 ⟨S, hS, mem_filter.2 ⟨hyTB, hMS⟩⟩
      _ ≤ ∑ S ∈ B.powersetCard (r - 1), ((T \ B).filter (fun y => insert y S ∈ Miss)).card :=
          card_biUnion_le
      _ ≤ _ := by
          apply sum_le_sum
          intro S hS
          have hSB := (mem_powersetCard.1 hS).1
          unfold cnt
          apply card_le_card_of_injOn (fun y => insert y S)
          · intro y hy
            obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
            exact mem_filter.2 ⟨hy2, subset_insert y S⟩
          · intro y hy y' hy' hyy
            have h1 : y ∉ S := fun h => (mem_sdiff.1 (mem_filter.1 hy).1).2 (hSB h)
            have h2 : y ∈ insert y' S := by
              have : y ∈ insert y S := mem_insert_self y S
              simp only at hyy
              rw [hyy] at this; exact this
            rcases mem_insert.1 h2 with h | h
            · exact h
            · exact absurd h h1
  have hX4c : (X4.card : ℝ) ≤ N / 8 := by
    have h1 : (X4.card : ℝ) ≤ ∑ S ∈ B.powersetCard (r - 1), (cnt Miss S : ℝ) := by
      exact_mod_cast hX4n
    have h2 : ∑ S ∈ B.powersetCard (r - 1), (cnt Miss S : ℝ) =
        N * ∑ S ∈ B.powersetCard (r - 1), (8 * r * K : ℝ) ^ (r - 1 - S.card) * qv r N Miss S := by
      rw [mul_sum]; apply sum_congr rfl; intro S hS
      have hc := (mem_powersetCard.1 hS).2
      rw [hc, Nat.sub_self, pow_zero, one_mul]
      unfold qv
      rw [hc, show r - (r - 1) = 1 by omega, pow_one]
      field_simp
    have h3 : ∑ S ∈ B.powersetCard (r - 1), (8 * r * K : ℝ) ^ (r - 1 - S.card) * qv r N Miss S ≤
        Qp r N (8 * r * K) Miss B := by
      unfold Qp
      apply sum_le_sum_of_subset_of_nonneg
      · intro S hS
        obtain ⟨hS1, hS2⟩ := mem_powersetCard.1 hS
        exact mem_filter.2 ⟨mem_powerset.2 hS1, by omega⟩
      · intro S _ _; exact mul_nonneg (by positivity) (qv_nonneg _ _ _ _)
    calc (X4.card : ℝ) ≤ N * Qp r N (8 * r * K) Miss B := by
          rw [h2] at h1; exact h1.trans (mul_le_mul_of_nonneg_left h3 hNr.le)
      _ ≤ N * (1 / 8) := mul_le_mul_of_nonneg_left hQ hNr.le
      _ = N / 8 := by ring
  -- choose a good image
  have hTB : (N : ℝ) - K ≤ (T \ B).card := by
    rw [card_sdiff_of_subset hBT, hN, hBc]
    have : U.card ≤ N := by omega
    rw [Nat.cast_sub this]; linarith
  have hlt : (X2 ∪ X3 ∪ X4).card < (T \ B).card := by
    have h1 : ((X2 ∪ X3 ∪ X4).card : ℝ) ≤ X2.card + X3.card + X4.card := by
      have := card_union_le (X2 ∪ X3) X4
      have := card_union_le X2 X3
      exact_mod_cast (by omega : (X2 ∪ X3 ∪ X4).card ≤ X2.card + X3.card + X4.card)
    have : ((X2 ∪ X3 ∪ X4).card : ℝ) < (T \ B).card := by linarith
    exact_mod_cast this
  obtain ⟨y, hyTB, hyX⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hyT : y ∈ T := (mem_sdiff.1 hyTB).1
  have hyB : y ∉ B := (mem_sdiff.1 hyTB).2
  have hy2 : ¬ Pv / 2 < newinc y := by
    intro h; apply hyX; rw [hX2]; exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hyTB, h⟩))
  have hy3 : ¬ 1 / (16 * K) < dQ y := by
    intro h; apply hyX; rw [hX3]; exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hyTB, h⟩))
  have hy4 : ¬ ((B.powersetCard (r - 1)).filter (fun S => insert y S ∈ Miss)).Nonempty := by
    intro h; apply hyX; rw [hX4]; exact mem_union_right _ (mem_filter.2 ⟨hyTB, h⟩)
  refine ⟨y, hyT, hyB, ?_, ?_, ?_⟩
  · intro M hMm hsub
    by_cases hyM : y ∈ M
    · apply hy4
      refine ⟨M.erase y, mem_filter.2 ⟨mem_powersetCard.2 ⟨?_, ?_⟩, by rw [insert_erase hyM]; exact hMm⟩⟩
      · intro x hx
        have hx1 := ne_of_mem_erase hx
        rcases mem_insert.1 (hsub (mem_of_mem_erase hx)) with h | h
        · exact absurd h hx1
        · exact h
      · rw [card_erase_of_mem hyM, (hM M hMm).2]
    · apply hcl M hMm
      intro x hx
      rcases mem_insert.1 (hsub hx) with h | h
      · exact absurd (h ▸ hx) hyM
      · exact h
  · rw [Qp_insert r N _ Miss hyB, ← hdQ y]
    push Not at hy3
    linarith
  · rw [Pot_update hv y, ← hPv, ← hni y]
    push Not at hy2
    linarith


theorem Pot_empty (r N : ℕ) (κ : ℝ) (Miss : Finset (Finset V)) {F : Finset (Finset α)}
    (hF : IsUniform r F) (f₀ : α → V) :
    Pot r N κ Miss F ∅ f₀ = κ ^ r * F.card * qv r N Miss ∅ := by
  unfold Pot img
  rw [sum_congr rfl (fun e he => by rw [sdiff_empty, inter_empty, image_empty, hF e he]),
    sum_const, nsmul_eq_mul]
  ring

theorem Qp_empty (r N : ℕ) (L : ℝ) (Miss : Finset (Finset V)) :
    Qp r N L Miss ∅ = L ^ (r - 1) * qv r N Miss ∅ := by
  unfold Qp
  rw [powerset_empty, filter_singleton, iteT (by simp), sum_singleton, card_empty, Nat.sub_zero]

/-- Step 1 of the embedding lemma: a partial injection onto a clique after which every
unmapped vertex has small load. -/
theorem greedy {r N K : ℕ} (hr : 2 ≤ r) {T : Finset V} {Miss : Finset (Finset V)}
    (hM : ∀ M ∈ Miss, M ⊆ T ∧ M.card = r) (hN : T.card = N) (hNpos : 0 < N)
    {F : Finset (Finset α)} (hF : IsUniform r F) (hK : 1 ≤ K) (h8K : 8 * K ≤ N)
    {ε : ℝ} (hε : 0 < ε)
    (hK1 : 2 * ((8 * r : ℝ) ^ r * F.card * qv r N Miss ∅) ≤ K * (8 * r) * ε)
    (hQ0 : (8 * r * K : ℝ) ^ (r - 1) * qv r N Miss ∅ ≤ 1 / 16) (y₀ : V) :
    ∃ U : Finset α, ∃ f₀ : α → V, Set.InjOn f₀ ↑U ∧ (∀ u ∈ U, f₀ u ∈ T) ∧
      Clique Miss (U.image f₀) ∧ U.card ≤ K ∧
      Pot r N (8 * r) Miss F U f₀ ≤ (8 * r : ℝ) ^ r * F.card * qv r N Miss ∅ ∧
      ∀ v, v ∉ U → load r N Miss F U f₀ v ≤ ε := by
  obtain ⟨P₀, hP₀⟩ : ∃ P : ℝ, P = (8 * r : ℝ) ^ r * F.card * qv r N Miss ∅ := ⟨_, rfl⟩
  rw [← hP₀] at hK1 ⊢
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hc : 0 < 8 * (r : ℝ) * ε := by positivity
  have bound : ∀ (U : Finset α) (f₀ : α → V),
      Pot r N (8 * r) Miss F U f₀ ≤ P₀ - U.card * (8 * r * ε / 2) → U.card ≤ K := by
    intro U f₀ h
    have h0 := Pot_nonneg r N (by positivity : (0 : ℝ) ≤ 8 * r) Miss F U f₀
    have h1 : (U.card : ℝ) * (8 * r * ε) ≤ K * (8 * r * ε) := by nlinarith
    have := le_of_mul_le_mul_right h1 hc
    exact_mod_cast this
  have key : ∀ n : ℕ, ∀ (U : Finset α) (f₀ : α → V), K - U.card ≤ n → Set.InjOn f₀ ↑U →
      (∀ u ∈ U, f₀ u ∈ T) → Clique Miss (U.image f₀) →
      Qp r N (8 * r * K) Miss (U.image f₀) ≤ (8 * r * K : ℝ) ^ (r - 1) * qv r N Miss ∅ +
        U.card / (16 * K) →
      Pot r N (8 * r) Miss F U f₀ ≤ P₀ - U.card * (8 * r * ε / 2) →
      ∃ U : Finset α, ∃ f₀ : α → V, Set.InjOn f₀ ↑U ∧ (∀ u ∈ U, f₀ u ∈ T) ∧
        Clique Miss (U.image f₀) ∧ U.card ≤ K ∧ Pot r N (8 * r) Miss F U f₀ ≤ P₀ ∧
        ∀ v, v ∉ U → load r N Miss F U f₀ v ≤ ε := by
    intro n
    induction n with
    | zero => ?_
    | succ n ih => ?_
    all_goals
      intro U f₀ hn hinj hT hcl hQ hP
      have hk := bound U f₀ hP
      have hkR : (U.card : ℝ) ≤ K := by exact_mod_cast hk
      have hQ' : Qp r N (8 * r * K) Miss (U.image f₀) ≤ 1 / 8 := by
        have : (U.card : ℝ) / (16 * K) ≤ 1 / 16 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        linarith
      by_cases hall : ∀ v, v ∉ U → load r N Miss F U f₀ v ≤ ε
      · refine ⟨U, f₀, hinj, hT, hcl, hk, ?_, hall⟩
        have : 0 ≤ (U.card : ℝ) * (8 * r * ε / 2) := by positivity
        linarith
      push Not at hall
      obtain ⟨v, hv, hlv⟩ := hall
      obtain ⟨y, hyT, hyB, hcl', hQn, hPn⟩ :=
        extend_step hr hM hN hNpos hF hK h8K hinj hT hcl hk hQ' hv hε hlv
      have hcard : (insert v U).card = U.card + 1 := card_insert_of_notMem hv
      have hP' : Pot r N (8 * r) Miss F (insert v U) (Function.update f₀ v y) ≤
          P₀ - (insert v U).card * (8 * r * ε / 2) := by
        rw [hcard]; push_cast; linarith
      have hk' := bound _ _ hP'
      rw [hcard] at hk'
    · omega
    · apply ih (insert v U) (Function.update f₀ v y) (by rw [hcard]; omega)
        (injOn_update_insert hinj hv hyB)
      · intro u hu
        rcases mem_insert.1 hu with rfl | hu'
        · rw [Function.update_self]; exact hyT
        · rw [Function.update_of_ne (by intro h; subst h; exact hv hu')]; exact hT u hu'
      · rw [image_update_insert hv y]; exact hcl'
      · rw [image_update_insert hv y, hcard]; push_cast
        have : (U.card : ℝ) / (16 * K) + 1 / (16 * K) = (U.card + 1) / (16 * K) := by ring
        linarith
      · exact hP'
  have := key K ∅ (fun _ => y₀) (by simp) (by simp) (by simp) ?_
    (by rw [image_empty, Qp_empty, card_empty]; simp)
    (by rw [Pot_empty r N _ Miss hF, card_empty, hP₀]; simp)
  · exact this
  · intro M hMm hsub
    have h1 := (hM M hMm).2
    rw [image_empty, subset_empty] at hsub
    subst hsub
    rw [card_empty] at h1
    omega

end

end YanPengSparsePerfection

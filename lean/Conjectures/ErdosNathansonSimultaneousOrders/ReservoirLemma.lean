import Conjectures.ErdosNathansonSimultaneousOrders.Sidonize

/-!
# The sparse Sidon set with many disjoint representations for `w ≥ 4`

This is the lemma of `reservoir.md`, followed by the sparse-set requirements of `sets.md`.
-/

namespace ErdosNathansonSimultaneousOrders

open MeasureTheory Filter Finset Topology
open scoped ENNReal

/-- Almost surely the values of a short linear form on the random set have density zero. -/
lemma ae_values {α : ℝ} (h0 : 0 < α) {j : ℕ} (hj : 0 < j) (hjα : (j : ℝ) * α < 1)
    (c : Fin j → ℤ) (hc : ∀ i, c i ≠ 0) :
    ∀ᵐ ω ∂resμ α, Tendsto (fun X : ℕ => (({t : ℤ | |t| ≤ (X : ℤ) ∧ ∃ s : Sol c t,
      ω ∈ inc s.supp}.ncard : ℝ) / X)) atTop (𝓝 0) := by
  classical
  have h1 : α < 1 := lt_of_le_of_lt (le_mul_of_one_le_left h0.le (by exact_mod_cast hj)) hjα
  obtain ⟨C, hC, hsum⟩ := sol_tsum h0 hj hjα c hc
  set β : ℝ := (j : ℝ) * α with hβ
  have hβ0 : 0 < β := mul_pos (by exact_mod_cast hj) h0
  set e : ℝ := (1 + β) / 2 with he
  have he0 : 0 < e := by rw [he]; linarith
  have he1 : e < 1 := by rw [he]; linarith
  set Ev : ℤ → Set (ℕ → Bool) := fun t => {ω | ∃ s : Sol c t, ω ∈ inc s.supp} with hEv
  set I : ℕ → Finset ℤ := fun m => Finset.Icc (-(2 ^ m : ℕ) : ℤ) ((2 ^ m : ℕ) : ℤ) with hI
  set N : ℕ → (ℕ → Bool) → ℕ := fun m ω => ((I m).filter fun t => ω ∈ Ev t).card with hN
  have hEvm : ∀ t, MeasurableSet (Ev t) := by
    intro t
    have : Ev t = ⋃ s : Sol c t, inc s.supp := by ext ω; simp [hEv]
    rw [this]
    exact MeasurableSet.iUnion fun s => measurableSet_inc _
  have hEvle : ∀ t : ℤ, (resμ α).real (Ev t) ≤ C * (1 + |(t : ℝ)|) ^ (β - 1) := by
    intro t
    have : Ev t = ⋃ s : Sol c t, inc s.supp := by ext ω; simp [hEv]
    rw [measureReal_def, this]
    refine ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg hC (Real.rpow_nonneg (by positivity) _)) ?_
    exact (measure_iUnion_le _).trans (hsum t)
  -- the expected number of represented values
  have hE : ∀ m : ℕ, ∑ t ∈ I m, (resμ α).real (Ev t) ≤
      C * (2 * (((2 ^ m + 1 : ℕ) : ℝ) ^ β / β)) := by
    intro m
    set X := 2 ^ m with hX
    have hone : ∑ n ∈ Finset.range (X + 1), (1 + (n : ℝ)) ^ (β - 1) ≤
        ((X + 1 : ℕ) : ℝ) ^ β / β := by
      have h2 := sum_rpow_le hβ0 hjα (X + 1)
      rw [Finset.sum_range_succ'] at h2
      have e3 : ∑ n ∈ Finset.range (X + 1), (1 + (n : ℝ)) ^ (β - 1) =
          ∑ n ∈ Finset.range (X + 1), ((n + 1 : ℕ) : ℝ) ^ (β - 1) :=
        Finset.sum_congr rfl fun n _ => by push_cast; rw [add_comm]
      have h0' : (0 : ℝ) ≤ ((0 : ℕ) : ℝ) ^ (β - 1) := Real.rpow_nonneg (Nat.cast_nonneg 0) _
      rw [e3]
      exact le_trans (le_add_of_nonneg_right h0') h2
    refine (Finset.sum_le_sum fun t _ => hEvle t).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have hsub : I m ⊆ (Finset.range (X + 1)).image (fun n : ℕ => (n : ℤ)) ∪
        (Finset.range (X + 1)).image (fun n : ℕ => -(n : ℤ)) := by
      intro t ht
      rw [hI, Finset.mem_Icc, ← hX] at ht
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      rcases le_total 0 t with h | h
      · exact Or.inl ⟨t.toNat, Finset.mem_range.2 (by omega), Int.toNat_of_nonneg h⟩
      · exact Or.inr ⟨(-t).toNat, Finset.mem_range.2 (by omega), by omega⟩
    have hf : ∀ t : ℤ, 0 ≤ (1 + |(t : ℝ)|) ^ (β - 1) := fun t =>
      Real.rpow_nonneg (by positivity) _
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => hf t).trans ?_
    have h3 := Finset.sum_union_inter (s₁ := (Finset.range (X + 1)).image (fun n : ℕ => (n : ℤ)))
      (s₂ := (Finset.range (X + 1)).image (fun n : ℕ => -(n : ℤ)))
      (f := fun t : ℤ => (1 + |(t : ℝ)|) ^ (β - 1))
    refine le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun t _ => hf t))
      (h3.le.trans ?_)
    rw [Finset.sum_image (fun a _ b _ h => by exact_mod_cast h),
      Finset.sum_image (fun a _ b _ h => by simpa using h), two_mul]
    refine add_le_add (le_trans (le_of_eq ?_) hone) (le_trans (le_of_eq ?_) hone)
    · exact Finset.sum_congr rfl fun n _ => by simp
    · exact Finset.sum_congr rfl fun n _ => by simp
  have hNm : ∀ m : ℕ, (resμ α).real {ω | ((2 : ℝ) ^ m) ^ e ≤ N m ω} ≤
      C * (2 * (2 ^ β / β)) * ((2 : ℝ) ^ (β - e)) ^ m := by
    intro m
    set Y : (ℕ → Bool) → ℝ := fun ω => ∑ t ∈ I m, (Ev t).indicator 1 ω with hY
    have hi : ∀ t, Integrable ((Ev t).indicator (1 : (ℕ → Bool) → ℝ)) (resμ α) := fun t =>
      (integrable_const (1 : ℝ)).indicator (hEvm t)
    have hYN : ∀ ω, Y ω = N m ω := by
      intro ω
      simp only [hY, hN, Set.indicator_apply, Pi.one_apply]
      rw [Finset.sum_boole]
    have hMk := mul_meas_ge_le_integral_of_nonneg (μ := resμ α) (f := Y)
      (ae_of_all _ fun ω => by rw [Pi.zero_apply, hYN]; positivity)
      (integrable_finsetSum _ fun t _ => hi t) (((2 : ℝ) ^ m) ^ e)
    rw [integral_finsetSum _ (fun t _ => hi t)] at hMk
    simp only [hYN] at hMk
    have hint : ∑ t ∈ I m, ∫ ω, (Ev t).indicator (1 : (ℕ → Bool) → ℝ) ω ∂resμ α =
        ∑ t ∈ I m, (resμ α).real (Ev t) :=
      Finset.sum_congr rfl fun t _ => integral_indicator_one (hEvm t)
    rw [hint] at hMk
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ m) ^ e := Real.rpow_pos_of_pos (by positivity) _
    have hX : (((2 ^ m + 1 : ℕ) : ℝ)) ^ β ≤ 2 ^ β * ((2 : ℝ) ^ m) ^ β := by
      rw [← Real.mul_rpow zero_le_two (by positivity)]
      refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ hβ0.le
      have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
      push_cast; linarith
    have hbound := hMk.trans (hE m)
    have h4 : (resμ α).real {ω | ((2 : ℝ) ^ m) ^ e ≤ N m ω} ≤
        C * (2 * (2 ^ β * ((2 : ℝ) ^ m) ^ β / β)) / ((2 : ℝ) ^ m) ^ e := by
      rw [le_div_iff₀ hpos, mul_comm]
      refine hbound.trans ?_
      gcongr
    refine h4.trans_eq ?_
    have e1 : ((2 : ℝ) ^ (β - e)) ^ m = ((2 : ℝ) ^ m) ^ β / ((2 : ℝ) ^ m) ^ e := by
      rw [← Real.rpow_sub (by positivity), ← Real.rpow_natCast_mul zero_le_two,
        ← Real.rpow_mul_natCast zero_le_two, mul_comm]
    rw [e1]; ring
  have hgeo : Summable fun m : ℕ => C * (2 * (2 ^ β / β)) * ((2 : ℝ) ^ (β - e)) ^ m := by
    refine Summable.mul_left _ (summable_geometric_of_lt_one (Real.rpow_nonneg zero_le_two _)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by rw [he]; linarith)))
  have h := ae_eventually_notMem_of_le (μ := resμ α)
    (fun m => {ω | ((2 : ℝ) ^ m) ^ e ≤ N m ω}) _ hgeo (Eventually.of_forall fun m => by
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (hNm m))
  filter_upwards [h] with ω hω
  obtain ⟨M, hM⟩ := eventually_atTop.1 hω
  have hup : Tendsto (fun X : ℕ => (2 : ℝ) ^ e * (X : ℝ) ^ (-(1 - e))) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (show 0 < 1 - e by linarith)).comp
      tendsto_natCast_atTop_atTop).const_mul ((2 : ℝ) ^ e)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun X => by positivity) ?_
  filter_upwards [eventually_ge_atTop (2 ^ M), eventually_gt_atTop 0] with X hXM hX0
  set m := Nat.clog 2 X with hm
  have hXm : X ≤ 2 ^ m := Nat.le_pow_clog one_lt_two X
  have hmM : M ≤ m := by
    have := Nat.clog_mono_right 2 hXM
    rwa [Nat.clog_pow 2 M one_lt_two] at this
  have h2m : 2 ^ m ≤ 2 * X := by
    rcases Nat.lt_or_ge 1 X with h | h
    · have := Nat.pow_pred_clog_lt_self one_lt_two h
      rw [← hm] at this
      have hm0 : 0 < m := Nat.clog_pos one_lt_two h
      have e2 : 2 ^ m = 2 * 2 ^ m.pred := by
        rw [← pow_succ', ← Nat.succ_eq_add_one, Nat.succ_pred_eq_of_pos hm0]
      omega
    · have : X = 1 := by omega
      simp [hm, this]
  have hcount : {t : ℤ | |t| ≤ (X : ℤ) ∧ ∃ s : Sol c t, ω ∈ inc s.supp}.ncard ≤ N m ω := by
    rw [hN]
    simp only []
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun t ht => ?_) (Finset.finite_toSet _)
    rw [Finset.coe_filter]
    refine ⟨?_, ht.2⟩
    have h1 := abs_le.1 ht.1
    have h2 : (X : ℤ) ≤ ((2 ^ m : ℕ) : ℤ) := by exact_mod_cast hXm
    rw [hI, Finset.mem_Icc]
    omega
  have hN' : (N m ω : ℝ) < ((2 : ℝ) ^ m) ^ e := by
    have := hM m hmM
    simpa only [Set.mem_ofPred_eq, not_le] using this
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX0
  rw [div_le_iff₀ hXR]
  have h5 : ((2 : ℝ) ^ m) ^ e ≤ 2 ^ e * (X : ℝ) ^ e := by
    rw [← Real.mul_rpow zero_le_two hXR.le]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h2m) he0.le
  have h6 : (X : ℝ) ^ (-(1 - e)) * X = (X : ℝ) ^ e := by
    conv_lhs => arg 2; rw [← Real.rpow_one (X : ℝ)]
    rw [← Real.rpow_add hXR]; congr 1; ring
  rw [mul_assoc, h6]
  exact (by exact_mod_cast hcount : (_ : ℝ) ≤ (N m ω : ℝ)).trans (hN'.le.trans h5)

/-- Members of the random set which are not the largest entry of a pair collision. -/
def sidonPart (ω : ℕ → Bool) : Set ℕ :=
  {x | x ∈ randSet ω ∧ ¬ ∃ a ∈ randSet ω, ∃ b ∈ randSet ω, ∃ c ∈ randSet ω,
    a ≤ x ∧ b ≤ x ∧ c ≤ x ∧ x + a = b + c ∧ b ≠ x ∧ c ≠ x}

lemma sidonPart_subset (ω : ℕ → Bool) : sidonPart ω ⊆ randSet ω := fun _ h => h.1

lemma sidon_sidonPart (ω : ℕ → Bool) : Sidon (sidonPart ω) := by
  have key : ∀ x ∈ sidonPart ω, ∀ a ∈ sidonPart ω, ∀ b ∈ sidonPart ω, ∀ c ∈ sidonPart ω,
      x + a = b + c → a ≤ x → b ≤ x → c ≤ x → (x = b ∧ a = c) ∨ (x = c ∧ a = b) := by
    intro x hx a ha b hb c hc h h1 h2 h3
    by_cases hbx : b = x
    · exact Or.inl ⟨hbx.symm, by omega⟩
    by_cases hcx : c = x
    · exact Or.inr ⟨hcx.symm, by omega⟩
    exact (hx.2 ⟨a, ha.1, b, hb.1, c, hc.1, h1, h2, h3, h, hbx, hcx⟩).elim
  intro a ha b hb c hc d hd h
  have hmax : (b ≤ a ∧ c ≤ a ∧ d ≤ a) ∨ (a ≤ b ∧ c ≤ b ∧ d ≤ b) ∨
      (a ≤ c ∧ b ≤ c ∧ d ≤ c) ∨ (a ≤ d ∧ b ≤ d ∧ c ≤ d) := by omega
  rcases hmax with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rcases key a ha b hb c hc d hd h h1 h2 h3 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega
  · rcases key b hb a ha c hc d hd (by omega) h1 h2 h3 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega
  · rcases key c hc d hd a ha b hb h.symm h3 h1 h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega
  · rcases key d hd c hc a ha b hb (by omega) h3 h1 h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega

/-- Only boundedly many members of a disjoint balanced family are damaged. -/
lemma damaged_le {w z k : ℕ} (hw : 0 < w) (ω : ℕ → Bool)
    (hbad : ∀ m ≤ 3, ∀ σ : Fin 4 → Fin (w + m), ∀ ρ : Finset (Fin m),
      ∀ val : Fin m → Fin (2 * z + 1),
      ¬ ∃ f : Fin k → (Fin (w + m) → ℕ),
        (∀ a, IsComp w z m σ ρ (fun i => val i) (f a) ∧
          ∀ x ∈ compSupp w ρ (f a), x ∈ randSet ω) ∧
        Pairwise fun a b => Disjoint (compSupp w ρ (f a)) (compSupp w ρ (f b)))
    {q : ℕ} {r : Fin w → ℕ} (F : Finset (Fin w → ℕ)) (hF : BalancedFam (randSet ω) q r z F)
    [DecidablePred fun x : Fin w → ℕ => ∃ i, x i ∉ sidonPart ω] :
    (F.filter fun x => ∃ i, x i ∉ sidonPart ω).card ≤
      ∑ m ∈ range 4, Fintype.card (Fin 4 → Fin (w + m)) * compBound (k * (w + 3)) 3 := by
  classical
  set D := F.filter fun x => ∃ i, x i ∉ sidonPart ω with hD
  set good : ∀ m : ℕ, (Fin 4 → Fin (w + m)) → (Fin w → ℕ) → Prop := fun m σ x =>
    ∃ v : Fin (w + m) → ℕ, (∀ i, v (Fin.castAdd m i) = x i) ∧
      IsComp w z m σ ∅ (fun _ => 0) v ∧ ∀ y ∈ compSupp w ∅ v, y ∈ randSet ω with hgood
  have hex : ∀ x ∈ D, ∃ m ∈ range 4, ∃ σ, good m σ x := by
    intro x hx
    obtain ⟨hxF, i, hi⟩ := mem_filter.1 hx
    obtain ⟨hrep, hbal⟩ := hF.1 x hxF
    have hxi := hrep.2.1 i
    have hb : ∃ a ∈ randSet ω, ∃ b ∈ randSet ω, ∃ c ∈ randSet ω,
        a ≤ x i ∧ b ≤ x i ∧ c ≤ x i ∧ x i + a = b + c ∧ b ≠ x i ∧ c ≠ x i := by
      by_contra h
      exact hi ⟨hxi, h⟩
    obtain ⟨a, ha, b, hb, c, hc, hale, hble, hcle, heq, hbx, hcx⟩ := hb
    set Aux := ({a, b, c} : Finset ℕ) \ univ.image x with hAux
    have hAc : Aux.card ≤ 3 := (card_le_card sdiff_subset).trans card_le_three
    set e := Aux.orderEmbOfFin rfl with he
    set v : Fin (w + Aux.card) → ℕ := Fin.append x e with hv
    have hmemA : ∀ t, e t ∈ Aux := fun t => Aux.orderEmbOfFin_mem rfl t
    have hvinj : Function.Injective v := by
      rw [hv, Fin.append_injective_iff]
      refine ⟨hrep.1, e.injective, fun s t h => ?_⟩
      exact (mem_sdiff.1 (hmemA t)).2 (mem_image.2 ⟨s, mem_univ _, h⟩)
    have hvL : ∀ s, v (Fin.castAdd _ s) = x s := fun s => Fin.append_left _ _ _
    have hvR : ∀ t, v (Fin.natAdd _ t) = e t := fun t => Fin.append_right _ _ _
    have hfind : ∀ y ∈ ({a, b, c} : Finset ℕ), ∃ l, v l = y := by
      intro y hy
      by_cases h : y ∈ univ.image x
      · obtain ⟨s, -, rfl⟩ := mem_image.1 h
        exact ⟨_, hvL s⟩
      · have : y ∈ Aux := mem_sdiff.2 ⟨hy, h⟩
        rw [← mem_coe, ← Aux.range_orderEmbOfFin rfl] at this
        obtain ⟨t, rfl⟩ := this
        exact ⟨_, hvR t⟩
    obtain ⟨la, hla⟩ := hfind a (by simp)
    obtain ⟨lb, hlb⟩ := hfind b (by simp)
    obtain ⟨lc, hlc⟩ := hfind c (by simp)
    have haux : ∀ t, e t = a ∨ e t = b ∨ e t = c := by
      intro t
      simpa using (mem_sdiff.1 (hmemA t)).1
    have hS : ∀ l, v l ∈ randSet ω ∧ w * v l ≤ 2 * z := by
      intro l
      induction l using Fin.addCases with
      | left s => rw [hvL]; exact ⟨hrep.2.1 s, (hbal s).2⟩
      | right t =>
        rw [hvR]
        have h1 : e t ≤ x i := by
          rcases haux t with h | h | h <;> omega
        refine ⟨?_, (Nat.mul_le_mul_left _ h1).trans (hbal i).2⟩
        rcases haux t with h | h | h <;> rw [h] <;> assumption
    refine ⟨Aux.card, mem_range.2 (by omega), ![Fin.castAdd _ i, la, lb, lc], v, hvL,
      ⟨hvinj, fun l => ⟨(hS l).1.1, (hS l).2⟩, fun s => ?_, ?_, ?_, fun _ h => ?_,
        ⟨i, rfl⟩, ?_, ?_⟩, fun y hy => ?_⟩
    · rw [hvL]; exact (hbal s).1
    · simp only [hvL]; exact hrep.2.2.2
    · show v (Fin.castAdd _ i) + v la = v lb + v lc
      rw [hvL, hla, hlb, hlc]; exact heq
    · exact absurd h (notMem_empty _)
    · show lb ≠ Fin.castAdd _ i
      intro h
      rw [h, hvL] at hlb
      exact hbx hlb.symm
    · show lc ≠ Fin.castAdd _ i
      intro h
      rw [h, hvL] at hlc
      exact hcx hlc.symm
    · obtain ⟨l, -, rfl⟩ := mem_image.1 hy
      exact (hS l).1
  have hcover : D ⊆ (range 4).biUnion fun m => univ.biUnion fun σ : Fin 4 → Fin (w + m) =>
      D.filter fun x => good m σ x := by
    intro x hx
    obtain ⟨m, hm, σ, h⟩ := hex x hx
    exact mem_biUnion.2 ⟨m, hm, mem_biUnion.2 ⟨σ, mem_univ _, mem_filter.2 ⟨hx, h⟩⟩⟩
  refine (card_le_card hcover).trans (card_biUnion_le.trans (sum_le_sum fun m hm => ?_))
  have hm3 : m ≤ 3 := by have := mem_range.1 hm; omega
  refine card_biUnion_le.trans ?_
  refine (sum_le_card_nsmul _ _ (compBound (k * (w + 3)) 3) fun σ _ => ?_).trans_eq (by simp)
  set D' := D.filter fun x => good m σ x with hD'
  have : ∀ x ∈ D', good m σ x := fun x hx => (mem_filter.1 hx).2
  choose! g hg1 hg2 hg3 using this
  have hinj : Set.InjOn g D' := by
    intro x hx y hy h
    funext i
    rw [← hg1 x hx i, ← hg1 y hy i, h]
  rw [← card_image_of_injOn hinj]
  refine (comp_family_le hw (randSet ω) hbad hm3 σ m ∅ (by simp) (fun _ => 0) (D'.image g)
    ?_ ?_).trans (compBound_mono _ hm3)
  · intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
    exact ⟨hg2 x hx, hg3 x hx⟩
  · intro u hu v hv hne i j h
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hu
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hv
    rw [hg1 x hx, hg1 y hy] at h
    have hxy : x ≠ y := fun h' => hne (by rw [h'])
    exact hF.2 x (mem_filter.1 (mem_filter.1 hx).1).1 y (mem_filter.1 (mem_filter.1 hy).1).1
      hxy i j h

/-- **Lemma** of `reservoir.md`. -/
theorem reservoir_lemma {w : ℕ} (hw : 4 ≤ w) {α : ℝ} (h1 : 1 < (w : ℝ) * α)
    (h2 : ((w - 1 : ℕ) : ℝ) * α < 1) (h3 : ((w + 3 : ℕ) : ℝ) * α < 2) :
    ∃ R : Set ℕ, R.Infinite ∧ (∀ x ∈ R, 0 < x) ∧ Sidon R ∧
      (∃ C : ℝ, ∀ X : ℕ, ((R ∩ Set.Iic X).ncard : ℝ) ≤ C * (X : ℝ) ^ α) ∧
      (∀ j, 0 < j → j < w → ∀ c : Fin j → ℤ, (∀ i, c i ≠ 0) →
        (∃ B : ℕ, ∀ t : ℤ, ∀ F : Finset (Sol c t), (∀ s ∈ F, ∀ i, s.1 i ∈ R) → F.card ≤ B) ∧
        Tendsto (fun X : ℕ => (({t : ℤ | |t| ≤ (X : ℤ) ∧ ∃ s : Sol c t, ∀ i, s.1 i ∈ R}.ncard : ℝ)
          / X)) atTop (𝓝 0)) ∧
      (∀ q, 0 < q → ∀ r : Fin w → ℕ, ∀ᶠ z : ℕ in atTop, z ≡ ∑ i, r i [MOD q] →
        ∃ F : Finset (Fin w → ℕ), Real.log z ^ 3 / 3 ≤ F.card ∧ BalancedFam R q r z F) := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, w = n + 1 := ⟨w - 1, by omega⟩
  have hn : 3 ≤ n := by omega
  rw [Nat.add_sub_cancel] at h2
  have hα0 : 0 < α := by
    by_contra h
    push Not at h
    have : ((n + 1 : ℕ) : ℝ) * α ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have hα1 : α < 1 := lt_of_le_of_lt
    (le_mul_of_one_le_left hα0.le (by exact_mod_cast (show 1 ≤ n by omega))) h2
  have hshort : ∀ j : ℕ, j ≤ n → (j : ℝ) * α < 1 := fun j hj =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hα0.le) h2
  obtain ⟨k, hk⟩ := ae_no_completions hα0 hα1 hw h3
  have A1 := ae_growth hα0 hα1
  have A2 : ∀ᵐ ω ∂resμ α, ∀ p : Σ j : Fin (n + 1), (Fin j → ℤ), 0 < (p.1 : ℕ) →
      (∀ i, p.2 i ≠ 0) →
      (∃ K : ℕ, ∀ t : ℤ, ¬ ∃ f : Fin K → Sol p.2 t,
        Pairwise (fun a b => Disjoint (f a).supp (f b).supp) ∧ ∀ a, ω ∈ inc (f a).supp) ∧
      Tendsto (fun X : ℕ => (({t : ℤ | |t| ≤ (X : ℤ) ∧ ∃ s : Sol p.2 t,
        ω ∈ inc s.supp}.ncard : ℝ) / X)) atTop (𝓝 0) := by
    refine ae_all_iff.2 fun p => ?_
    by_cases hp : 0 < (p.1 : ℕ) ∧ ∀ i, p.2 i ≠ 0
    · have hpn : (p.1 : ℕ) ≤ n := Nat.le_of_lt_succ p.1.2
      filter_upwards [ae_disjoint_bound hα0 hp.1 (hshort _ hpn) p.2 hp.2,
        ae_values hα0 hp.1 (hshort _ hpn) p.2 hp.2] with ω a b
      exact fun _ _ => ⟨a, b⟩
    · exact ae_of_all _ fun ω a b => (hp ⟨a, b⟩).elim
  have A3 : ∀ᵐ ω ∂resμ α, ∀ p : ℕ × (Fin (n + 1) → ℕ), 0 < p.1 → ∀ᶠ z : ℕ in atTop,
      z ≡ ∑ i, p.2 i [MOD p.1] → ∃ F : Finset (Fin (n + 1) → ℕ), Real.log z ^ 3 / 2 ≤ F.card ∧
        BalancedFam (randSet ω) p.1 p.2 z F := by
    refine ae_all_iff.2 fun p => ?_
    by_cases hp : 0 < p.1
    · filter_upwards [ae_many hn hp hα0 hα1 h1 p.2] with ω h
      exact fun _ => h
    · exact ae_of_all _ fun ω h => (hp h).elim
  obtain ⟨ω, ⟨⟨hg, hforms⟩, hmany⟩, hcomp⟩ := (((A1.and A2).and A3).and hk).exists
  set R := sidonPart ω with hR
  have hRS : R ⊆ randSet ω := sidonPart_subset ω
  have hmanyR : ∀ q, 0 < q → ∀ r : Fin (n + 1) → ℕ, ∀ᶠ z : ℕ in atTop,
      z ≡ ∑ i, r i [MOD q] → ∃ F : Finset (Fin (n + 1) → ℕ),
        Real.log z ^ 3 / 3 ≤ F.card ∧ BalancedFam R q r z F := by
    intro q hq r
    set B0 := ∑ m ∈ range 4, Fintype.card (Fin 4 → Fin (n + 1 + m)) *
      compBound (k * (n + 1 + 3)) 3 with hB0
    have hlog : ∀ᶠ z : ℕ in atTop, (6 * B0 + 1 : ℝ) ≤ Real.log z :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
    filter_upwards [hmany (q, r) hq, hcomp, hlog] with z hz hc hl hmod
    obtain ⟨F, hcard, hF⟩ := hz hmod
    have hdam := damaged_le (z := z) (k := k) (Nat.succ_pos n) ω (fun m hm σ ρ val h => by
      refine hc m hm σ ρ val ?_
      obtain ⟨f, hf, hd⟩ := h
      exact ⟨f, fun a => ⟨(hf a).1, fun x hx => ((hf a).2 x hx).2⟩, hd⟩) F hF
    have hdam' : (F.filter fun x => ∃ i, x i ∉ R).card ≤ B0 := by
      rw [hB0]; convert hdam
    refine ⟨F.filter fun x => ¬ ∃ i, x i ∉ R, ?_, fun x hx => ?_,
      hF.2.subset (filter_subset _ _)⟩
    · have hsplit := card_filter_add_card_filter_not (s := F) (fun x => ∃ i, x i ∉ R)
      have h4 : (F.card : ℝ) ≤ B0 + (F.filter fun x => ¬ ∃ i, x i ∉ R).card := by
        exact_mod_cast (by omega : F.card ≤ B0 + (F.filter fun x => ¬ ∃ i, x i ∉ R).card)
      have hB : (0 : ℝ) ≤ B0 := Nat.cast_nonneg _
      have h5 : 6 * (B0 : ℝ) ≤ Real.log z ^ 3 := by
        have h6 : (1 : ℝ) ≤ Real.log z := by linarith
        have h7 : Real.log z ≤ Real.log z ^ 3 := le_self_pow₀ h6 (by norm_num)
        linarith
      linarith
    · obtain ⟨hxF, hx'⟩ := mem_filter.1 hx
      obtain ⟨hrep, hbal⟩ := hF.1 x hxF
      push Not at hx'
      exact ⟨⟨hrep.1, hx', hrep.2.2⟩, hbal⟩
  refine ⟨R, ?_, fun x hx => (hRS hx).1, sidon_sidonPart ω, ?_, ?_, hmanyR⟩
  · intro hfin
    have h := hmanyR 1 one_pos (fun _ => 0)
    have hbig : ∀ᶠ z : ℕ in atTop, (hfin.toFinset.sup id) * (n + 1) < z ∧
        (3 : ℝ) ≤ Real.log z := (eventually_gt_atTop _).and
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 3)
    obtain ⟨z, hz, hz1, hz2⟩ := (h.and hbig).exists
    obtain ⟨F, hcard, hF⟩ := hz (by simp [Nat.ModEq, Nat.mod_one])
    have hne : F.Nonempty := by
      rw [← card_pos]
      have : (0 : ℝ) < F.card := lt_of_lt_of_le (by positivity) hcard
      exact_mod_cast this
    obtain ⟨x, hx⟩ := hne
    have hrep := (hF.1 x hx).1
    have hle : ∑ i, x i ≤ ∑ _i : Fin (n + 1), hfin.toFinset.sup id :=
      sum_le_sum fun i _ => le_sup (f := id) (hfin.mem_toFinset.2 (hrep.2.1 i))
    rw [hrep.2.2.2, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] at hle
    omega
  · obtain ⟨C, hC⟩ := hg
    refine ⟨C, fun X => le_trans ?_ (hC X)⟩
    exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left _ hRS)
      ((Set.finite_Iic X).inter_of_right _)
  · intro j hj hjw c hc
    have hinc : ∀ (t : ℤ) (s : Sol c t), (∀ i, s.1 i ∈ R) → ω ∈ inc s.supp := by
      intro t s hs x hx
      obtain ⟨i, -, rfl⟩ := mem_image.1 hx
      exact (hRS (hs i)).2
    obtain ⟨-, hdens⟩ := hforms ⟨⟨j, hjw⟩, c⟩ hj hc
    refine ⟨?_, ?_⟩
    · refine sol_bound_of_disjoint R j (fun i hi hi0 c' hc' => ?_) c hc
      obtain ⟨⟨K, hK⟩, -⟩ := hforms ⟨⟨i, lt_of_le_of_lt hi hjw⟩, c'⟩ hi0 hc'
      exact ⟨K, fun t ⟨f, hfd, hf⟩ => hK t ⟨f, hfd, fun a x hx => (hRS (hf a x hx)).2⟩⟩
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdens
        (Eventually.of_forall fun X => by positivity) (Eventually.of_forall fun X => ?_)
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      refine Nat.cast_le.2 (Set.ncard_le_ncard (fun t ht => ?_) ?_)
      · obtain ⟨h4, s, hs⟩ := ht
        exact ⟨h4, s, hinc t s hs⟩
      · refine (Set.finite_Icc (-(X : ℤ)) X).subset fun t ht => ?_
        exact abs_le.1 ht.1

end ErdosNathansonSimultaneousOrders

import Conjectures.Erdos1192QuadraticEnergy.VBound
import Conjectures.Erdos1192QuadraticEnergy.Newton
import Mathlib.Tactic

/-!
# Section 4 of the proof: matching graphs by averaging

We average the energy of the graphs `x ↦ (x, Q₀(x), f(x))` over uniformly random quadratic
forms `Q₀` and random polynomials `f` of degree at most `r`, and pick a graph whose energy is
at most the average.
-/

namespace Erdos1192QuadraticEnergy

open Finset MvPolynomial

section Generic

variable {α G : Type*} [AddCommMonoid G] [DecidableEq G] [Fintype α]

open scoped Classical in
/-- The energy of the injective image of a finite type is the number of pairs of tuples with
equal image sums. -/
lemma energy_image_univ (r : ℕ) (φ : α → G) (hφ : Function.Injective φ) :
    energy r (univ.image φ) =
      #(univ.filter fun xy : (Fin r → α) × (Fin r → α) =>
        ∑ i, φ (xy.1 i) = ∑ i, φ (xy.2 i)) := by
  unfold energy
  symm
  refine card_nbij (fun xy => (φ ∘ xy.1, φ ∘ xy.2)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hxy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hxy
    simp only [coe_filter, mem_product, Fintype.mem_piFinset, mem_image, mem_univ, true_and,
      Set.mem_ofPred_eq, Function.comp_apply]
    exact ⟨⟨fun i => ⟨x i, rfl⟩, fun i => ⟨y i, rfl⟩⟩, hxy⟩
  · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ h
    simp only [Prod.mk.injEq] at h
    simp only [Prod.mk.injEq]
    exact ⟨funext fun i => hφ (congrFun h.1 i), funext fun i => hφ (congrFun h.2 i)⟩
  · rintro ⟨u, v⟩ huv
    simp only [coe_filter, mem_product, Fintype.mem_piFinset, mem_image, mem_univ, true_and,
      Set.mem_ofPred_eq] at huv
    obtain ⟨⟨hu, hv⟩, hs⟩ := huv
    choose x hx using hu
    choose y hy using hv
    refine ⟨(x, y), ?_, ?_⟩
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      rw [Finset.sum_congr rfl fun i _ => hx i, Finset.sum_congr rfl fun i _ => hy i]
      exact hs
    · simp only [Prod.mk.injEq]
      exact ⟨funext hx, funext hy⟩

/-- Energy is invariant under injective additive maps. -/
lemma energy_image_hom {G' : Type*} [AddCommMonoid G'] [DecidableEq G'] (r : ℕ) (ψ : G →+ G')
    (hψ : Function.Injective ψ) (B : Finset G) : energy r (B.image ψ) = energy r B := by
  unfold energy
  symm
  refine card_nbij (fun uv => (ψ ∘ uv.1, ψ ∘ uv.2)) ?_ ?_ ?_
  · rintro ⟨u, v⟩ huv
    simp only [coe_filter, mem_product, Fintype.mem_piFinset, Set.mem_ofPred_eq] at huv
    simp only [coe_filter, mem_product, Fintype.mem_piFinset, mem_image, Set.mem_ofPred_eq,
      Function.comp_apply]
    refine ⟨⟨fun i => ⟨u i, huv.1.1 i, rfl⟩, fun i => ⟨v i, huv.1.2 i, rfl⟩⟩, ?_⟩
    rw [← map_sum, ← map_sum, huv.2]
  · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ h
    simp only [Prod.mk.injEq] at h
    simp only [Prod.mk.injEq]
    exact ⟨funext fun i => hψ (congrFun h.1 i), funext fun i => hψ (congrFun h.2 i)⟩
  · rintro ⟨u, v⟩ huv
    simp only [coe_filter, mem_product, Fintype.mem_piFinset, mem_image,
      Set.mem_ofPred_eq] at huv
    obtain ⟨⟨hu, hv⟩, hs⟩ := huv
    choose x hxB hx using hu
    choose y hyB hy using hv
    refine ⟨(x, y), ?_, ?_⟩
    · simp only [coe_filter, mem_product, Fintype.mem_piFinset, Set.mem_ofPred_eq]
      refine ⟨⟨hxB, hyB⟩, hψ ?_⟩
      rw [map_sum, map_sum, Finset.sum_congr rfl fun i _ => hx i,
        Finset.sum_congr rfl fun i _ => hy i]
      exact hs
    · simp only [Prod.mk.injEq]
      exact ⟨funext hx, funext hy⟩

end Generic

section LinCount

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- A nonzero linear functional `c ↦ ∑ cᵢ vᵢ` has a kernel of size `q^(|ι|-1)`. -/
lemma lin_count {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → F) (hv : v ≠ 0) :
    #(univ.filter fun c : ι → F => ∑ i, c i * v i = 0) * Fintype.card F =
      Fintype.card F ^ Fintype.card ι := by
  obtain ⟨i0, hi0⟩ : ∃ i0, v i0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  set L : (ι → F) → F := fun c => ∑ i, c i * v i
  have hfib : ∀ t : F, #(univ.filter fun c : ι → F => L c = t) =
      #(univ.filter fun c : ι → F => L c = 0) := by
    intro t
    refine card_nbij (fun c => c - Pi.single i0 (t / v i0)) ?_ ?_ ?_
    · intro c hc
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc ⊢
      simp only [L, Pi.sub_apply, sub_mul, sum_sub_distrib] at hc ⊢
      rw [hc]
      simp only [Pi.single_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
      field_simp
      ring
    · intro c _ c' _ h
      simpa using h
    · intro c hc
      refine ⟨c + Pi.single i0 (t / v i0), ?_, by simp⟩
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc ⊢
      simp only [L, Pi.add_apply, add_mul, sum_add_distrib] at hc ⊢
      rw [hc]
      simp only [Pi.single_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
      field_simp
      ring
  have htot : Fintype.card F ^ Fintype.card ι =
      ∑ t : F, #(univ.filter fun c : ι → F => L c = t) := by
    rw [← Fintype.card_fun, ← card_univ]
    exact card_eq_sum_card_fiberwise (fun c _ => mem_univ (L c))
  rw [htot, sum_congr rfl fun t _ => hfib t, sum_const, card_univ, smul_eq_mul, mul_comm]

lemma lin_count_le {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → F) :
    #(univ.filter fun c : ι → F => ∑ i, c i * v i = 0) ≤ Fintype.card F ^ Fintype.card ι := by
  rw [← Fintype.card_fun, ← card_univ]
  exact card_filter_le _ _

end LinCount

section Graph

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {r s d b h : ℕ}

/-- Words of length at most `s` in the `d` variables; they index the monomials of degree at
most `s` (with repetitions). -/
abbrev Mon (s d : ℕ) := Σ j : Fin (s + 1), (Fin j → Fin d)

/-- The quadratic form `x ↦ ∑_{a,b} A(a,b) x_a x_b`. -/
def qEval (A : Fin d × Fin d → F) (x : Fin d → F) : F := ∑ q, A q * (x q.1 * x q.2)

/-- The polynomial `x ↦ ∑_μ c(μ) x^μ` of degree at most `r`. -/
def fEval (c : Mon s d → F) (x : Fin d → F) : F := ∑ μ, c μ * ∏ t, x (μ.2 t)

/-- The graph map `x ↦ (x, Q₀(x), f(x))`. -/
def graphMap (A : Fin b → Fin d × Fin d → F) (c : Fin h → Mon s d → F) (x : Fin d → F) :
    (Fin d → F) × (Fin b → F) × (Fin h → F) :=
  (x, fun j => qEval (A j) x, fun j => fEval (c j) x)

omit [Fintype F] [DecidableEq F] in
lemma graphMap_injective (A : Fin b → Fin d × Fin d → F) (c : Fin h → Mon s d → F) :
    Function.Injective (graphMap A c) := fun _ _ hxy => congrArg Prod.fst hxy

omit [Fintype F] [DecidableEq F] in
lemma sum_qEval (A : Fin d × Fin d → F) (x : Fin r → Fin d → F) :
    ∑ i, qEval A (x i) = ∑ q, A q * mSecond x q.1 q.2 := by
  simp only [qEval, mSecond, mul_sum]
  rw [sum_comm]

omit [Fintype F] [DecidableEq F] in
lemma sum_fEval (c : Mon s d → F) (x : Fin r → Fin d → F) :
    ∑ i, fEval c (x i) = ∑ μ, c μ * wMoment x μ.2 := by
  simp only [fEval, wMoment, mul_sum]
  rw [sum_comm]

omit [Fintype F] [DecidableEq F] in
lemma gmatch_iff (A : Fin b → Fin d × Fin d → F) (c : Fin h → Mon s d → F)
    (x y : Fin r → Fin d → F) :
    (∑ i, graphMap A c (x i) = ∑ i, graphMap A c (y i)) ↔
      mSum x = mSum y ∧
      (∀ j, ∑ q, A j q * (mSecond x q.1 q.2 - mSecond y q.1 q.2) = 0) ∧
      (∀ j, ∑ μ, c j μ * (wMoment x μ.2 - wMoment y μ.2) = 0) := by
  have hsum : ∀ z : Fin r → Fin d → F, ∑ i, graphMap A c (z i) =
      (fun a => mSum z a, fun j => ∑ q, A j q * mSecond z q.1 q.2,
        fun j => ∑ μ, c j μ * wMoment z μ.2) := by
    intro z
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext a
      simp [graphMap, Prod.fst_sum, Finset.sum_apply, mSum]
    · funext j
      simp only [graphMap, Prod.snd_sum, Prod.fst_sum, Finset.sum_apply]
      exact sum_qEval (A j) z
    · funext j
      simp only [graphMap, Prod.snd_sum, Finset.sum_apply]
      exact sum_fEval (c j) z
  rw [hsum, hsum]
  simp only [Prod.mk.injEq, mul_sub, sum_sub_distrib, sub_eq_zero]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨funext fun a => congrFun h1 a, fun j => congrFun h2 j, fun j => congrFun h3 j⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨funext fun a => congrFun h1 a, funext h2, funext h3⟩

open scoped Classical in
/-- **The averaging estimate for one pair of tuples.** -/
lemma card_match_le (x y : Fin r → Fin d → F) :
    #(univ.filter fun ω : (Fin b → Fin d × Fin d → F) × (Fin h → Mon s d → F) =>
        ∑ i, graphMap ω.1 ω.2 (x i) = ∑ i, graphMap ω.1 ω.2 (y i)) *
        Fintype.card F ^ (b + h) ≤
      Fintype.card ((Fin b → Fin d × Fin d → F) × (Fin h → Mon s d → F)) *
        (if mSum x = mSum y then
          1 + (if mSecond x = mSecond y then Fintype.card F ^ b else 0) +
            (if MomentsAgree s x y then Fintype.card F ^ (b + h) else 0) else 0) := by
  set q := Fintype.card F with hq
  have hΩ : Fintype.card ((Fin b → Fin d × Fin d → F) × (Fin h → Mon s d → F)) =
      (q ^ Fintype.card (Fin d × Fin d)) ^ b * (q ^ Fintype.card (Mon s d)) ^ h := by
    simp [Fintype.card_prod, hq]
  by_cases hs : mSum x = mSum y
  · rw [ite_eq_left hs]
    set v2 : Fin d × Fin d → F := fun q => mSecond x q.1 q.2 - mSecond y q.1 q.2 with hv2
    set vm : Mon s d → F := fun μ => wMoment x μ.2 - wMoment y μ.2 with hvm
    set S2 := univ.filter fun a : Fin d × Fin d → F => ∑ i, a i * v2 i = 0
    set Sm := univ.filter fun a : Mon s d → F => ∑ i, a i * vm i = 0
    have hfilt : (univ.filter fun ω : (Fin b → Fin d × Fin d → F) × (Fin h → Mon s d → F) =>
        ∑ i, graphMap ω.1 ω.2 (x i) = ∑ i, graphMap ω.1 ω.2 (y i)) =
        (Fintype.piFinset fun _ : Fin b => S2) ×ˢ (Fintype.piFinset fun _ : Fin h => Sm) := by
      ext ω
      simp only [mem_filter, mem_univ, true_and, gmatch_iff, mem_product, Fintype.mem_piFinset,
        S2, Sm, v2, vm, hs]
    rw [hfilt, card_product, Fintype.card_piFinset, Fintype.card_piFinset, prod_const, prod_const,
      card_univ, card_univ, Fintype.card_fin, Fintype.card_fin, hΩ]
    have hS2le : #S2 ≤ q ^ Fintype.card (Fin d × Fin d) := lin_count_le v2
    have hSmle : #Sm ≤ q ^ Fintype.card (Mon s d) := lin_count_le vm
    by_cases hm : vm = 0
    · have hMA : MomentsAgree s x y := by
        intro j hj g
        have := congrFun hm ⟨⟨j, by omega⟩, g⟩
        simpa [vm, sub_eq_zero] using this
      rw [ite_eq_left hMA]
      calc #S2 ^ b * #Sm ^ h * q ^ (b + h) ≤
            (q ^ Fintype.card (Fin d × Fin d)) ^ b * (q ^ Fintype.card (Mon s d)) ^ h *
              q ^ (b + h) := by gcongr
        _ ≤ _ := by gcongr; omega
    · have hSm : #Sm * q = q ^ Fintype.card (Mon s d) := lin_count vm hm
      by_cases h2 : v2 = 0
      · have hM : mSecond x = mSecond y := by
          funext a a'
          have := congrFun h2 (a, a')
          simpa [v2, sub_eq_zero] using this
        rw [ite_eq_left hM]
        calc #S2 ^ b * #Sm ^ h * q ^ (b + h) = #S2 ^ b * q ^ b * (#Sm * q) ^ h := by ring
          _ ≤ (q ^ Fintype.card (Fin d × Fin d)) ^ b * q ^ b *
                (q ^ Fintype.card (Mon s d)) ^ h := by rw [hSm]; gcongr
          _ ≤ _ := by
              have : (q ^ Fintype.card (Fin d × Fin d)) ^ b * q ^ b *
                  (q ^ Fintype.card (Mon s d)) ^ h =
                  (q ^ Fintype.card (Fin d × Fin d)) ^ b * (q ^ Fintype.card (Mon s d)) ^ h *
                    q ^ b := by ring
              rw [this]
              gcongr
              omega
      · have hS2 : #S2 * q = q ^ Fintype.card (Fin d × Fin d) := lin_count v2 h2
        calc #S2 ^ b * #Sm ^ h * q ^ (b + h) = (#S2 * q) ^ b * (#Sm * q) ^ h := by ring
          _ = (q ^ Fintype.card (Fin d × Fin d)) ^ b * (q ^ Fintype.card (Mon s d)) ^ h *
                1 := by rw [hS2, hSm, mul_one]
          _ ≤ _ := by gcongr; omega
  · rw [ite_eq_right hs, mul_zero]
    have : (univ.filter fun ω : (Fin b → Fin d × Fin d → F) × (Fin h → Mon s d → F) =>
        ∑ i, graphMap ω.1 ω.2 (x i) = ∑ i, graphMap ω.1 ω.2 (y i)) = ∅ := by
      rw [filter_eq_empty_iff]
      intro ω _ hω
      exact hs ((gmatch_iff _ _ _ _).1 hω).1
    rw [this, card_empty, zero_mul]

open scoped Classical in
/-- **Existence of a good graph (averaging argument).** -/
theorem exists_good_graph (s : ℕ) :
    ∃ (A : Fin b → Fin d × Fin d → F) (c : Fin h → Mon s d → F),
      energy r (univ.image (graphMap A c)) * Fintype.card F ^ (b + h) ≤
        #(univ.filter fun xy : (Fin r → Fin d → F) × (Fin r → Fin d → F) =>
          mSum xy.1 = mSum xy.2) +
        Fintype.card F ^ b * #(univ.filter fun xy : (Fin r → Fin d → F) × (Fin r → Fin d → F) =>
          mSum xy.1 = mSum xy.2 ∧ mSecond xy.1 = mSecond xy.2) +
        Fintype.card F ^ (b + h) * #(univ.filter fun xy : (Fin r → Fin d → F) ×
          (Fin r → Fin d → F) => MomentsAgree s xy.1 xy.2) := by
  set q := Fintype.card F
  set Ω := (Fin b → Fin d × Fin d → F) × (Fin h → Mon s d → F)
  set T := (univ : Finset ((Fin r → Fin d → F) × (Fin r → Fin d → F)))
  set R := #(T.filter fun xy => mSum xy.1 = mSum xy.2) +
    q ^ b * #(T.filter fun xy => mSum xy.1 = mSum xy.2 ∧ mSecond xy.1 = mSecond xy.2) +
    q ^ (b + h) * #(T.filter fun xy => MomentsAgree s xy.1 xy.2) with hR
  set W : (Fin r → Fin d → F) × (Fin r → Fin d → F) → ℕ := fun xy =>
    if mSum xy.1 = mSum xy.2 then
      1 + (if mSecond xy.1 = mSecond xy.2 then q ^ b else 0) +
        (if MomentsAgree s xy.1 xy.2 then q ^ (b + h) else 0) else 0
  have hE : ∀ ω : Ω, energy r (univ.image (graphMap ω.1 ω.2)) =
      #(T.filter fun xy => ∑ i, graphMap ω.1 ω.2 (xy.1 i) = ∑ i, graphMap ω.1 ω.2 (xy.2 i)) := by
    intro ω
    rw [energy_image_univ r _ (graphMap_injective ω.1 ω.2)]
  have hWsum : ∑ xy ∈ T, W xy ≤ R := by
    have hpt : ∀ xy ∈ T, W xy ≤ (if mSum xy.1 = mSum xy.2 then 1 else 0) +
        q ^ b * (if mSum xy.1 = mSum xy.2 ∧ mSecond xy.1 = mSecond xy.2 then 1 else 0) +
        q ^ (b + h) * (if MomentsAgree s xy.1 xy.2 then 1 else 0) := by
      intro xy _
      simp only [W]
      by_cases hs : mSum xy.1 = mSum xy.2
      · simp only [hs, ite_true, true_and]
        split_ifs <;> simp
      · simp only [hs, ite_false, false_and, mul_zero, zero_add]
        exact Nat.zero_le _
    refine (sum_le_sum hpt).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
    simp only [sum_boole, Nat.cast_id, hR]
  have htotal : ∑ ω : Ω, energy r (univ.image (graphMap ω.1 ω.2)) * q ^ (b + h) ≤
      ∑ _ω : Ω, R := by
    calc ∑ ω : Ω, energy r (univ.image (graphMap ω.1 ω.2)) * q ^ (b + h) =
          ∑ xy ∈ T, #(univ.filter fun ω : Ω =>
            ∑ i, graphMap ω.1 ω.2 (xy.1 i) = ∑ i, graphMap ω.1 ω.2 (xy.2 i)) * q ^ (b + h) := by
          simp only [hE, card_filter]
          rw [← sum_mul, ← sum_mul, sum_comm]
      _ ≤ ∑ xy ∈ T, Fintype.card Ω * W xy := sum_le_sum fun xy _ => card_match_le xy.1 xy.2
      _ = Fintype.card Ω * ∑ xy ∈ T, W xy := by rw [mul_sum]
      _ ≤ Fintype.card Ω * R := Nat.mul_le_mul_left _ hWsum
      _ = ∑ _ω : Ω, R := by rw [sum_const, card_univ, smul_eq_mul]
  by_contra hcon
  push Not at hcon
  have hlt : ∑ _ω : Ω, R < ∑ ω : Ω, energy r (univ.image (graphMap ω.1 ω.2)) * q ^ (b + h) :=
    sum_lt_sum_of_nonempty univ_nonempty fun ω _ => by
      have := hcon ω.1 ω.2
      convert this
  exact absurd htotal (not_le.2 hlt)

end Graph

end Erdos1192QuadraticEnergy

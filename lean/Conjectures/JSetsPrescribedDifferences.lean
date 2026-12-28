import Mathlib.Data.Nat.Factorization.Basic
import Conjectures.JSetsPrescribedDifferences.Examples
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.PNat.Basic

/-!
# Prescribed difference sets of J-sets, combinatorially rich sets and C-sets

The results of `PROOF.md` and `PATTERNS.md`. Throughout, `D` is a set of positive integers and
`diff A` is the set of positive differences of `A`.

* For thick `D`, some J-set has difference set `D` if and only if `D` meets the finite sums of every
  infinite sequence (`exists_isJSet_diff_eq_iff`). For CR sets the condition is that `D` meets the
  finite sums of every sequence of some fixed length (`exists_isCR_diff_eq_iff`).
* If the complement of `D` contains no translate of an infinite finite-sums set, some C-set has
  difference set `D` (`exists_isCSet_diff_eq`). This gives a C-set that is not combinatorially rich
  (`exists_isCSet_not_cr`).
* Criteria for C-sets and essential CR sets in terms of finite patterns
  (`exists_isCSet_diff_subset_iff`, `exists_isEssentialCR_diff_subset_iff`).
* A CR set that contains no translate of a C-set (`exists_isCR_no_translate`).
-/

open Finset Filter Topology
open scoped Pointwise

namespace JSetsPrescribedDifferences

/-! ### The definitions on the positive integers -/

section PNat

attribute [local instance] Ultrafilter.add

/-- If all members of an ultrafilter are J-sets, then it contains the set of positive integers. -/
theorem pos_mem {L : Set ℕ → Prop} (hJ : ∀ A, L A → IsJSet A) {p : Ultrafilter ℕ}
    (hp : ∀ B ∈ p, L B) : {n : ℕ | 0 < n} ∈ p := by
  by_contra h
  have h1 : IsJSet {n : ℕ | 0 < n}ᶜ := hJ _ (hp _ (Ultrafilter.compl_mem_iff_notMem.2 h))
  obtain ⟨H, _, a, ha, h2⟩ := h1 1 (fun _ _ => 1) fun _ _ => one_pos
  exact h2 0 (by simp only [Set.mem_ofPred_eq]; omega)

theorem map_add_pnat (p q : Ultrafilter ℕ+) :
    (p + q).map ((↑) : ℕ+ → ℕ) = p.map (↑) + q.map (↑) :=
  Ultrafilter.coe_inj.mp <| Filter.ext' fun P => by
    rw [Ultrafilter.eventually_add]
    change (∀ᶠ n : ℕ+ in (p + q : Ultrafilter ℕ+), P n) ↔
      ∀ᶠ m : ℕ+ in p, ∀ᶠ n : ℕ+ in q, P ((m : ℕ) + n)
    rw [Ultrafilter.eventually_add]
    simp only [PNat.add_coe]

/-- For the classes used here, `Essential` agrees with the definition by idempotent ultrafilters on
the semigroup of positive integers. -/
theorem Regular.essential_iff {L : Set ℕ → Prop} (hL : Regular L) (hJ : ∀ A, L A → IsJSet A)
    (A : Set ℕ) : Essential L A ↔ ∃ p : Ultrafilter ℕ+, p + p = p ∧ {n : ℕ+ | (n : ℕ) ∈ A} ∈ p ∧
      ∀ B ∈ p, L ((↑) '' B) := by
  constructor
  · rintro ⟨q, hq, hA, hqL⟩
    have hr : Set.range ((↑) : ℕ+ → ℕ) ∈ q :=
      mem_of_superset (pos_mem hJ hqL) fun n hn => ⟨⟨n, hn⟩, rfl⟩
    let p := q.comap PNat.coe_injective hr
    have hp : p.map (↑) = q := Ultrafilter.coe_inj.mp (Filter.map_comap_of_mem hr)
    have hpp : (p + p).map ((↑) : ℕ+ → ℕ) = p.map (↑) := by rw [map_add_pnat, hp, hq]
    refine ⟨p, Ultrafilter.coe_inj.mp (Filter.map_injective PNat.coe_injective
      (congrArg (fun u : Ultrafilter ℕ => (u : Filter ℕ)) hpp)), ?_, fun B hB => hqL _ ?_⟩
    · rw [← hp] at hA
      exact hA
    · rw [← hp]
      exact Filter.image_mem_map hB
  · rintro ⟨p, hp, hA, hpL⟩
    refine ⟨p.map (↑), by rw [← map_add_pnat, hp], show A ∈ p.map (↑) from hA, fun B hB => ?_⟩
    exact hL.mono (hpL _ hB) (Set.image_preimage_subset _ B)

/-- C-sets by idempotent ultrafilters on the positive integers. -/
theorem isCSet_iff_pnat (A : Set ℕ) : IsCSet A ↔ ∃ p : Ultrafilter ℕ+, p + p = p ∧
    {n : ℕ+ | (n : ℕ) ∈ A} ∈ p ∧ ∀ B ∈ p, IsJSet ((↑) '' B) :=
  regular_isJSet.essential_iff (fun _ h => h) A

/-- Essential CR sets by idempotent ultrafilters on the positive integers. -/
theorem isEssentialCR_iff_pnat (A : Set ℕ) : IsEssentialCR A ↔ ∃ p : Ultrafilter ℕ+, p + p = p ∧
    {n : ℕ+ | (n : ℕ) ∈ A} ∈ p ∧ ∀ B ∈ p, IsCR ((↑) '' B) :=
  regular_isCR.essential_iff (fun _ h => h.isJSet) A

end PNat

theorem IsCSet.isJSet {A : Set ℕ} (h : IsCSet A) : IsJSet A :=
  let ⟨_, _, hA, hL⟩ := h
  hL A hA

theorem IsEssentialCR.isCR {A : Set ℕ} (h : IsEssentialCR A) : IsCR A :=
  let ⟨_, _, hA, hL⟩ := h
  hL A hA

/-! ### Necessity -/

/-- The two columns `1` and `1 + x`. -/
theorem Passes.sum_mem_diff {A : Set ℕ} {x : ℕ → ℕ} (hx : ∀ i, 0 < x i) {H : Finset ℕ}
    (h : Passes A ![fun _ => 1, fun i => 1 + x i] H) : ∑ i ∈ H, x i ∈ diff A := by
  obtain ⟨hH, a, _, h⟩ := h
  refine ⟨sum_pos (fun i _ => hx i) hH, _, h 0, ?_⟩
  have := h 1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, sum_add_distrib] at this ⊢
  rwa [add_assoc]

theorem two_columns_pos {x : ℕ → ℕ} : ∀ i t, 0 < (![fun _ => 1, fun i => 1 + x i] :
    Fin 2 → ℕ → ℕ) i t :=
  Fin.forall_fin_two.2 ⟨fun _ => one_pos, fun _ => Nat.add_pos_left one_pos _⟩

/-- The difference set of a J-set is `IP*`. -/
theorem IsJSet.ipStar_diff {A : Set ℕ} (hA : IsJSet A) : IPStar (diff A) := fun x hx =>
  let ⟨H, hH⟩ := hA 2 ![fun _ => 1, fun i => 1 + x i] two_columns_pos
  ⟨H, hH.1, hH.sum_mem_diff hx⟩

/-- A uniform bound for two columns alone makes the difference set `IP_R*`. -/
theorem CRBound.iprStar_diff {A : Set ℕ} {R : ℕ} (hA : CRBound A 2 R) : IPrStar R (diff A) := by
  intro x hx
  let y : ℕ → ℕ := fun i => if h : i < R then x ⟨i, h⟩ else 1
  have hy : ∀ i, 0 < y i := fun i => by
    simp only [y]
    split_ifs
    exacts [hx _, one_pos]
  obtain ⟨H, hHR, hH⟩ := hA ![fun _ => 1, fun i => 1 + y i] two_columns_pos
  let I : Finset (Fin R) := univ.filter fun i => (i : ℕ) ∈ H
  have hI : I.map Fin.valEmbedding = H := by
    ext i
    simp only [I, Finset.mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
    exact ⟨by rintro ⟨j, hj, rfl⟩; exact hj, fun hi => ⟨⟨i, mem_range.1 (hHR hi)⟩, hi, rfl⟩⟩
  have hs := hH.sum_mem_diff hy
  rw [← hI, sum_map] at hs
  refine ⟨I, map_nonempty.1 (hI ▸ hH.1), ?_⟩
  convert hs using 2 with i
  simp [y]

theorem IsCR.exists_iprStar_diff {A : Set ℕ} (hA : IsCR A) : ∃ r, IPrStar r (diff A) :=
  (hA 2).imp fun _ => CRBound.iprStar_diff

/-! ### Realization by J-sets and CR sets -/

variable {D : Set ℕ} {w : ℕ → ℝ}

/-- A thick `IP*` set is the difference set of a J-set of small weight inside it. -/
theorem exists_isJSet_diff_eq (hD : Thick D) (h0 : 0 ∉ D) (hIP : IPStar D) (hw0 : ∀ n, 0 ≤ w n)
    (hw : Tendsto w atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A ⊆ D, IsJSet A ∧ diff A = D ∧ Light w ε A := by
  obtain ⟨A, h1, h2, h3, h4⟩ := hD.exists_hasTranslates h0 hw0 hw hε
  exact ⟨A, h1, h4.isJSet fun x hx => (hIP x hx).imp fun _ h => ⟨h.1, not_not.2 h.2⟩, h2, h3⟩

/-- A thick `IP_r*` set is the difference set of a CR set of small weight inside it. -/
theorem exists_isCR_diff_eq (hD : Thick D) (h0 : 0 ∉ D) {r : ℕ} (hIP : IPrStar r D)
    (hw0 : ∀ n, 0 ≤ w n) (hw : Tendsto w atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A ⊆ D, IsCR A ∧ diff A = D ∧ Light w ε A := by
  obtain ⟨A, h1, h2, h3, h4⟩ := hD.exists_hasTranslates h0 hw0 hw hε
  exact ⟨A, h1, h4.isCR fun x hx => (hIP x hx).imp fun _ h => ⟨h.1, not_not.2 h.2⟩, h2, h3⟩

/-- Part 1 of the theorem of `PROOF.md`. -/
theorem exists_isJSet_diff_eq_iff (hD : Thick D) (h0 : 0 ∉ D) :
    (∃ A, 0 ∉ A ∧ IsJSet A ∧ diff A = D) ↔ IPStar D := by
  refine ⟨fun ⟨A, _, hA, h⟩ => h ▸ hA.ipStar_diff, fun h => ?_⟩
  obtain ⟨A, h1, h2, h3, -⟩ := exists_isJSet_diff_eq hD h0 h (w := 0) (fun _ => le_rfl)
    tendsto_const_nhds one_pos
  exact ⟨A, fun h => h0 (h1 h), h2, h3⟩

/-- Part 2 of the theorem of `PROOF.md`. -/
theorem exists_isCR_diff_eq_iff (hD : Thick D) (h0 : 0 ∉ D) :
    (∃ A, 0 ∉ A ∧ IsCR A ∧ diff A = D) ↔ ∃ r, IPrStar r D := by
  refine ⟨fun ⟨A, _, hA, h⟩ => h ▸ hA.exists_iprStar_diff, fun ⟨r, h⟩ => ?_⟩
  obtain ⟨A, h1, h2, h3, -⟩ := exists_isCR_diff_eq hD h0 h (w := 0) (fun _ => le_rfl)
    tendsto_const_nhds one_pos
  exact ⟨A, fun h => h0 (h1 h), h2, h3⟩

/-! ### The criterion for idempotent classes -/

/-- Sufficiency in the criterion for C-sets, with all additional requirements. -/
theorem PatternClass.exists_isCSet {𝒦 : Set (Finset ℤ)} (h : PatternClass D 𝒦) (hX : ExtJ 𝒦)
    (h0 : 0 ∉ D) (hw0 : ∀ n, 0 ≤ w n) (hw : Tendsto w atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A ⊆ D, IsCSet A ∧ diff A ⊆ D ∧ (Thick D → diff A = D) ∧ Light w ε A :=
  h.exists_essential regular_isJSet hX hX.detects h0 hw0 hw hε

/-- Sufficiency in the criterion for essential CR sets, with all additional requirements. -/
theorem PatternClass.exists_isEssentialCR {𝒦 : Set (Finset ℤ)} (h : PatternClass D 𝒦) (hX : ExtCR 𝒦)
    (h0 : 0 ∉ D) (hw0 : ∀ n, 0 ≤ w n) (hw : Tendsto w atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A ⊆ D, IsEssentialCR A ∧ diff A ⊆ D ∧ (Thick D → diff A = D) ∧ Light w ε A :=
  h.exists_essential regular_isCR hX.extJ hX.detects h0 hw0 hw hε

/-- The theorem of `PATTERNS.md` for J-sets. -/
theorem exists_isCSet_diff_subset_iff (h0 : 0 ∉ D) :
    (∃ A, 0 ∉ A ∧ IsCSet A ∧ diff A ⊆ D) ↔ ∃ 𝒦, PatternClass D 𝒦 ∧ ExtJ 𝒦 := by
  refine ⟨fun ⟨A, _, hA, h⟩ => hA.exists_patternClass h, fun ⟨𝒦, h, hX⟩ => ?_⟩
  obtain ⟨A, h1, h2, h3, -⟩ := h.exists_isCSet hX h0 (w := 0) (fun _ => le_rfl)
    tendsto_const_nhds one_pos
  exact ⟨A, fun h => h0 (h1 h), h2, h3⟩

/-- The theorem of `PATTERNS.md` for CR sets. -/
theorem exists_isEssentialCR_diff_subset_iff (h0 : 0 ∉ D) :
    (∃ A, 0 ∉ A ∧ IsEssentialCR A ∧ diff A ⊆ D) ↔ ∃ 𝒦, PatternClass D 𝒦 ∧ ExtCR 𝒦 := by
  refine ⟨fun ⟨A, _, hA, h⟩ => hA.exists_patternClass h, fun ⟨𝒦, h, hX⟩ => ?_⟩
  obtain ⟨A, h1, h2, h3, -⟩ := h.exists_isEssentialCR hX h0 (w := 0) (fun _ => le_rfl)
    tendsto_const_nhds one_pos
  exact ⟨A, fun h => h0 (h1 h), h2, h3⟩

/-! ### C-sets with a prescribed difference set -/

/-- All finite nonempty patterns with differences in `D`. -/
def allPatterns (D : Set ℕ) : Set (Finset ℤ) :=
  {P | P.Nonempty ∧ ∀ a ∈ P, ∀ d : ℕ, 0 < d → a + d ∈ P → d ∈ D}

theorem patternClass_allPatterns (hD : Thick D) : PatternClass D (allPatterns D) where
  nonempty := ⟨{0}, singleton_nonempty 0, fun a ha d hd had => by
    rw [mem_singleton] at ha had
    omega⟩
  ne P hP := hP.1
  shift := by
    rintro P ⟨hP, h⟩ t
    refine ⟨hP.image _, fun a ha d hd had => ?_⟩
    obtain ⟨b, hb, rfl⟩ := mem_image.1 ha
    obtain ⟨c, hc, hcd⟩ := mem_image.1 had
    exact h b hb d hd (by rwa [show b + d = c by omega])
  sub := fun P ⟨_, h⟩ Q hQ hQ' => ⟨hQ', fun a ha d hd had => h a (hQ ha) d hd (hQ had)⟩
  diff_mem P hP := hP.2
  join := by
    rintro U ⟨hU, h⟩ V ⟨_, h'⟩
    let M := (U ∪ V).sup Int.natAbs
    have hM : ∀ a ∈ U ∪ V, a.natAbs ≤ M := fun a ha => Finset.le_sup ha
    obtain ⟨T, -, hT⟩ := hD.positions (2 * M) (2 * M) (2 * M) 0
    obtain ⟨hTM, hTD⟩ := hT T le_rfl (by omega)
    refine ⟨T, hU.mono subset_union_left, fun a ha d hd had => ?_⟩
    rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 had with had | had
    · exact h a ha d hd had
    · obtain ⟨v, hv, hvd⟩ := mem_image.1 had
      have := hM a (mem_union_left _ ha)
      have := hM v (mem_union_right _ hv)
      exact hTD d (by omega) (by omega)
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 ha
      have := hM _ (mem_union_left _ had)
      have := hM v (mem_union_right _ hv)
      omega
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 ha
      obtain ⟨u, hu, hud⟩ := mem_image.1 had
      exact h' v hv d hd (by rwa [show v + d = u by omega])

theorem extJ_allPatterns
    (hE : ∀ (c : ℤ) (x : ℕ → ℕ), (∀ i, 0 < x i) → ¬ ContainsTranslate (posCompl D) c x) :
    ExtJ (allPatterns D) := by
  rintro U ⟨hU, h⟩ k f hk -
  obtain ⟨p, hp⟩ := exists_unionIdem
  have h1 : ∀ᶠ H : Finset ℕ in p, ∀ a ∈ U, ∀ b ∈ U, ∀ q : Fin k × Fin k,
      ∑ t ∈ H, ((f q.1 t : ℤ) - f q.2 t) ≠ 0 → ∀ e ∈ posCompl D,
        (e : ℤ) ≠ (b - a) + ∑ t ∈ H, ((f q.1 t : ℤ) - f q.2 t) :=
    (eventually_all_finset U).2 fun a _ => (eventually_all_finset U).2 fun b _ =>
      eventually_all.2 fun q => hp.eventually_avoid _ _ (hE _) _
  obtain ⟨H, hH, hne⟩ := (h1.and hp.ne).exists
  refine ⟨H, hne, hU.add ⟨_, mem_image_of_mem _ (mem_univ ⟨0, hk⟩)⟩, fun x hx d hd hxd => ?_⟩
  obtain ⟨a, ha, s, hs, rfl⟩ := mem_add.1 hx
  obtain ⟨b, hb, s', hs', hbd⟩ := mem_add.1 hxd
  obtain ⟨j, -, rfl⟩ := mem_image.1 hs
  obtain ⟨i, -, rfl⟩ := mem_image.1 hs'
  have hdq : (d : ℤ) = (b - a) + ∑ t ∈ H, ((f i t : ℤ) - f j t) := by
    rw [sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum]
    linarith
  by_cases hz : ∑ t ∈ H, ((f i t : ℤ) - f j t) = 0
  · exact h a ha d hd (by rwa [show a + d = b by linarith])
  · by_contra hdD
    exact hH a ha b hb (i, j) hz d ⟨hd, hdD⟩ hdq

/-- Part 3 of the theorem of `PROOF.md`. If the positive integers outside the thick set `D` contain
no integer translate of an infinite finite-sums set, then `D` is the difference set of a C-set of
small weight inside it. -/
theorem exists_isCSet_diff_eq (hD : Thick D) (h0 : 0 ∉ D)
    (hE : ∀ (c : ℤ) (x : ℕ → ℕ), (∀ i, 0 < x i) → ¬ ContainsTranslate (posCompl D) c x)
    (hw0 : ∀ n, 0 ≤ w n) (hw : Tendsto w atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A ⊆ D, IsCSet A ∧ diff A = D ∧ Light w ε A := by
  obtain ⟨A, h1, h2, -, h3, h4⟩ :=
    (patternClass_allPatterns hD).exists_isCSet (extJ_allPatterns hE) h0 hw0 hw hε
  exact ⟨A, h1, h2, h3 hD, h4⟩

/-! ### The separating example -/

theorem zero_notMem_posCompl (E : Set ℕ) : 0 ∉ posCompl E := fun h => lt_irrefl 0 h.1

/-- There is a C-set of positive integers with small reciprocal sum whose difference set is
the complement of `bands`. For every `r` the differences miss all nonempty subsums of some `r`
positive integers, and these subsums are distinct. No index bound works even for two sequences. -/
theorem exists_isCSet_not_cr {ε : ℝ} (hε : 0 < ε) :
    ∃ A, 0 ∉ A ∧ IsCSet A ∧ diff A = posCompl bands ∧ Light (fun n => 1 / (n : ℝ)) ε A ∧
      (∀ r, ∃ x : Fin r → ℕ, (∀ i, 0 < x i) ∧
        (Function.Injective fun I : Finset (Fin r) => ∑ i ∈ I, x i) ∧
        ∀ I : Finset (Fin r), I.Nonempty → ∑ i ∈ I, x i ∉ diff A) ∧
      (∀ r, ¬ IPrStar r (diff A)) ∧ ∀ R, ¬ CRBound A 2 R := by
  obtain ⟨A, h1, h2, h3, h4⟩ := exists_isCSet_diff_eq thick_bands (zero_notMem_posCompl _)
    (fun c x hx h => not_containsTranslate_bands c x hx fun I hI => by
      obtain ⟨e, he, h⟩ := h I hI
      exact ⟨e, not_not.1 fun h => he.2 ⟨he.1, h⟩, h⟩)
    (w := fun n => 1 / (n : ℝ)) (fun n => by positivity) tendsto_one_div_atTop_nhds_zero_nat hε
  have h5 : ∀ r, ∃ x : Fin r → ℕ, (∀ i, 0 < x i) ∧
      (Function.Injective fun I : Finset (Fin r) => ∑ i ∈ I, x i) ∧
      ∀ I : Finset (Fin r), I.Nonempty → ∑ i ∈ I, x i ∉ diff A := fun r => by
    obtain ⟨x, hx, hinj, h⟩ := exists_sums_bands r
    exact ⟨x, hx, hinj, fun I hI hd => (h3 ▸ hd : _ ∈ posCompl bands).2 (h I hI)⟩
  have h6 : ∀ r, ¬ IPrStar r (diff A) := fun r h => by
    obtain ⟨x, hx, -, h'⟩ := h5 r
    obtain ⟨I, hI, h⟩ := h x hx
    exact h' I hI h
  exact ⟨A, fun h => zero_notMem_posCompl _ (h1 h), h2, h3, h4, h5, h6,
    fun R hR => h6 R hR.iprStar_diff⟩

/-- A J-set of positive integers that is not combinatorially rich. This answers Question 3.5 of
Hindman, Hosseini, Strauss and Tootkaboni in the semigroup of positive integers under addition. -/
theorem exists_isJSet_not_isCR : ∃ A, 0 ∉ A ∧ IsJSet A ∧ ¬ IsCR A := by
  obtain ⟨A, h0, hA, -, -, -, -, h⟩ := exists_isCSet_not_cr one_pos
  exact ⟨A, h0, hA.isJSet, fun hC => (hC 2).elim h⟩

/-! ### An obstruction for very short sums -/

theorem iprStar_two_shifted : IPrStar 2 (posCompl shifted) := by
  intro x hx
  by_contra h
  push Not at h
  have key : ∀ I : Finset (Fin 2), I.Nonempty → ∑ i ∈ I, x i ∈ shifted := fun I hI =>
    not_not.1 fun hn => h I hI ⟨sum_pos (fun i _ => hx i) hI, hn⟩
  refine shifted_sumFree (by simpa using key {0} (singleton_nonempty _))
    (by simpa using key {1} (singleton_nonempty _)) ?_
  simpa [Fin.sum_univ_two] using key univ univ_nonempty

/-- No C-set has all its differences outside `shifted`. -/
theorem IsCSet.not_diff_subset {A : Set ℕ} (hA : IsCSet A) : ¬ diff A ⊆ posCompl shifted := by
  intro h
  obtain ⟨𝒦, hK, hX⟩ := hA.exists_patternClass h
  obtain ⟨P, hP⟩ := hK.nonempty
  obtain ⟨b, hb⟩ := hK.ne P hP
  obtain ⟨H, hH, hW⟩ := hX P hP 2 ![fun _ => 1, fun _ => 1 + 1] two_pos two_columns_pos
  have hd : 1 ≤ H.card := hH.card_pos
  have h1 : b + H.card ∈ P + cols ![fun _ => 1, fun _ => 1 + 1] H :=
    add_mem_add hb (mem_image.2 ⟨0, mem_univ _, by simp⟩)
  have h2 : b + H.card + H.card ∈ P + cols ![fun _ => 1, fun _ => 1 + 1] H := by
    rw [add_assoc]
    exact add_mem_add hb (mem_image.2 ⟨1, mem_univ _, by simp [mul_two]⟩)
  obtain ⟨z, hz, hzs⟩ := exists_sums_shifted hd
  obtain ⟨I, hI, hW'⟩ := hX _ hW 2 ![fun _ => 1, fun i => 1 + z i] two_pos two_columns_pos
  have h3 : b + H.card + ((∑ _i ∈ I, 1 : ℕ) : ℤ) ∈
      P + cols ![fun _ => 1, fun _ => 1 + 1] H + cols ![fun _ => 1, fun i => 1 + z i] I :=
    add_mem_add h1 (mem_image.2 ⟨0, mem_univ _, rfl⟩)
  have h4 : b + H.card + H.card + ((∑ i ∈ I, (1 + z i) : ℕ) : ℤ) ∈
      P + cols ![fun _ => 1, fun _ => 1 + 1] H + cols ![fun _ => 1, fun i => 1 + z i] I :=
    add_mem_add h2 (mem_image.2 ⟨1, mem_univ _, rfl⟩)
  refine (hK.diff_mem _ hW' _ h3 (H.card + ∑ i ∈ I, z i) (by omega) ?_).2 (hzs I hI)
  convert h4 using 1
  rw [sum_add_distrib]
  push_cast
  ring

/-- There is a thick `IP_2*` set `D` that is the difference set of a CR set, although no C-set has
all its differences in `D`. -/
theorem exists_thick_iprStar_two : ∃ D : Set ℕ, 0 ∉ D ∧ Thick D ∧ IPrStar 2 D ∧
    (∃ A, 0 ∉ A ∧ IsCR A ∧ diff A = D) ∧ ∀ A, IsCSet A → ¬ diff A ⊆ D :=
  ⟨posCompl shifted, zero_notMem_posCompl _, thick_shifted, iprStar_two_shifted,
    (exists_isCR_diff_eq_iff thick_shifted (zero_notMem_posCompl _)).2 ⟨2, iprStar_two_shifted⟩,
    fun _ hA => hA.not_diff_subset⟩

/-- There is a CR set of positive integers, with an `IP_2*` difference set, that contains no integer
translate of any C-set. -/
theorem exists_isCR_no_translate : ∃ A, 0 ∉ A ∧ IsCR A ∧ IPrStar 2 (diff A) ∧
    ∀ C, IsCSet C → ∀ t : ℤ, ¬ ∀ c ∈ C, ∃ a ∈ A, (a : ℤ) = t + c := by
  obtain ⟨D, -, -, hD, ⟨A, h0, hA, rfl⟩, h⟩ := exists_thick_iprStar_two
  refine ⟨A, h0, hA, hD, fun C hC t ht => h C hC ?_⟩
  rintro d ⟨hd, c, hc, hcd⟩
  obtain ⟨a, ha, hac⟩ := ht c hc
  obtain ⟨b, hb, hbc⟩ := ht _ hcd
  exact ⟨hd, a, ha, by rwa [show a + d = b by push_cast at hbc; omega]⟩

/-! ### Additions: the sets `E_h` and the multiplicative semigroup -/

/-- The set `E_h` of Section 3 of `PROOF.md`: the positive integers that are at most `h` or at
distance at most `h` from an element of `E`. -/
def widen (E : Set ℕ) (h : ℕ) : Set ℕ :=
  {n | 0 < n ∧ (n ≤ h ∨ ∃ e ∈ E, ∃ c : ℤ, -(h : ℤ) ≤ c ∧ c ≤ h ∧ (n : ℤ) = e + c)}

/-- If `E` contains no integer translate of an infinite finite-sums set, then no `E_h` contains an
infinite finite-sums set. -/
theorem exists_sum_notMem_widen {E : Set ℕ}
    (hE : ∀ (c : ℤ) (x : ℕ → ℕ), (∀ i, 0 < x i) → ¬ ContainsTranslate E c x) (h : ℕ)
    (x : ℕ → ℕ) (hx : ∀ i, 0 < x i) :
    ∃ I : Finset ℕ, I.Nonempty ∧ ∑ i ∈ I, x i ∉ widen E h := by
  obtain ⟨p, hp⟩ := exists_unionIdem
  have h1 : ∀ᶠ H : Finset ℕ in p, ∀ c ∈ Icc (-(h : ℤ)) h, ∑ t ∈ H, (x t : ℤ) ≠ 0 →
      ∀ e ∈ E, (e : ℤ) ≠ c + ∑ t ∈ H, (x t : ℤ) :=
    (eventually_all_finset _).2 fun c _ => hp.eventually_avoid E c (hE c) _
  have h2 := hp.eventually_avoid {n | n ≤ h} 0 (fun y hy hc => by
    obtain ⟨e, he, heq⟩ := hc (range (h + 1)) ⟨0, by simp⟩
    have h3 : h + 1 ≤ ∑ i ∈ range (h + 1), y i := by
      calc h + 1 = ∑ i ∈ range (h + 1), 1 := by simp
        _ ≤ _ := sum_le_sum fun i _ => hy i
    rw [zero_add, ← Nat.cast_sum] at heq
    have he : e ≤ h := he
    omega) fun t => (x t : ℤ)
  obtain ⟨H, ⟨h1, h2⟩, hne⟩ := ((h1.and h2).and hp.ne).exists
  have hpos : 0 < ∑ t ∈ H, x t := sum_pos (fun i _ => hx i) hne
  have hz : ∑ t ∈ H, (x t : ℤ) ≠ 0 := by exact_mod_cast hpos.ne'
  refine ⟨H, hne, fun ⟨_, hH⟩ => ?_⟩
  rcases hH with hH | ⟨e, he, c, hc, hc', heq⟩
  · exact h2 hz _ hH (by simp)
  · refine h1 (-c) (mem_Icc.2 ⟨by omega, by omega⟩) hz e he ?_
    push_cast at heq
    omega

/-- The exponent of two in a positive integer. -/
def twoExp (n : ℕ+) : ℕ := (n : ℕ).factorization 2

theorem twoExp_mul (m n : ℕ+) : twoExp (m * n) = twoExp m + twoExp n := by
  simp [twoExp, Nat.factorization_mul m.ne_zero n.ne_zero]

theorem twoExp_two_pow (n : ℕ) : twoExp (2 ^ n) = n := by
  simp [twoExp, Nat.prime_two.factorization_pow]

theorem twoExp_prod (H : Finset ℕ) (f : ℕ → ℕ+) :
    twoExp (∏ t ∈ H, f t) = ∑ t ∈ H, twoExp (f t) := by
  induction H using Finset.cons_induction with
  | empty => simp [twoExp]
  | cons t H ht ih => rw [prod_cons, sum_cons, twoExp_mul, ih]

/-- The multiplicative version of `Passes`: after multiplying by a common positive integer, all the
products over `H` lie in `A`. -/
def MulPasses (A : Set ℕ+) {k : ℕ} (f : Fin k → ℕ → ℕ+) (H : Finset ℕ) : Prop :=
  H.Nonempty ∧ ∃ a, ∀ i, a * ∏ t ∈ H, f i t ∈ A

/-- In the semigroup of positive integers under multiplication there is a J-set for which no index
bound works even for two sequences. -/
theorem exists_mul_isJSet_not_isCR : ∃ B : Set ℕ+,
    (∀ (k : ℕ) (f : Fin k → ℕ → ℕ+), ∃ H, MulPasses B f H) ∧
      ∀ R, ∃ f : Fin 2 → ℕ → ℕ+, ∀ H ⊆ range R, ¬ MulPasses B f H := by
  obtain ⟨A, -, hA, -, -, hr, -⟩ := exists_isCSet_not_cr one_pos
  refine ⟨{n | twoExp n ∈ A}, fun k f => ?_, fun R => ?_⟩
  · obtain ⟨H, hH, a, _, h⟩ := hA.isJSet k (fun i t => 1 + twoExp (f i t)) fun i t => by omega
    refine ⟨H, hH, 2 ^ (a + H.card), fun i => ?_⟩
    have := h i
    rw [sum_add_distrib, ← card_eq_sum_ones, ← add_assoc] at this
    rwa [Set.mem_ofPred_eq, twoExp_mul, twoExp_two_pow, twoExp_prod]
  · obtain ⟨x, hx, -, h⟩ := hr R
    let y : ℕ → ℕ := fun i => if h : i < R then x ⟨i, h⟩ else 1
    refine ⟨![fun _ => 1, fun i => 2 ^ y i], fun H hHR ⟨hH, a, ha⟩ => ?_⟩
    have h0 := ha 0
    have h1 := ha 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, prod_const_one, mul_one,
      Set.mem_ofPred_eq, twoExp_mul, twoExp_prod, twoExp_two_pow] at h0 h1
    let I : Finset (Fin R) := univ.filter fun i => (i : ℕ) ∈ H
    have hI : I.map Fin.valEmbedding = H := by
      ext i
      simp only [I, Finset.mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
      exact ⟨by rintro ⟨j, hj, rfl⟩; exact hj, fun hi => ⟨⟨i, mem_range.1 (hHR hi)⟩, hi, rfl⟩⟩
    have hIne : I.Nonempty := map_nonempty.1 (hI ▸ hH)
    have hs : ∑ i ∈ H, y i = ∑ i ∈ I, x i := by
      rw [← hI, sum_map]
      exact sum_congr rfl fun i _ => by simp [y]
    exact h I hIne ⟨sum_pos (fun i _ => hx i) hIne, _, h0, hs ▸ h1⟩

end JSetsPrescribedDifferences

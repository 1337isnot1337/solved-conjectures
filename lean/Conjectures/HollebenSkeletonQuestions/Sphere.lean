import Mathlib.Tactic.FinCases
import Conjectures.HollebenSkeletonQuestions.Symbolic

/-!
# The join of the boundaries of two tetrahedra

Bounds for the symbolic defects of `J_2`, `J_3` and `J_4`.
-/

namespace HollebenSkeletonQuestions

open Finset

section General

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A set that contains no member of the family `F`, that is, the complement of a cover. -/
def Avoids (F : Set (Finset V)) (D : Finset V) : Prop := ∀ s ∈ F, ¬ s ⊆ D

theorem avoids_iff (F : Set (Finset V)) (D : Finset V) : Avoids F D ↔ IsCover F (univ \ D) := by
  refine forall₂_congr fun s _ => ?_
  simp [Finset.subset_iff]

theorem weight_sdiff (u : V →₀ ℕ) (D : Finset V) :
    weight u (univ \ D) + weight u D = weight u univ :=
  sum_sdiff (subset_univ D)

theorem mem_symbolicExponents_iff (F : Set (Finset V)) (m : ℕ) (u : V →₀ ℕ) :
    u ∈ symbolicExponents F m ↔ ∀ D, Avoids F D → m + weight u D ≤ weight u univ := by
  constructor
  · intro h D hD
    have h1 := h _ ((avoids_iff F D).mp hD)
    have h2 := weight_sdiff u D
    omega
  · intro h C hC
    have h1 := h (univ \ C) ((avoids_iff F _).mpr (by simpa using hC))
    have h2 := weight_sdiff u C
    omega

/-- A vector is a minimal exponent if each of its positive entries lies in a tight inequality. -/
theorem minimal_of_tight {F : Set (Finset V)} {m : ℕ} {u : V →₀ ℕ}
    (hu : u ∈ symbolicExponents F m)
    (h : ∀ v, ∃ D, Avoids F D ∧ v ∉ D ∧ weight u univ ≤ m + weight u D) :
    Minimal (· ∈ symbolicExponents F m) u := by
  refine ⟨hu, fun w hw hwu v => ?_⟩
  by_contra hlt
  obtain ⟨D, hD, hvD, ht⟩ := h v
  have h1 := (mem_symbolicExponents_iff F m w).mp hw D hD
  have h2 := weight_sdiff w D
  have h3 := weight_sdiff u D
  have h4 : weight w (univ \ D) < weight u (univ \ D) :=
    sum_lt_sum (fun x _ => hwu x) ⟨v, by simpa using hvD, not_le.mp hlt⟩
  omega

/-- Each positive entry of a minimal exponent lies in a tight inequality. -/
theorem exists_tight {F : Set (Finset V)} {m : ℕ} {u : V →₀ ℕ}
    (hu : Minimal (· ∈ symbolicExponents F m) u) {v : V} (hv : u v ≠ 0) :
    ∃ D, Avoids F D ∧ v ∉ D ∧ weight u univ = m + weight u D := by
  set w := u - Finsupp.single v 1 with hw
  have hwu : w + Finsupp.single v 1 = u :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hv))
  have h1 : w ∉ symbolicExponents F m := fun h => by
    have h2 := hu.le_of_le h (hwu ▸ le_self_add) v
    have h3 := DFunLike.congr_fun hwu v
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h3
    omega
  rw [mem_symbolicExponents_iff] at h1
  push Not at h1
  obtain ⟨D, hD, hlt⟩ := h1
  have h2 := (mem_symbolicExponents_iff F m u).mp hu.prop D hD
  have h3 : ∀ E, weight u E = weight w E + if v ∈ E then 1 else 0 := fun E => by
    rw [← hwu, weight_add]
    congr 1
    simp [weight, Finsupp.single_apply]
  have h4 := h3 univ
  have h5 := h3 D
  simp only [mem_univ, ite_true] at h4
  refine ⟨D, hD, fun hvD => ?_, ?_⟩
  · rw [ite_eq_left hvD] at h5; omega
  · split_ifs at h5 <;> omega

theorem degree_of_mem_power {F : Set (Finset V)} {k m : ℕ} (hF : ∀ s ∈ F, #s = k) {u : V →₀ ℕ}
    (hu : u ∈ powerExponents F m) : m * k ≤ weight u univ := by
  obtain ⟨s, hs, hle⟩ := hu
  calc m * k = ∑ i : Fin m, #(s i) := by simp [fun i => hF _ (hs i)]
    _ = ∑ i : Fin m, ∑ v, ind (s i) v := by simp [ind_apply]
    _ = ∑ v, (∑ i : Fin m, ind (s i)) v := by
        rw [sum_comm]; simp [Finsupp.finsetSum_apply]
    _ ≤ weight u univ := sum_le_sum fun v _ => hle v

end General

/-! ### The complex -/

/-- The vertices of the two tetrahedra. -/
abbrev Vtx : Type := Fin 4 ⊕ Fin 4

/-- The join of the boundaries of two tetrahedra. -/
def twoTetrahedra : PreAbstractSimplicialComplex Vtx :=
  join (simplexBoundary (Fin 4)) (simplexBoundary (Fin 4))

theorem isFace_simplexBoundary {t : Finset (Fin 4)} :
    IsFace (simplexBoundary (Fin 4)) t ↔ t ≠ univ := by
  constructor
  · rintro (rfl | h)
    · decide
    · exact h.2
  · intro h
    rcases t.eq_empty_or_nonempty with ht | ht
    · exact .inl ht
    · exact .inr ⟨ht, h⟩

theorem mem_twoTetrahedra {s : Finset Vtx} :
    s ∈ twoTetrahedra ↔ s.Nonempty ∧ s.toLeft ≠ univ ∧ s.toRight ≠ univ := by
  rw [← isFace_simplexBoundary, ← isFace_simplexBoundary]; rfl

/-- The faces with `k` elements. -/
def faceFamily (k : ℕ) : Set (Finset Vtx) := {s | s ∈ twoTetrahedra ∧ #s = k}

theorem mem_faceFamily_of_lt {k : ℕ} (h0 : 0 < k) (hk : k < 4) {s : Finset Vtx} (hs : #s = k) :
    s ∈ faceFamily k := by
  have h1 := card_toLeft_add_card_toRight (u := s)
  refine ⟨mem_twoTetrahedra.mpr ⟨card_pos.mp (by omega), fun h => ?_, fun h => ?_⟩, hs⟩ <;>
  · rw [h, card_univ, Fintype.card_fin] at h1; omega

theorem avoids_iff_card {k : ℕ} (h0 : 0 < k) (hk : k < 4) (D : Finset Vtx) :
    Avoids (faceFamily k) D ↔ #D < k := by
  constructor
  · intro h
    by_contra hlt
    obtain ⟨s, hs, hc⟩ := exists_subset_card_eq (not_lt.mp hlt)
    exact h s (mem_faceFamily_of_lt h0 hk hc) hs
  · intro h s hs hsD
    have := card_le_card hsD
    rw [hs.2] at this
    omega

theorem dim_twoTetrahedra : dim twoTetrahedra = 5 := by
  have hle : ∀ d ∈ {d | ∃ s ∈ twoTetrahedra, #s = d + 1}, d ≤ 5 := by
    rintro d ⟨s, hs, hc⟩
    obtain ⟨-, h1, h2⟩ := mem_twoTetrahedra.mp hs
    have h3 := card_lt_univ_of_notMem (s := s.toLeft) (x := (by
      exact (not_forall.mp fun h => h1 (eq_univ_iff_forall.mpr h)).choose))
      (not_forall.mp fun h => h1 (eq_univ_iff_forall.mpr h)).choose_spec
    have h4 := card_lt_univ_of_notMem (s := s.toRight) (x := (by
      exact (not_forall.mp fun h => h2 (eq_univ_iff_forall.mpr h)).choose))
      (not_forall.mp fun h => h2 (eq_univ_iff_forall.mpr h)).choose_spec
    have h5 := card_toLeft_add_card_toRight (u := s)
    rw [Fintype.card_fin] at h3 h4
    omega
  have hmem : 5 ∈ {d | ∃ s ∈ twoTetrahedra, #s = d + 1} :=
    ⟨univ \ {.inl 0, .inr 0}, mem_twoTetrahedra.mpr (by decide), by decide⟩
  exact le_antisymm (csSup_le ⟨5, hmem⟩ hle) (le_csSup ⟨5, hle⟩ hmem)

theorem weight_univ (u : Vtx →₀ ℕ) : weight u univ =
    (u (.inl 0) + u (.inl 1) + u (.inl 2) + u (.inl 3)) +
      (u (.inr 0) + u (.inr 1) + u (.inr 2) + u (.inr 3)) := by
  rw [weight, Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_four]

/-! ### Many extra generators for `J_2` -/

/-- The exponent vectors for `J_2`: six small entries and two equal large ones. -/
noncomputable def vecTwo (m : ℕ) (t : Fin 6 → ℕ) : Vtx →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim ![t 0, t 1, t 2, t 3]
    ![t 4, t 5, m - (t 0 + t 1 + t 2 + t 3 + t 4 + t 5),
      m - (t 0 + t 1 + t 2 + t 3 + t 4 + t 5)])

theorem vecTwo_apply (m : ℕ) (t : Fin 6 → ℕ) (v : Vtx) : vecTwo m t v =
    Sum.elim ![t 0, t 1, t 2, t 3] ![t 4, t 5, m - (t 0 + t 1 + t 2 + t 3 + t 4 + t 5),
      m - (t 0 + t 1 + t 2 + t 3 + t 4 + t 5)] v := rfl

theorem weight_vecTwo (m : ℕ) (t : Fin 6 → ℕ) : weight (vecTwo m t) univ =
    (t 0 + t 1 + t 2 + t 3) + (t 4 + t 5 + (m - (t 0 + t 1 + t 2 + t 3 + t 4 + t 5)) +
      (m - (t 0 + t 1 + t 2 + t 3 + t 4 + t 5))) := by
  rw [weight_univ]; rfl

theorem vecTwo_mem {m q : ℕ} (hq : 7 * q ≤ m) {t : Fin 6 → ℕ} (ht : ∀ i, t i ≤ q) (h0 : t ≠ 0) :
    vecTwo m t ∈ extraGenerators (powerExponents (faceFamily 2) m)
      (symbolicExponents (faceFamily 2) m) := by
  have b0 := ht 0; have b1 := ht 1; have b2 := ht 2
  have b3 := ht 3; have b4 := ht 4; have b5 := ht 5
  have hpos : 0 < t 0 + t 1 + t 2 + t 3 + t 4 + t 5 := by
    by_contra h
    apply h0
    funext i
    fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Pi.zero_apply] <;> omega
  have hw := weight_vecTwo m t
  have hbound : ∀ v, vecTwo m t v ≤ m - (t 0 + t 1 + t 2 + t 3 + t 4 + t 5) := by
    rintro (v | v) <;> fin_cases v <;> rw [vecTwo_apply] <;> simp <;> omega
  refine ⟨minimal_of_tight ?_ fun v => ?_, fun h => ?_⟩
  · rw [mem_symbolicExponents_iff]
    intro D hD
    rw [avoids_iff_card (by norm_num) (by norm_num)] at hD
    have h1 : weight (vecTwo m t) D ≤ m - (t 0 + t 1 + t 2 + t 3 + t 4 + t 5) := by
      rcases D.eq_empty_or_nonempty with rfl | hne
      · simp [weight]
      · obtain ⟨v, rfl⟩ := card_eq_one.mp (show #D = 1 by have := card_pos.mpr hne; omega)
        rw [weight, sum_singleton]
        exact hbound v
    omega
  · by_cases hv : v = .inr 2
    · refine ⟨{.inr 3}, (avoids_iff_card (by norm_num) (by norm_num) _).mpr (by simp), ?_, ?_⟩
      · subst hv; decide
      · have : weight (vecTwo m t) {.inr 3} = m - (t 0 + t 1 + t 2 + t 3 + t 4 + t 5) := by
          rw [weight, sum_singleton]; rfl
        omega
    · refine ⟨{.inr 2}, (avoids_iff_card (by norm_num) (by norm_num) _).mpr (by simp), ?_, ?_⟩
      · simpa using hv
      · have : weight (vecTwo m t) {.inr 2} = m - (t 0 + t 1 + t 2 + t 3 + t 4 + t 5) := by
          rw [weight, sum_singleton]; rfl
        omega
  · have := degree_of_mem_power (fun s hs => hs.2) h
    omega

theorem vecTwo_injective (m : ℕ) : Function.Injective (vecTwo m) := fun s t h => by
  have h' := fun v => DFunLike.congr_fun h v
  funext i
  fin_cases i
  · exact h' (.inl 0)
  · exact h' (.inl 1)
  · exact h' (.inl 2)
  · exact h' (.inl 3)
  · exact h' (.inr 0)
  · exact h' (.inr 1)

theorem injective_val (n : ℕ) :
    Function.Injective fun (t : Fin 6 → Fin n) (i : Fin 6) => (t i : ℕ) := fun _ _ h =>
  funext fun i => Fin.ext (congrFun h i)

theorem le_ncard_two {m n : ℕ} (hn : 7 * n ≤ m + 7) (h0 : 0 < n) :
    n ^ 6 - 1 ≤ (extraGenerators (powerExponents (faceFamily 2) m)
      (symbolicExponents (faceFamily 2) m)).ncard := by
  classical
  have : NeZero n := ⟨h0.ne'⟩
  have hc : #((univ : Finset (Fin 6 → Fin n)).erase 0) = n ^ 6 - 1 := by
    rw [card_erase_of_mem (mem_univ _)]; simp
  rw [← hc, ← Set.ncard_coe_finset,
    ← Set.ncard_image_of_injective _ ((vecTwo_injective m).comp (injective_val n))]
  refine Set.ncard_le_ncard ?_ (extraGenerators_finite _ _)
  rintro _ ⟨t, ht, rfl⟩
  refine vecTwo_mem (q := n - 1) (by omega) (fun i => Nat.le_sub_one_of_lt (t i).2) fun h => ?_
  refine (mem_erase.mp (mem_coe.mp ht)).1 (funext fun i => Fin.ext ?_)
  simpa using congrFun h i

/-! ### Few extra generators for `J_3` -/

theorem structure_three {m : ℕ} (hm : 0 < m) {u : Vtx →₀ ℕ}
    (hu : Minimal (· ∈ symbolicExponents (faceFamily 3) m) u) :
    ∃ T : Finset Vtx, #T = 3 ∧ ∃ M, (∀ v ∈ T, u v = M) ∧ M + weight u (univ \ T) = m := by
  have hav : ∀ D : Finset Vtx, #D < 3 → m + weight u D ≤ weight u univ := fun D hD =>
    (mem_symbolicExponents_iff _ _ _).mp hu.prop D
      ((avoids_iff_card (by norm_num) (by norm_num) D).mpr hD)
  obtain ⟨a, -, ha⟩ := exists_max_image (univ : Finset Vtx) u ⟨.inl 0, mem_univ _⟩
  have ha0 : u a ≠ 0 := fun h => by
    have h1 := hav ∅ (by simp)
    have h2 : weight u univ = 0 := sum_eq_zero fun v _ => by have := ha v (mem_univ v); omega
    omega
  obtain ⟨D, hD, haD, ht⟩ := exists_tight hu ha0
  rw [avoids_iff_card (by norm_num) (by norm_num)] at hD
  have hins : weight u (insert a D) = u a + weight u D := sum_insert haD
  have hcard : #D = 2 := by
    by_contra hne
    have h1 := hav (insert a D) (by rw [card_insert_of_notMem haD]; omega)
    omega
  have hmax : ∀ d ∈ D, u d = u a := by
    intro d hd
    refine le_antisymm (ha d (mem_univ d)) ?_
    have h1 := hav (insert a (D.erase d)) (by
      rw [card_insert_of_notMem fun h => haD (mem_of_mem_erase h), card_erase_of_mem hd]; omega)
    have h2 : weight u (insert a (D.erase d)) = u a + weight u (D.erase d) :=
      sum_insert fun h => haD (mem_of_mem_erase h)
    have h3 : u d + weight u (D.erase d) = weight u D := add_sum_erase D (fun x => u x) hd
    omega
  refine ⟨insert a D, by rw [card_insert_of_notMem haD, hcard], u a, fun v hv => ?_, ?_⟩
  · rcases mem_insert.mp hv with rfl | h
    · rfl
    · exact hmax v h
  · have h1 := weight_sdiff u (insert a D)
    omega

/-- The vector that is `t` outside of `T` and constant on `T`. -/
noncomputable def vecThree (m : ℕ) (T : Finset Vtx) (t : {v // v ∉ T} → Fin (m + 1)) :
    Vtx →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v =>
    if h : v ∉ T then (t ⟨v, h⟩ : ℕ) else m - ∑ x, (t x : ℕ)

theorem ncard_three_le {m : ℕ} (hm : 0 < m) :
    (extraGenerators (powerExponents (faceFamily 3) m)
      (symbolicExponents (faceFamily 3) m)).ncard ≤ 56 * (m + 1) ^ 5 := by
  classical
  let B : Finset (Vtx →₀ ℕ) :=
    (univ.powersetCard 3).biUnion fun T => univ.image (vecThree m T)
  have hB : #B ≤ 56 * (m + 1) ^ 5 := by
    have h1 : #((univ : Finset Vtx).powersetCard 3) = 56 := by
      rw [card_powersetCard]; decide
    rw [← h1]
    refine card_biUnion_le_card_mul _ _ _ fun T hT => card_image_le.trans ?_
    have h2 : Fintype.card {v // v ∉ T} = 5 := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, (mem_powersetCard.mp hT).2]; rfl
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, h2]
  refine le_trans ?_ hB
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (finite_toSet _)
  rintro u ⟨hu, -⟩
  obtain ⟨T, hT, M, hM, hsum⟩ := structure_three hm hu
  have hle : ∀ v ∉ T, u v < m + 1 := fun v hv => by
    have : u v ≤ weight u (univ \ T) :=
      single_le_sum (f := fun x => u x) (fun _ _ => Nat.zero_le _) (by simpa using hv)
    omega
  refine mem_coe.mpr (mem_biUnion.mpr ⟨T, mem_powersetCard.mpr ⟨subset_univ _, hT⟩,
    mem_image.mpr ⟨fun v => ⟨u v.1, hle v.1 v.2⟩, mem_univ _, ?_⟩⟩)
  have hs : ∑ x : {v // v ∉ T}, u x.1 = weight u (univ \ T) :=
    (sum_subtype (univ \ T) (fun x => by simp) fun x => u x).symm
  ext v
  change (if h : v ∉ T then u v else m - ∑ x : {v // v ∉ T}, u x.1) = u v
  split_ifs with h
  · rw [hs, hM v h]; omega
  · rfl

/-! ### Many extra generators for `J_4` -/

theorem avoids_four_classify (D : Finset Vtx)
    (h : ∀ s ⊆ D, #s = 4 → s.toLeft = univ ∨ s.toRight = univ) :
    #D ≤ 3 ∨ D = univ.map .inl ∨ D = univ.map .inr := by
  by_contra hne
  push Not at hne
  obtain ⟨h1, h2, h3⟩ := hne
  have hsum := card_toLeft_add_card_toRight (u := D)
  have hl : #D.toLeft ≤ 4 := by simpa using card_le_univ D.toLeft
  have hr : #D.toRight ≤ 4 := by simpa using card_le_univ D.toRight
  have hr0 : #D.toRight ≠ 0 := fun h0 => h2 (by
    have e1 : D.toLeft = univ := (card_eq_iff_eq_univ _).mp (by rw [Fintype.card_fin]; omega)
    have e2 : D.toRight = ∅ := card_eq_zero.mp h0
    rw [← toLeft_disjSum_toRight (u := D), e1, e2, disjSum_empty])
  have hl0 : #D.toLeft ≠ 0 := fun h0 => h3 (by
    have e1 : D.toRight = univ := (card_eq_iff_eq_univ _).mp (by rw [Fintype.card_fin]; omega)
    have e2 : D.toLeft = ∅ := card_eq_zero.mp h0
    rw [← toLeft_disjSum_toRight (u := D), e1, e2, empty_disjSum])
  obtain ⟨a, b, ha, ha', hb, hb', hab⟩ : ∃ a b, a ≤ #D.toLeft ∧ a ≤ 3 ∧ b ≤ #D.toRight ∧ b ≤ 3 ∧
      a + b = 4 := ⟨min #D.toLeft 3, 4 - min #D.toLeft 3, by omega⟩
  obtain ⟨A, hA, hAc⟩ := exists_subset_card_eq ha
  obtain ⟨B, hB, hBc⟩ := exists_subset_card_eq hb
  have hs : A.disjSum B ⊆ D := by
    rw [← toLeft_disjSum_toRight (u := D)]; exact disjSum_mono hA hB
  rcases h _ hs (by rw [card_disjSum]; omega) with h | h
  · rw [toLeft_disjSum] at h
    rw [h, card_univ, Fintype.card_fin] at hAc; omega
  · rw [toRight_disjSum] at h
    rw [h, card_univ, Fintype.card_fin] at hBc; omega

theorem avoids_four_side (D : Finset Vtx) (hD : D = univ.map .inl ∨ D = univ.map .inr) :
    Avoids (faceFamily 4) D := by
  rintro s ⟨hs, hc⟩ hsD
  have hDc : #D = 4 := by rcases hD with rfl | rfl <;> simp
  obtain rfl := eq_of_subset_of_card_le hsD (by omega)
  obtain ⟨-, h1, h2⟩ := mem_twoTetrahedra.mp hs
  rcases hD with rfl | rfl
  · exact h1 (by decide)
  · exact h2 (by decide)

/-- The exponent vectors for `J_4`: the entries on each tetrahedron have the sum `m`. -/
noncomputable def vecFour (m : ℕ) (t : Fin 6 → ℕ) : Vtx →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim
    ![m / 3 - t 0, m / 3 - t 1, m / 3 - t 2, m - 3 * (m / 3) + (t 0 + t 1 + t 2)]
    ![m / 3 - t 3, m / 3 - t 4, m / 3 - t 5, m - 3 * (m / 3) + (t 3 + t 4 + t 5)])

theorem vecFour_apply (m : ℕ) (t : Fin 6 → ℕ) (v : Vtx) : vecFour m t v = Sum.elim
    ![m / 3 - t 0, m / 3 - t 1, m / 3 - t 2, m - 3 * (m / 3) + (t 0 + t 1 + t 2)]
    ![m / 3 - t 3, m / 3 - t 4, m / 3 - t 5, m - 3 * (m / 3) + (t 3 + t 4 + t 5)] v := rfl

theorem vecFour_mem {m q : ℕ} (hq : 3 * q + 2 ≤ m / 3) {t : Fin 6 → ℕ} (ht : ∀ i, t i ≤ q) :
    vecFour m t ∈ extraGenerators (powerExponents (faceFamily 4) m)
      (symbolicExponents (faceFamily 4) m) := by
  have b0 := ht 0; have b1 := ht 1; have b2 := ht 2
  have b3 := ht 3; have b4 := ht 4; have b5 := ht 5
  have hl : weight (vecFour m t) (univ.map .inl) = m := by
    rw [weight, sum_map, Fin.sum_univ_four]
    change (m / 3 - t 0) + (m / 3 - t 1) + (m / 3 - t 2) +
      (m - 3 * (m / 3) + (t 0 + t 1 + t 2)) = m
    omega
  have hr : weight (vecFour m t) (univ.map .inr) = m := by
    rw [weight, sum_map, Fin.sum_univ_four]
    change (m / 3 - t 3) + (m / 3 - t 4) + (m / 3 - t 5) +
      (m - 3 * (m / 3) + (t 3 + t 4 + t 5)) = m
    omega
  have hw : weight (vecFour m t) univ = 2 * m := by
    have h1 := weight_sdiff (vecFour m t) (univ.map .inl)
    rw [show (univ \ univ.map .inl : Finset Vtx) = univ.map .inr by decide] at h1
    omega
  have hbound : ∀ v, vecFour m t v ≤ m / 3 := by
    rintro (v | v) <;> fin_cases v <;> rw [vecFour_apply] <;> simp <;> omega
  refine ⟨minimal_of_tight ?_ fun v => ?_, fun h => ?_⟩
  · rw [mem_symbolicExponents_iff]
    intro D hD
    have h1 := avoids_four_classify D fun s hsD hc => by
      by_contra h
      push Not at h
      exact hD s ⟨mem_twoTetrahedra.mpr ⟨card_pos.mp (by omega), h⟩, hc⟩ hsD
    rcases h1 with h1 | rfl | rfl
    · have h2 : weight (vecFour m t) D ≤ #D * (m / 3) :=
        sum_le_card_nsmul D _ _ fun v _ => hbound v
      have h3 : #D * (m / 3) ≤ 3 * (m / 3) := Nat.mul_le_mul_right _ h1
      omega
    · omega
    · omega
  · rcases v with v | v
    · exact ⟨univ.map .inr, avoids_four_side _ (.inr rfl), by simp, by omega⟩
    · exact ⟨univ.map .inl, avoids_four_side _ (.inl rfl), by simp, by omega⟩
  · have := degree_of_mem_power (fun s hs => hs.2) h
    omega

theorem le_ncard_four {m n : ℕ} (hn : 3 * n ≤ m / 3 + 1) (h0 : 0 < n) :
    n ^ 6 ≤ (extraGenerators (powerExponents (faceFamily 4) m)
      (symbolicExponents (faceFamily 4) m)).ncard := by
  have hc : #(univ : Finset (Fin 6 → Fin n)) = n ^ 6 := by simp
  have hinj : Function.Injective fun t : Fin 6 → Fin n => vecFour m fun i => (t i : ℕ) := by
    intro s t h
    have h' := fun v => DFunLike.congr_fun h v
    have e : ∀ i, m / 3 - (s i : ℕ) = m / 3 - (t i : ℕ) → s i = t i := fun i hi => by
      have h1 := (s i).2
      have h2 := (t i).2
      exact Fin.ext (by omega)
    funext i
    fin_cases i
    · exact e 0 (h' (.inl 0))
    · exact e 1 (h' (.inl 1))
    · exact e 2 (h' (.inl 2))
    · exact e 3 (h' (.inr 0))
    · exact e 4 (h' (.inr 1))
    · exact e 5 (h' (.inr 2))
  rw [← hc, ← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ hinj]
  refine Set.ncard_le_ncard ?_ (extraGenerators_finite _ _)
  rintro _ ⟨t, -, rfl⟩
  exact vecFour_mem (q := n - 1) (by omega) fun i => by have := (t i).2; omega

/-! ### Comparison -/

variable (K : Type*) [Field K]

theorem sdefect_twoTetrahedra (k m : ℕ) : sdefect (skeletonIdeal K twoTetrahedra k) m =
    (extraGenerators (powerExponents (faceFamily k) m)
      (symbolicExponents (faceFamily k) m)).ncard :=
  sdefect_eq_ncard (faceFamily k) m

/-- The symbolic defect of `J_2` grows at least like `m ^ 6`. -/
theorem le_sdefect_two {m n : ℕ} (hn : 12 * n ≤ m) (h0 : 0 < n) :
    n ^ 6 - 1 ≤ sdefect (skeletonIdeal K twoTetrahedra 2) m := by
  rw [sdefect_twoTetrahedra]; exact le_ncard_two (by omega) h0

/-- The symbolic defect of `J_3` grows at most like `m ^ 5`. -/
theorem sdefect_three_le {m : ℕ} (hm : 0 < m) :
    sdefect (skeletonIdeal K twoTetrahedra 3) m ≤ 56 * (m + 1) ^ 5 := by
  rw [sdefect_twoTetrahedra]; exact ncard_three_le hm

/-- The symbolic defect of `J_4` grows at least like `m ^ 6`. -/
theorem le_sdefect_four {m n : ℕ} (hn : 12 * n ≤ m) (h0 : 0 < n) :
    n ^ 6 ≤ sdefect (skeletonIdeal K twoTetrahedra 4) m := by
  rw [sdefect_twoTetrahedra]; exact le_ncard_four (by omega) h0

theorem sdefect_comparison : ∃ M : ℕ, ∀ m, M ≤ m →
    sdefect (skeletonIdeal K twoTetrahedra 3) m < sdefect (skeletonIdeal K twoTetrahedra 2) m ∧
      sdefect (skeletonIdeal K twoTetrahedra 3) m <
        sdefect (skeletonIdeal K twoTetrahedra 4) m := by
  set c : ℕ := 56 * 13 ^ 5 with hc
  refine ⟨12 * (c + 2), fun m hm => ?_⟩
  set n := m / 12 with hn
  have hcv : 12 ≤ c := by rw [hc]; norm_num
  have hnc : c + 2 ≤ n := by omega
  have h1 : (m + 1) ^ 5 ≤ (13 * n) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have h2 : 56 * (m + 1) ^ 5 + 2 ≤ n ^ 6 := by
    calc 56 * (m + 1) ^ 5 + 2 ≤ 56 * (13 * n) ^ 5 + 2 := by omega
      _ = c * n ^ 5 + 2 := by rw [hc, mul_pow, mul_assoc]
      _ ≤ c * n ^ 5 + 2 * n ^ 5 := by
          have : 1 ≤ n ^ 5 := Nat.one_le_pow _ _ (by omega)
          omega
      _ = (c + 2) * n ^ 5 := by rw [add_mul]
      _ ≤ n * n ^ 5 := Nat.mul_le_mul_right _ hnc
      _ = n ^ 6 := by rw [pow_succ' n 5]
  have h3 := sdefect_three_le K (m := m) (by omega)
  have h4 := le_sdefect_two K (m := m) (n := n) (by omega) (by omega)
  have h5 := le_sdefect_four K (m := m) (n := n) (by omega) (by omega)
  omega

end HollebenSkeletonQuestions

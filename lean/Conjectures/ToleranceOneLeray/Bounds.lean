import Conjectures.ToleranceOneLeray.Main

/-!
# The answer to Question 6.2 and the bound for tolerance one

This module proves Proposition 6, Theorem 1 and Theorem 2 of the written proof.
-/

namespace ToleranceOneLeray

open Finset UnexpectedParametersAcyclic

variable {V : Type*} [Fintype V] [DecidableEq V] {k : Type*} [Field k]

/-- The tolerance complex `T_t(K)`: the sets `σ` that contain a face `η` of `K` with
`|σ \ η| ≤ t`. -/
def tolerance (K : Set (Finset V)) (t : ℕ) : Set (Finset V) := {σ | ∃ η ∈ K, η ⊆ σ ∧ #(σ \ η) ≤ t}

omit [Fintype V] in
theorem down_tolerance {K : Set (Finset V)} (hK : Down K) (t : ℕ) : Down (tolerance K t) := by
  rintro σ ⟨η, hη, h1, h2⟩ ρ hρ
  refine ⟨η ∩ ρ, hK _ hη _ inter_subset_left, inter_subset_right, le_trans (card_le_card ?_) h2⟩
  intro x hx
  simp only [mem_sdiff, mem_inter, not_and] at hx ⊢
  exact ⟨hρ hx.1, fun h => hx.2 h hx.1⟩

omit [Fintype V] in
theorem subset_tolerance (K : Set (Finset V)) (t : ℕ) : K ⊆ tolerance K t := fun σ hσ =>
  ⟨σ, hσ, subset_rfl, by simp⟩

omit [Fintype V] in
theorem mem_tolerance_one {K : Set (Finset V)} (hK : Down K) {F : Finset V} :
    F ∈ tolerance K 1 ↔ F ∈ K ∨ ∃ y ∈ F, F.erase y ∈ K := by
  constructor
  · rintro ⟨η, hη, h1, h2⟩
    by_cases h3 : F ⊆ η
    · exact Or.inl (hK _ hη _ h3)
    · obtain ⟨y, hy, hyη⟩ := not_subset.mp h3
      refine Or.inr ⟨y, hy, hK _ hη _ fun x hx => ?_⟩
      obtain ⟨h4, h5⟩ := mem_erase.mp hx
      by_contra h6
      exact h4 (card_le_one.mp h2 x (mem_sdiff.mpr ⟨h5, h6⟩) y (mem_sdiff.mpr ⟨hy, hyη⟩))
  · rintro (h | ⟨y, hy, h⟩)
    · exact subset_tolerance K 1 h
    · exact ⟨_, h, erase_subset _ _, by rw [sdiff_erase_self hy]; simp⟩

omit [Fintype V] [DecidableEq V] in
theorem ordConnected_diff {P Q : Set (Finset V)} (hP : Down P) (hQ : Down Q) :
    (P \ Q).OrdConnected :=
  ⟨fun _ hF _ hH _ hG => ⟨hP _ hH.1 _ hG.2, fun h => hF.2 (hQ _ h _ hG.1)⟩⟩

/-- A convex family has nonzero homology at each minimal member. -/
theorem not_relExact_of_minimal {ε : V → Finset V → k} {A : Set (Finset V)} {F : Finset V}
    (hF : F ∈ A) (hmin : ∀ G ∈ A, G ⊆ F → G = F) : ¬ RelExact ε (res A F) #F := by
  intro h
  have hr : ∀ G ∈ res A F, G = F := fun G hG => hmin G hG.1 hG.2
  obtain ⟨g, hg, h1⟩ := h (Pi.single F 1) (fun G hG => by
    have : G = F := by by_contra h'; simp [h'] at hG
    subst this; exact ⟨⟨hF, subset_rfl⟩, rfl⟩) (fun G hG => by
      rw [hr G hG]
      refine boundary_eq_zero fun u hu => Pi.single_eq_of_ne (fun h' => hu ?_) _
      rw [← h']; exact mem_insert_self _ _)
  have h2 := h1 F ⟨hF, subset_rfl⟩
  rw [Pi.single_eq_same, boundary_eq_zero] at h2
  · exact zero_ne_one h2
  · intro u hu
    by_contra h'
    have := hr _ (hg _ h').1
    exact hu (by rw [← this]; exact mem_insert_self _ _)

omit [Fintype V] [DecidableEq V] in
theorem exists_minimal_member {A : Set (Finset V)} (hA : A.Nonempty) :
    ∃ F ∈ A, ∀ G ∈ A, G ⊆ F → G = F := by
  obtain ⟨F, hF, hmin⟩ := WellFounded.has_min (measure fun F : Finset V => #F).wf A hA
  exact ⟨F, hF, fun G hG hGF => eq_of_subset_of_card_le hGF (not_lt.mp (hmin G hG))⟩

/-- **Proposition 6.** Let `K` be `d`-Leray and `Y` a nonempty set with `r` points. If the family
`E_Y` is not empty, then `r ≤ d + 1` and its regularity is at most `r (d + 1 - r)`. -/
theorem proposition_six {ε : V → Finset V → k} (hε : Inc ε) {K : Set (Finset V)} (hK : Down K)
    {d : ℕ} (h : IsLeray k K d) {Y : Finset V} (hY : Y.Nonempty) (hE : (missing K Y).Nonempty) :
    #Y ≤ d + 1 ∧ RegLE ε (missing K Y) (#Y * (d + 1 - #Y)) := by
  have hreg := (isLeray_iff hε hK).mp h
  have hr : 0 < #Y := hY.card_pos
  have h1 : #Y ≤ d + 1 := by
    obtain ⟨F, hF, hmin⟩ := exists_minimal_member hE
    by_contra h2
    refine not_relExact_of_minimal (ε := ε) hF hmin (relExact_missing hε hK hreg hY F ?_)
    have : #Y * d < #Y * (#Y - 1) := Nat.mul_lt_mul_of_pos_left (by omega) hr
    omega
  refine ⟨h1, fun W s hs => relExact_missing hε hK hreg hY W ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, d + 1 = #Y + a := ⟨d + 1 - #Y, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, #Y = b + 1 := ⟨#Y - 1, by omega⟩
  have hd : d = b + a := by omega
  rw [ha, Nat.add_sub_cancel_left] at hs
  rw [hd, mul_add]
  have : #Y - 1 = b := by omega
  rw [this]; omega

/-- The complex `R` of Question 6.2: the sets `F` outside `T` such that `F ∪ (T \ v)` is a face
for every `v ∈ T`. -/
def linkIntersection (Λ : Set (Finset V)) (T : Finset V) : Set (Finset V) :=
  {F | Disjoint F T ∧ ∀ v ∈ T, F ∪ T.erase v ∈ Λ}

omit [Fintype V] in
theorem down_linkIntersection {Λ : Set (Finset V)} (hΛ : Down Λ) (T : Finset V) :
    Down (linkIntersection Λ T) := fun _ hF _ hG => ⟨hF.1.mono_left hG,
  fun v hv => hΛ _ (hF.2 v hv) _ (union_subset_union_left hG)⟩

omit [Fintype V] in
theorem missing_eq_linkIntersection {Λ : Set (Finset V)} (hΛ : Down Λ) {T : Finset V}
    (hT : T ∉ Λ) : missing Λ T = linkIntersection Λ T := by
  ext F
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun h' => hT (hΛ _ h' _ subset_union_right), h.2⟩⟩

/-- **Theorem 1**, the answer to Question 6.2 of Selvaraja. Let `Λ` be an `e`-Leray complex and
`T ∉ Λ` a set with `r ≥ 1` points. If the complex `R` is not void, then `r ≤ e + 1` and
`L(R) ≤ r (e + 1 - r)`. -/
theorem theorem_one {Λ : Set (Finset V)} (hΛ : Down Λ) {e : ℕ} (h : IsLeray k Λ e)
    {T : Finset V} (hT : 1 ≤ #T) (hTΛ : T ∉ Λ) (hR : (linkIntersection Λ T).Nonempty) :
    #T ≤ e + 1 ∧ lerayNumber k (linkIntersection Λ T) ≤ #T * (e + 1 - #T) := by
  let o : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have hε := inc_orderSign (K := k) o
  rw [← missing_eq_linkIntersection hΛ hTΛ] at hR
  obtain ⟨h1, h2⟩ := proposition_six hε hΛ h (card_pos.mp hT) hR
  rw [missing_eq_linkIntersection hΛ hTΛ] at h2
  exact ⟨h1, isLeray_iff_lerayNumber_le.mp
    ((isLeray_iff hε (down_linkIntersection hΛ T)).mpr h2)⟩

theorem mul_le_quarter (d r : ℕ) (hr : r ≤ d + 3) : r * (d + 3 - r) ≤ (d + 3) ^ 2 / 4 := by
  obtain ⟨a, ha⟩ : ∃ a, d + 3 = r + a := ⟨d + 3 - r, by omega⟩
  rw [ha, Nat.add_sub_cancel_left, Nat.le_div_iff_mul_le (by norm_num)]
  rcases le_total r a with h | h <;> obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h <;> nlinarith

/-- The regularity bound behind Theorem 2. -/
theorem regLE_tolerance_one {ε : V → Finset V → k} (hε : Inc ε) {K : Set (Finset V)}
    (hK : Down K) {d : ℕ} (h : IsLeray k K d) :
    RegLE ε (tolerance K 1) ((d + 3) ^ 2 / 4 - 1) := by
  have hreg := (isLeray_iff hε hK).mp h
  have h1 := mul_le_quarter d 1 (by omega)
  refine RegLE.extension hε (down_ordConnected (down_tolerance hK 1)) (subset_tolerance K 1)
    (down_downIn hK _) (hreg.mono (by omega)) fun W s hs => ?_
  let B : V → Set (Finset V) := fun y => {F | F ∉ K ∧ y ∈ F ∧ F.erase y ∈ K}
  have hU : tolerance K 1 \ K = {F | ∃ y ∈ (univ : Finset V), F ∈ B y} := by
    ext F
    constructor
    · rintro ⟨⟨η, hη, h2, h3⟩, h4⟩
      obtain ⟨y, hy⟩ : ∃ y, y ∈ F \ η := by
        by_contra h5
        push Not at h5
        have : F ⊆ η := fun x hx => by
          by_contra h6; exact h5 x (mem_sdiff.mpr ⟨hx, h6⟩)
        exact h4 (subset_antisymm this h2 ▸ hη)
      refine ⟨y, mem_univ _, h4, (mem_sdiff.mp hy).1, hK _ hη _ fun x hx => ?_⟩
      by_contra h5
      obtain ⟨h6, h7⟩ := mem_erase.mp hx
      exact h6 (card_le_one.mp h3 x (mem_sdiff.mpr ⟨h7, h5⟩) y hy)
    · rintro ⟨y, -, h2, h3, h4⟩
      refine ⟨⟨F.erase y, h4, erase_subset _ _, ?_⟩, h2⟩
      rw [sdiff_erase_self h3]; simp
  have hsub : ∀ y, B y ⊆ tolerance K 1 \ K := fun y F hF => hU ▸ ⟨y, mem_univ _, hF⟩
  rw [hU]
  refine relExact_biUnion hε (ordConnected_diff (down_tolerance hK 1) hK) W univ B
    ((d + 3) ^ 2 / 4) hsub (fun y F hF G hG hGF => ?_) (fun Y _ hY s hs => ?_) s (by omega)
  · have hy : y ∈ G := by
      by_contra h2
      exact hG.2 (hK _ hF.2.2 _ (subset_erase.mpr ⟨hGF, h2⟩))
    exact ⟨hG.2, hy, hK _ hF.2.2 _ (erase_subset_erase _ hGF)⟩
  · -- the intersections are shifts of the families `E_Y`
    have e : {F | ∀ y ∈ Y, F ∈ B y} = shift Y (missing K Y) := by
      ext F
      constructor
      · intro h2
        have h3 : Y ⊆ F := fun y hy => (h2 y hy).2.1
        obtain ⟨y₀, hy₀⟩ := hY
        refine ⟨h3, sdiff_disjoint, ?_, fun y hy => ?_⟩
        · rw [sdiff_union_of_subset h3]; exact (h2 y₀ hy₀).1
        · refine hK _ (h2 y hy).2.2 _ fun x hx => ?_
          rcases mem_union.mp hx with h4 | h4
          · obtain ⟨h5, h6⟩ := mem_sdiff.mp h4
            exact mem_erase.mpr ⟨fun e => h6 (e ▸ hy), h5⟩
          · exact mem_erase.mpr ⟨(mem_erase.mp h4).1, h3 (mem_erase.mp h4).2⟩
      · rintro ⟨h3, -, h4, h5⟩ y hy
        rw [sdiff_union_of_subset h3] at h4
        refine ⟨h4, h3 hy, hK _ (h5 y hy) _ fun x hx => ?_⟩
        obtain ⟨h6, h7⟩ := mem_erase.mp hx
        by_cases h8 : x ∈ Y
        · exact mem_union_right _ (mem_erase.mpr ⟨h6, h8⟩)
        · exact mem_union_left _ (mem_sdiff.mpr ⟨h7, h8⟩)
    rw [e]
    rcases (missing K Y).eq_empty_or_nonempty with h2 | h2
    · convert relExact_empty (ε := ε) s
      ext F; simp [res, shift, h2]
    · obtain ⟨h3, h4⟩ := proposition_six hε hK h hY h2
      refine h4.shift_points hε Y (fun F hF => hF.1.symm) W s ?_
      have h5 := mul_le_quarter d #Y (by omega)
      obtain ⟨a, ha⟩ : ∃ a, d + 1 = #Y + a := ⟨d + 1 - #Y, by omega⟩
      have h6 : d + 3 - #Y = a + 2 := by omega
      rw [h6, mul_add] at h5
      rw [ha, Nat.add_sub_cancel_left]
      omega

/-- **Theorem 2**, Conjecture 1.3 of Kim and Lew for tolerance one: if `K` is `d`-Leray over the
field `k`, then `L(T_1(K)) ≤ ⌊(d + 3)² / 4⌋ - 1`. -/
theorem theorem_two {K : Set (Finset V)} (hK : Down K) {d : ℕ} (h : IsLeray k K d) :
    lerayNumber k (tolerance K 1) ≤ (d + 3) ^ 2 / 4 - 1 := by
  let o : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have hε := inc_orderSign (K := k) o
  exact isLeray_iff_lerayNumber_le.mp
    ((isLeray_iff hε (down_tolerance hK 1)).mpr (regLE_tolerance_one hε hK h))

end ToleranceOneLeray

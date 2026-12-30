import Conjectures.ToleranceOneLeray.CollapseTwo
import Conjectures.ToleranceOneLeray.CollapseOne

/-!
# The bounds are attained

This module proves Theorem 3 of the written proof: the bounds of Theorem 1 and Theorem 2 are
attained. It also shows that the numbers in Theorems A and B are best possible.
-/

namespace ToleranceOneLeray

open Finset UnexpectedParametersAcyclic

section Lower

variable {V : Type*} [Fintype V] [DecidableEq V] {k : Type*} [Field k]

/-- The join of the boundaries of the simplices on the disjoint nonempty sets `P i`, `i ∈ T`, has
nonzero homology in its top dimension. -/
theorem not_isLeray_blocks {ι : Type*} [DecidableEq ι] {P : ι → Finset V} {T : Finset ι}
    (hne : ∀ i ∈ T, (P i).Nonempty) (hP : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (P i) (P j))
    {X : Set (Finset V)} (hX : ∀ F, F ∈ X ↔ F ⊆ T.biUnion P ∧ ∀ i ∈ T, ¬ P i ⊆ F) {m : ℕ}
    (hm : m < ∑ i ∈ T, (#(P i) - 1)) : ¬ IsLeray k X m := by
  classical
  intro h
  let o : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have hT : T.Nonempty := by
    by_contra h1
    rw [not_nonempty_iff_eq_empty.mp h1] at hm; simp at hm
  obtain ⟨i₀, hi₀⟩ := hT
  have hx₀ : ∃ x : ι → V, ∀ i ∈ T, x i ∈ P i :=
    ⟨fun i => if hi : i ∈ T then (hne i hi).choose else (hne i₀ hi₀).choose, fun i hi => by
      dsimp only
      rw [dite_eq_left hi]; exact (hne i hi).choose_spec⟩
  obtain ⟨x₀, hx₀⟩ := hx₀
  obtain ⟨ω, hω⟩ := exists_blockCycle (k := k) x₀ T hP
  obtain ⟨n, hn⟩ : ∃ n, ∑ i ∈ T, (#(P i) - 1) = n + 1 := ⟨_, (Nat.sub_add_cancel (by omega)).symm⟩
  obtain ⟨g, hg, h1⟩ := h univ n (by omega) o ω (fun F hF => by
    obtain ⟨x, hx, rfl⟩ := hω.supp F hF
    refine ⟨⟨(hX _).mpr ⟨omitted_subset P T x, fun i hi h2 => ?_⟩, subset_univ _⟩, ?_⟩
    · obtain ⟨j, hj, h3⟩ := mem_biUnion.mp (h2 (hx i hi))
      by_cases hij : i = j
      · subst hij; exact notMem_erase _ _ h3
      · exact disjoint_left.mp (hP i hi j hj hij) (hx i hi) (mem_of_mem_erase h3)
    · rw [card_omitted hP hx, hn]) hω.cycle
  have h2 : g = 0 := funext fun F => by
    by_contra h2
    obtain ⟨⟨h3, -⟩, h4⟩ := hg F h2
    obtain ⟨h5, h6⟩ := (hX F).mp h3
    have h7 : ∀ i ∈ T, ∃ y ∈ P i, y ∉ F := fun i hi => not_subset.mp (h6 i hi)
    let y : ι → V := fun i => if hi : i ∈ T then (h7 i hi).choose else x₀ i
    have hy : ∀ i ∈ T, y i ∈ P i ∧ y i ∉ F := fun i hi => by
      simp only [y, dite_eq_left hi]; exact (h7 i hi).choose_spec
    have h8 : F ⊆ omitted P T y := fun z hz => by
      obtain ⟨i, hi, h9⟩ := mem_biUnion.mp (h5 hz)
      exact mem_biUnion.mpr ⟨i, hi, mem_erase.mpr ⟨fun e => (hy i hi).2 (e ▸ hz), h9⟩⟩
    have := card_le_card h8
    rw [card_omitted hP fun i hi => (hy i hi).1] at this
    omega
  rw [h2, map_zero] at h1
  exact hω.ne_zero x₀ hx₀ (congrFun h1.symm _)

/-- The Leray number of the boundary of the full simplex. -/
theorem lerayNumber_proper [Nonempty V] :
    lerayNumber k {σ : Finset V | σ ≠ univ} = Fintype.card V - 1 := by
  refine le_antisymm (isLeray_iff_lerayNumber_le.mp fun W i hi o => ?_) ?_
  · refine exactAt_of_large fun F hF => ?_
    have := card_lt_card (ssubset_univ_iff.mpr hF.1)
    rw [card_univ] at this; omega
  · by_contra h
    push Not at h
    refine not_isLeray_blocks (k := k) (V := V) (P := fun _ : Unit => univ) (T := univ)
      (X := {σ : Finset V | σ ≠ univ}) (fun _ _ => univ_nonempty) (by simp) (fun F => ?_)
      (by simpa using h) (isLeray_lerayNumber _)
    simp [univ_subset_iff]

end Lower

section Example

variable {ι π : Type} [Fintype ι] [DecidableEq ι] [Fintype π] [DecidableEq π]

/-- The vertices of the example: `(y, none)` stands for the point `y ∈ Y`, and the points `(y, a)`
form the set `P_y`. -/
abbrev Pt (ι π : Type) : Type := ι × Option π

/-- The graph `Γ`: the set `Y` is a clique and every `y ∈ Y` is joined to all points of `P_y`. -/
def Edge (a b : Pt ι π) : Prop :=
  a ≠ b ∧ (a.2 = none ∧ b.2 = none ∨ a.1 = b.1 ∧ (a.2 = none ∨ b.2 = none))

/-- The complex `K` of the example: the sets whose complement contains an edge of `Γ`. -/
def exampleComplex (ι π : Type) : Set (Finset (Pt ι π)) :=
  {σ | ∃ a b, Edge a b ∧ a ∉ σ ∧ b ∉ σ}

/-- The set `Y`. -/
def apexes (ι π : Type) [Fintype ι] [DecidableEq ι] [DecidableEq π] : Finset (Pt ι π) :=
  univ.image fun y => (y, none)

/-- The set `P_y`. -/
def leaves (π : Type) [Fintype π] [DecidableEq π] (y : ι) : Finset (Pt ι π) :=
  univ.image fun a => (y, some a)

omit [Fintype π] in
theorem mem_apexes {x : Pt ι π} : x ∈ apexes ι π ↔ x.2 = none := by
  obtain ⟨y, a⟩ := x; simp [apexes, eq_comm]

omit [Fintype ι] in
theorem mem_leaves {x : Pt ι π} {y : ι} : x ∈ leaves π y ↔ x.1 = y ∧ x.2 ≠ none := by
  obtain ⟨z, a⟩ := x; cases a <;> simp [leaves, eq_comm]

omit [Fintype π] in
theorem card_apexes : #(apexes ι π) = Fintype.card ι := by
  rw [apexes, card_image_of_injective _ fun a b h => (Prod.mk.inj h).1, card_univ]

omit [Fintype ι] in
theorem card_leaves (y : ι) : #(leaves π y) = Fintype.card π := by
  rw [leaves, card_image_of_injective _ fun a b h => Option.some.inj (Prod.mk.inj h).2, card_univ]

omit [Fintype ι] [DecidableEq ι] [Fintype π] [DecidableEq π] in
theorem down_exampleComplex : Down (exampleComplex ι π) := by
  rintro F ⟨a, b, h1, h2, h3⟩ G hG
  exact ⟨a, b, h1, fun h => h2 (hG h), fun h => h3 (hG h)⟩

omit [Fintype ι] in
/-- A set that misses at most one point `y` of `Y` is a face if and only if it misses a point of
`P_y` as well. -/
theorem mem_exampleComplex_iff {σ : Finset (Pt ι π)} {y : ι}
    (h : ∀ z, z ≠ y → ((z, none) : Pt ι π) ∈ σ) :
    σ ∈ exampleComplex ι π ↔ (y, none) ∉ σ ∧ ¬ leaves π y ⊆ σ := by
  have h' : ∀ {a : Pt ι π}, a.2 = none → a ∉ σ → a = (y, none) := fun {a} h1 h2 => by
    obtain ⟨z, c⟩ := a
    obtain rfl : c = none := h1
    by_contra h3
    exact h2 (h z fun e => h3 (by rw [e]))
  constructor
  · rintro ⟨a, b, ⟨h1, h2⟩, ha, hb⟩
    rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3 | h3⟩
    · exact absurd ((h' h2 ha).trans (h' h3 hb).symm) h1
    · have e := h' h3 ha
      refine ⟨e ▸ ha, fun h4 => hb (h4 (mem_leaves.mpr ⟨?_, fun h5 => h1 (e.trans (h' h5 hb).symm)⟩))⟩
      rw [← h2, e]
    · have e := h' h3 hb
      refine ⟨e ▸ hb, fun h4 => ha (h4 (mem_leaves.mpr ⟨?_, fun h5 => h1 ((h' h5 ha).trans e.symm)⟩))⟩
      rw [h2, e]
  · rintro ⟨h1, h2⟩
    obtain ⟨b, hb, h3⟩ := not_subset.mp h2
    obtain ⟨h4, h5⟩ := mem_leaves.mp hb
    exact ⟨(y, none), b, ⟨fun e => h5 (e ▸ rfl), Or.inr ⟨h4.symm, Or.inl rfl⟩⟩, h1, h3⟩

omit [Fintype ι] [DecidableEq ι] [Fintype π] [DecidableEq π] in
/-- The subsets of `S` with at most `m` elements in `A` form an `m`-collapsible complex. -/
theorem isCollapsible_card_inter_le {V : Type*} [DecidableEq V] (S A : Finset V) (m : ℕ) :
    IsCollapsible m {F | F ⊆ S ∧ #(F ∩ A) ≤ m} := by
  induction m with
  | zero =>
    have e : {F | F ⊆ S ∧ #(F ∩ A) ≤ 0} = {F | F ⊆ S \ A} := by
      ext F
      simp only [Set.mem_ofPred_eq, Nat.le_zero, card_eq_zero, subset_sdiff,
        disjoint_iff_inter_eq_empty]
    rw [e]; exact collapses_simplex 0 _
  | succ m ih =>
    let L : Finset (Finset V) → Set (Finset V) :=
      fun T => {F | F ⊆ S ∧ #(F ∩ A) ≤ m + 1 ∧ F ∩ A ∉ T}
    have hstep := collapses_finset (e := m + 1) L ((S ∩ A).powersetCard (m + 1)) fun T _ α hα hαT => by
      obtain ⟨h1, h2⟩ := mem_powersetCard.mp hα
      have hαS := h1.trans inter_subset_left
      have hαA := h1.trans inter_subset_right
      have key : ∀ ρ, #(ρ ∩ A) ≤ m + 1 → α ⊆ ρ → α = ρ ∩ A := fun ρ h3 h4 =>
        eq_of_subset_of_card_le (subset_inter h4 hαA) (by omega)
      refine Relation.ReflTransGen.single ⟨α, α ∪ (S \ A), subset_union_left, h2.le, fun ρ => ?_, ?_⟩
      · constructor
        · rintro ⟨⟨h3, h4, h5⟩, h6⟩
          refine ⟨h6, fun x hx => ?_⟩
          by_cases h7 : x ∈ A
          · exact mem_union_left _ (key ρ h4 h6 ▸ mem_inter.mpr ⟨hx, h7⟩)
          · exact mem_union_right _ (mem_sdiff.mpr ⟨h3 hx, h7⟩)
        · rintro ⟨h3, h4⟩
          have h5 : ρ ∩ A = α := by
            refine subset_antisymm (fun x hx => ?_) (subset_inter h3 hαA)
            obtain ⟨h5, h6⟩ := mem_inter.mp hx
            exact (mem_union.mp (h4 h5)).resolve_right fun h7 => (mem_sdiff.mp h7).2 h6
          exact ⟨⟨h4.trans (union_subset hαS sdiff_subset), by rw [h5]; omega, h5 ▸ hαT⟩, h3⟩
      · ext F
        simp only [L, Set.mem_ofPred_eq, Set.mem_sdiff, mem_insert, not_or]
        constructor
        · rintro ⟨h3, h4, h5, h6⟩
          exact ⟨⟨h3, h4, h6⟩, fun h7 => h5 (key F h4 h7).symm⟩
        · rintro ⟨⟨h3, h4, h6⟩, h7⟩
          exact ⟨h3, h4, fun h5 => h7 (h5 ▸ inter_subset_left), h6⟩
    have e1 : L ∅ = {F | F ⊆ S ∧ #(F ∩ A) ≤ m + 1} := by ext F; simp [L]
    have e2 : L ((S ∩ A).powersetCard (m + 1)) = {F | F ⊆ S ∧ #(F ∩ A) ≤ m} := by
      ext F
      simp only [L, Set.mem_ofPred_eq, mem_powersetCard]
      refine and_congr_right fun h3 => ?_
      have : F ∩ A ⊆ S ∩ A := inter_subset_inter_right h3
      constructor
      · rintro ⟨h4, h5⟩
        have := not_and.mp h5 this
        omega
      · intro h4
        exact ⟨by omega, fun h5 => by omega⟩
    rw [e1, e2] at hstep
    exact hstep.trans (Collapses.mono (Nat.le_succ m) ih)

/-- The complex `K` of the example is `d`-collapsible for `d = r + p - 2`. -/
theorem isCollapsible_exampleComplex {d : ℕ} (hd : d + 2 = Fintype.card ι + Fintype.card π)
    (hπ : 0 < Fintype.card π) : IsCollapsible d (exampleComplex ι π) := by
  classical
  set Y := apexes ι π with hY
  have hYc : #Y = Fintype.card ι := card_apexes
  have hyY : ∀ y : ι, ((y, none) : Pt ι π) ∈ Y := fun y => mem_apexes.mpr rfl
  have hlY : ∀ y : ι, Disjoint (leaves π y) Y := fun y => disjoint_left.mpr fun x hx h1 =>
    (mem_leaves.mp hx).2 (mem_apexes.mp h1)
  have hout : ∀ (y : ι) (F : Finset (Pt ι π)), Y.erase (y, none) ⊆ F →
      ∀ z, z ≠ y → ((z, none) : Pt ι π) ∈ F := fun y F h z hz =>
    h (mem_erase.mpr ⟨fun e => hz (Prod.mk.inj e).1, hyY z⟩)
  let L : Finset ι → Set (Finset (Pt ι π)) :=
    fun T => {F | F ∈ exampleComplex ι π ∧ ∀ y ∈ T, F ∩ Y ≠ Y.erase (y, none)}
  have hstep := collapses_finset (e := d) L univ fun T _ y _ hyT => by
    let Q : Set (Finset (Pt ι π)) := {F | F ⊆ univ \ Y ∧ #(F ∩ leaves π y) ≤ Fintype.card π - 1}
    have hQ : ∀ F, Disjoint F Y → (F ∈ Q ↔ ¬ leaves π y ⊆ F) := fun F hF => by
      have h1 : F ⊆ univ \ Y := subset_sdiff.mpr ⟨subset_univ _, hF⟩
      have h2 : F ∈ Q ↔ #(F ∩ leaves π y) ≤ Fintype.card π - 1 := and_iff_right h1
      have h3 := card_leaves (π := π) y
      rw [h2, ← inter_eq_right]
      constructor
      · intro h4 h5
        rw [h5] at h4; omega
      · intro h4
        by_contra h5
        exact h4 (eq_of_subset_of_card_le inter_subset_right (by omega))
    have hQY : ∀ F ∈ Q, Disjoint F Y := fun F hF => (subset_sdiff.mp hF.1).2
    -- the members of `Q` give the faces that contain all points of `Y` but `y`
    have hin : ∀ ν ∈ Q, (Y.erase (y, none) ∪ ν) ∩ Y = Y.erase (y, none) := fun ν hν => by
      rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp (hQY ν hν), union_empty,
        inter_eq_left]
      exact erase_subset _ _
    have hl := (isCollapsible_card_inter_le (univ \ Y) (leaves π y) (Fintype.card π - 1)).lift
      (Y.erase (y, none)) (fun ν hν => (hQY ν hν).mono_right (erase_subset _ _)) (L T) (by
        intro ν hν _
        constructor
        · refine ⟨(mem_exampleComplex_iff (hout y _ subset_union_left)).mpr ⟨fun h1 => ?_,
            fun h1 => (hQ ν (hQY ν hν)).mp hν fun x hx => ?_⟩, fun z hz h1 => ?_⟩
          · have := hin ν hν ▸ mem_inter.mpr ⟨h1, hyY y⟩
            exact notMem_erase _ _ this
          · exact (mem_union.mp (h1 hx)).resolve_left fun h2 =>
              disjoint_left.mp (hlY y) hx (mem_of_mem_erase h2)
          · rw [hin ν hν] at h1
            have h2 : ((z, none) : Pt ι π) ∈ Y.erase (y, none) :=
              mem_erase.mpr ⟨fun e => hyT ((Prod.mk.inj e).1 ▸ hz), hyY z⟩
            exact notMem_erase _ _ (h1 ▸ h2)
        · rintro F ⟨hF, -⟩ hsub
          have h1 := subset_union_left.trans hsub
          obtain ⟨h2, h3⟩ := (mem_exampleComplex_iff (hout y F h1)).mp hF
          refine (hQ _ (disjoint_left.mpr fun x hx h4 => ?_)).mpr fun h4 => h3 (h4.trans sdiff_subset)
          obtain ⟨h5, h6⟩ := mem_sdiff.mp hx
          exact h6 (mem_erase.mpr ⟨fun e => h2 (e ▸ h5), h4⟩))
    have e : L (insert y T) = L T \ {F | Y.erase (y, none) ⊆ F ∧ F \ Y.erase (y, none) ∈ Q ∧
        F \ Y.erase (y, none) ∉ (∅ : Set (Finset (Pt ι π)))} := by
      ext F
      simp only [L, Set.mem_ofPred_eq, Set.mem_sdiff, mem_insert, forall_eq_or_imp,
        Set.mem_empty_iff_false, not_false_eq_true, and_true]
      have h1 : F ∈ exampleComplex ι π → (F ∩ Y = Y.erase (y, none) ↔
          Y.erase (y, none) ⊆ F ∧ F \ Y.erase (y, none) ∈ Q) := fun hF => by
        constructor
        · intro h1
          have h2 : Y.erase (y, none) ⊆ F := h1 ▸ inter_subset_left
          have h3 := ((mem_exampleComplex_iff (hout y F h2)).mp hF).2
          refine ⟨h2, (hQ _ (disjoint_left.mpr fun x hx h4 => ?_)).mpr fun h4 =>
            h3 (h4.trans sdiff_subset)⟩
          obtain ⟨h5, h6⟩ := mem_sdiff.mp hx
          exact h6 (h1 ▸ mem_inter.mpr ⟨h5, h4⟩)
        · rintro ⟨h2, h3⟩
          rw [← union_sdiff_of_subset h2]
          exact hin _ h3
      tauto
    rw [e]
    refine Collapses.mono ?_ hl
    have := Fintype.card_pos_iff.mpr ⟨y⟩
    rw [card_erase_of_mem (hyY y), hYc]
    omega
  have e1 : L ∅ = exampleComplex ι π := by ext F; simp [L]
  have e2 : IsCollapsible d (L univ) := by
    have h1 : ∀ F, F ∈ L univ ↔ #(F ∩ Y) + 2 ≤ #Y := fun F => by
      constructor
      · rintro ⟨hF, h1⟩
        by_contra h3
        have h4 : ¬ Y ⊆ F := fun h4 => by
          obtain ⟨a, b, ⟨-, h5⟩, ha, hb⟩ := hF
          rcases h5 with ⟨h5, -⟩ | ⟨-, h5 | h5⟩
          exacts [ha (h4 (mem_apexes.mpr h5)), ha (h4 (mem_apexes.mpr h5)),
            hb (h4 (mem_apexes.mpr h5))]
        obtain ⟨⟨y, c⟩, hy, hyF⟩ := not_subset.mp h4
        obtain rfl : c = none := mem_apexes.mp hy
        refine h1 y (mem_univ _) (eq_of_subset_of_card_le (fun x hx => ?_) ?_)
        · obtain ⟨h5, h6⟩ := mem_inter.mp hx
          exact mem_erase.mpr ⟨fun e => hyF (e ▸ h5), h6⟩
        · rw [card_erase_of_mem hy]; omega
      · intro h2
        have h3 := card_sdiff_add_card_inter Y F
        rw [inter_comm] at h3
        obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (show 1 < #(Y \ F) by omega)
        obtain ⟨ha1, ha2⟩ := mem_sdiff.mp ha
        obtain ⟨hb1, hb2⟩ := mem_sdiff.mp hb
        refine ⟨⟨a, b, ⟨hab, Or.inl ⟨mem_apexes.mp ha1, mem_apexes.mp hb1⟩⟩, ha2, hb2⟩,
          fun y _ h4 => ?_⟩
        rw [h4, card_erase_of_mem (hyY y)] at h2
        have := card_pos.mpr ⟨_, hyY y⟩
        omega
    by_cases h2 : 2 ≤ #Y
    · have e : L univ = {F | F ⊆ univ ∧ #(F ∩ Y) ≤ #Y - 2} := by
        ext F
        rw [h1, Set.mem_ofPred_eq, and_iff_right (subset_univ _)]
        omega
      rw [e]
      exact (isCollapsible_card_inter_le _ _ _).mono (by omega)
    · have e : L univ = ∅ := by
        ext F
        rw [h1]; simp only [Set.mem_empty_iff_false, iff_false]; omega
      rw [e]; exact Relation.ReflTransGen.refl
  rw [e1] at hstep
  exact hstep.trans e2

/-- The tolerance complex of the example is the boundary of the full simplex. -/
theorem tolerance_exampleComplex [Nonempty π] :
    tolerance (exampleComplex ι π) 1 = {σ | σ ≠ univ} := by
  have hu : ∀ x : Pt ι π, univ.erase x ∉ exampleComplex ι π := by
    rintro x ⟨a, b, ⟨h, -⟩, ha, hb⟩
    simp only [mem_erase, mem_univ, and_true, not_not] at ha hb
    exact h (ha.trans hb.symm)
  ext σ
  rw [mem_tolerance_one down_exampleComplex]
  constructor
  · rintro (h | ⟨y, -, h⟩) rfl
    · obtain ⟨a, b, -, ha, -⟩ := h
      exact ha (mem_univ _)
    · exact hu y h
  · intro h
    obtain ⟨x, hx⟩ : ∃ x, x ∉ σ := by
      by_contra h'; push Not at h'; exact h (eq_univ_iff_forall.mpr h')
    obtain ⟨x', hx'⟩ : ∃ x' : Pt ι π, Edge x x' := by
      obtain ⟨y, a⟩ := x
      cases a with
      | none => exact ⟨(y, some (Classical.arbitrary π)), by simp [Edge]⟩
      | some a => exact ⟨(y, none), by simp [Edge]⟩
    by_cases h2 : x' ∈ σ
    · exact Or.inr ⟨x', h2, x, x', hx', fun h3 => hx (mem_of_mem_erase h3), notMem_erase _ _⟩
    · exact Or.inl ⟨x, x', hx', hx, h2⟩

/-- **Theorem 3.** For `1 ≤ r ≤ d + 1` there is a complex `K` on `r (d + 3 - r)` points that is
`d`-collapsible, and so `d`-Leray over every field, for which `T_1(K)` is the boundary of the full
simplex, and a nonface `T` with `r` points for which the complex `R` of Theorem 1 has
`L(R) = r (d + 1 - r)`. -/
theorem theorem_three {d r : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d + 1) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (K : Set (Finset V)) (T : Finset V),
      Down K ∧ IsCollapsible d K ∧ Fintype.card V = r * (d + 3 - r) ∧ tolerance K 1 = {σ | σ ≠ univ} ∧
      #T = r ∧ T ∉ K ∧ ∀ (k : Type*) [Field k], IsLeray k K d ∧
        lerayNumber k (tolerance K 1) = r * (d + 3 - r) - 1 ∧
        (linkIntersection K T).Nonempty ∧
        lerayNumber k (linkIntersection K T) = r * (d + 1 - r) := by
  obtain ⟨p, hp⟩ : ∃ p, d + 1 = r + p := ⟨d + 1 - r, by omega⟩
  have hp3 : d + 3 - r = p + 2 := by omega
  have hp1 : d + 1 - r = p := by omega
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hcard : Fintype.card (Pt (Fin r) (Fin (p + 1))) = r * (d + 3 - r) := by
    simp [hp3]
  have hYr : #(apexes (Fin r) (Fin (p + 1))) = r := by simp [card_apexes]
  have hYK : apexes (Fin r) (Fin (p + 1)) ∉ exampleComplex (Fin r) (Fin (p + 1)) := by
    rintro ⟨a, b, ⟨-, h | ⟨-, h | h⟩⟩, ha, hb⟩
    exacts [ha (mem_apexes.mpr h.1), ha (mem_apexes.mpr h), hb (mem_apexes.mpr h)]
  have hR : ∀ F, F ∈ linkIntersection (exampleComplex (Fin r) (Fin (p + 1)))
      (apexes (Fin r) (Fin (p + 1))) ↔ F ⊆ (univ : Finset (Fin r)).biUnion (leaves (Fin (p + 1))) ∧
        ∀ y ∈ (univ : Finset (Fin r)), ¬ leaves (Fin (p + 1)) y ⊆ F := fun F => by
    have h1 : Disjoint F (apexes (Fin r) (Fin (p + 1))) ↔
        F ⊆ (univ : Finset (Fin r)).biUnion (leaves (Fin (p + 1))) := by
      simp only [disjoint_left, subset_iff, mem_biUnion, mem_univ, true_and, mem_leaves, mem_apexes,
        exists_eq_left']
    refine (and_congr_left fun h2 => h1).trans (and_congr_right fun h2 => ?_)
    have h3 := h1.mpr h2
    have h4 : ∀ y : Fin r, F ∪ (apexes (Fin r) (Fin (p + 1))).erase (y, none) ∈
        exampleComplex (Fin r) (Fin (p + 1)) ↔ ¬ leaves (Fin (p + 1)) y ⊆ F := fun y => by
      rw [mem_exampleComplex_iff (y := y) fun z hz => mem_union_right _
        (mem_erase.mpr ⟨fun e => hz (Prod.mk.inj e).1, mem_apexes.mpr rfl⟩)]
      have h5 : ((y, none) : Pt (Fin r) (Fin (p + 1))) ∉
          F ∪ (apexes (Fin r) (Fin (p + 1))).erase (y, none) := fun h => by
        rcases mem_union.mp h with h | h
        exacts [disjoint_left.mp h3 h (mem_apexes.mpr rfl), notMem_erase _ _ h]
      refine ⟨fun h h6 => h.2 (h6.trans subset_union_left), fun h => ⟨h5, fun h6 => h fun x hx => ?_⟩⟩
      exact (mem_union.mp (h6 hx)).resolve_right fun h7 =>
        (mem_leaves.mp hx).2 (mem_apexes.mp (mem_of_mem_erase h7))
    constructor
    · intro h y _
      exact (h4 y).mp (h (y, none) (mem_apexes.mpr rfl))
    · rintro h ⟨y, c⟩ hy
      obtain rfl : c = none := mem_apexes.mp hy
      exact (h4 y).mpr (h y (mem_univ _))
  have hne : (linkIntersection (exampleComplex (Fin r) (Fin (p + 1)))
      (apexes (Fin r) (Fin (p + 1)))).Nonempty :=
    ⟨∅, (hR ∅).mpr ⟨empty_subset _, fun y _ h => by
      have := card_le_card h
      rw [card_leaves] at this; simp at this⟩⟩
  have hC : IsCollapsible d (exampleComplex (Fin r) (Fin (p + 1))) :=
    isCollapsible_exampleComplex (by simp; omega) (by simp)
  refine ⟨Pt (Fin r) (Fin (p + 1)), inferInstance, inferInstance, exampleComplex _ _, apexes _ _,
    down_exampleComplex, hC, hcard, tolerance_exampleComplex, hYr, hYK, fun k _ => ?_⟩
  have hL : IsLeray k (exampleComplex (Fin r) (Fin (p + 1))) d := hC.isLeray down_exampleComplex
  refine ⟨hL, ?_, hne, le_antisymm ?_ ?_⟩
  · rw [tolerance_exampleComplex, lerayNumber_proper, hcard]
  · have := (theorem_one down_exampleComplex hL (by omega) hYK hne).2
    rwa [hYr] at this
  · by_contra h
    push Not at h
    refine not_isLeray_blocks (k := k) (P := leaves (Fin (p + 1))) (T := (univ : Finset (Fin r)))
      (fun y _ => ⟨(y, some 0), mem_leaves.mpr ⟨rfl, by simp⟩⟩) (fun i _ j _ hij =>
        disjoint_left.mpr fun x hx hx' => hij ((mem_leaves.mp hx).1.symm.trans (mem_leaves.mp hx').1))
      hR ?_ (isLeray_lerayNumber _)
    simpa [card_leaves, hp1] using h

/-- The bound of Theorem 2 is attained for every `d`, by a `d`-collapsible complex. -/
theorem theorem_two_sharp (d : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (K : Set (Finset V)), Down K ∧
      IsCollapsible d K ∧ ∀ (k : Type*) [Field k], IsLeray k K d ∧
        lerayNumber k (tolerance K 1) = (d + 3) ^ 2 / 4 - 1 := by
  obtain ⟨V, h1, h2, K, T, h3, h5, -, -, -, -, h4⟩ :=
    theorem_three (d := d) (r := (d + 3) / 2) (by omega) (by omega)
  refine ⟨V, h1, h2, K, h3, h5, fun k _ => ⟨(h4 k).1, ?_⟩⟩
  rw [(h4 k).2.1]
  congr 1
  obtain ⟨c, hc | hc⟩ : ∃ c, d + 3 = 2 * c ∨ d + 3 = 2 * c + 1 := ⟨(d + 3) / 2, by omega⟩
  · have e1 : (d + 3) / 2 = c := by omega
    have e2 : d + 3 - c = c := by omega
    rw [e1, e2, hc]
    exact (Nat.div_eq_of_eq_mul_right (by norm_num) (by ring)).symm
  · have e1 : (d + 3) / 2 = c := by omega
    have e2 : d + 3 - c = c + 1 := by omega
    rw [e1, e2, hc]
    refine (Nat.div_eq_of_lt_le ?_ ?_).symm <;> nlinarith

/-- The number in Theorem B is best possible. -/
theorem theorem_B_sharp : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (K : Set (Finset V)),
    Down K ∧ IsCollapsible 2 K ∧ ¬ IsCollapsible 4 (tolerance K 1) := by
  obtain ⟨V, h1, h2, K, h3, h4, h5⟩ := theorem_two_sharp 2
  refine ⟨V, h1, h2, K, h3, h4, fun h => ?_⟩
  have h6 := isLeray_iff_lerayNumber_le.mp (h.isLeray (k := ℚ) (down_tolerance h3 1))
  rw [(h5 ℚ).2] at h6
  norm_num at h6

/-- The number in Theorem A is best possible for every `t`. The example consists of two disjoint
simplices with `t + 1` vertices. -/
theorem theorem_A_sharp (t : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (K : Set (Finset V)),
      Down K ∧ IsCollapsible 1 K ∧ ¬ IsCollapsible (2 * t) (tolerance K t) := by
  let V := Bool × Fin (t + 1)
  let A : Bool → Finset V := fun b => univ.image fun i => (b, i)
  have hA : ∀ b (x : V), x ∈ A b ↔ x.1 = b := fun b x => by
    simp only [A, mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, h⟩ => h ▸ rfl, fun h => ⟨x.2, h ▸ rfl⟩⟩
  have hAc : ∀ b, #(A b) = t + 1 := fun b => by
    simp only [A]
    rw [card_image_of_injective _ fun i j h => (Prod.mk.inj h).2]; simp
  let S : Bool → Set (Finset V) := fun b => {F | F ⊆ A b}
  have hS : ∀ b, Down (S b) := fun b F hF G hG => hG.trans hF
  have hK : Down (S true ∪ S false) := fun F hF G hG =>
    hF.imp (fun h => hS _ F h G hG) fun h => hS _ F h G hG
  let o : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have hε := inc_orderSign (K := ℚ) o
  have hreg : RegLE (orderSign ℚ o) (S true ∪ S false) 1 := by
    intro W s hs
    have hd := down_res hK W
    rw [res_union] at hd ⊢
    refine RelExact.union hε (down_ordConnected hd) (down_downIn (down_res (hS _) W) _)
      (down_downIn (down_res (hS _) W) _) (regLE_simplex hε _ W s (by omega))
      (regLE_simplex hε _ W s (by omega)) fun j hj => ?_
    have e : S true ∩ S false = {F | F ⊆ A true ∩ A false} := by
      ext F; exact subset_inter_iff.symm
    rw [← res_inter, e]
    exact regLE_simplex hε _ W j (by omega)
  refine ⟨V, inferInstance, inferInstance, S true ∪ S false, hK,
    isCollapsible_one_of_regLE hε hK hreg, fun h => ?_⟩
  have hT : tolerance (S true ∪ S false) t = {σ | σ ≠ univ} := by
    ext F
    constructor
    · rintro ⟨η, hη, h1, h2⟩ rfl
      have h3 : ∃ b, η ⊆ A b := hη.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
      obtain ⟨b, hb⟩ := h3
      have h4 : A (!b) ⊆ univ \ η := fun x hx => mem_sdiff.mpr ⟨mem_univ _, fun h5 => by
        have h6 := (hA _ _).mp hx
        rw [(hA _ _).mp (hb h5)] at h6
        cases b <;> simp at h6⟩
      have := card_le_card h4
      rw [hAc] at this; omega
    · intro hF
      obtain ⟨x, hx⟩ : ∃ x, x ∉ F := by
        by_contra h'; push Not at h'; exact hF (eq_univ_iff_forall.mpr h')
      have h1 : F ∩ A (!x.1) ∈ S true ∪ S false := by
        cases x.1
        exacts [Or.inl inter_subset_right, Or.inr inter_subset_right]
      refine ⟨_, h1, inter_subset_left, ?_⟩
      have h2 : F \ (F ∩ A (!x.1)) ⊆ (A x.1).erase x := fun y hy => by
        rw [sdiff_inter_self_left, mem_sdiff, hA] at hy
        refine mem_erase.mpr ⟨fun e => hx (e ▸ hy.1), (hA _ _).mpr ?_⟩
        have h3 := hy.2
        revert h3
        cases x.1 <;> cases y.1 <;> simp
      refine (card_le_card h2).trans ?_
      rw [card_erase_of_mem ((hA _ _).mpr rfl), hAc]; omega
  have h1 := isLeray_iff_lerayNumber_le.mp (h.isLeray (k := ℚ) (down_tolerance hK t))
  rw [hT, lerayNumber_proper] at h1
  simp [V] at h1
  omega

end Example

end ToleranceOneLeray

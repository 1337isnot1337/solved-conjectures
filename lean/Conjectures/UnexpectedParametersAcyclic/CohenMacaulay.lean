import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import Conjectures.UnexpectedParametersAcyclic.Homology

/-!
# Cohen–Macaulay families of faces

Purity, the sign of the Euler characteristic, and stellar subdivisions.
-/

namespace UnexpectedParametersAcyclic

open Finset HollebenSkeletonQuestions

variable {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K] {ε : V → Finset V → K}

/-- The homology of the link of each face `σ` vanishes for the faces with `j < m - #σ` vertices. -/
def CMUpTo (ε : V → Finset V → K) (D : Set (Finset V)) (m : ℕ) : Prop :=
  ∀ σ ∈ D, ∀ j, j + #σ < m → ExactAt ε (lnk D σ) j

/-- The homology of the link of each face vanishes below the dimension of the link. -/
def CMFamily (ε : V → Finset V → K) (D : Set (Finset V)) : Prop :=
  ∀ σ ∈ D, ∀ j, (∃ τ ∈ lnk D σ, j < #τ) → ExactAt ε (lnk D σ) j

/-- The faces of a complex, with the empty face. -/
def faces (Δ : PreAbstractSimplicialComplex V) : Set (Finset V) := {s | IsFace Δ s}

omit [Fintype V] [DecidableEq V] in
theorem down_faces (Δ : PreAbstractSimplicialComplex V) : Down (faces Δ) :=
  fun _ hs _ hts => hs.mono hts

omit [Fintype V] in
theorem faces_link {Δ : PreAbstractSimplicialComplex V} {σ : Finset V} (hσ : IsFace Δ σ) :
    faces (link Δ σ) = lnk (faces Δ) σ := by
  ext τ
  rcases τ.eq_empty_or_nonempty with rfl | hτ
  · simpa [faces, lnk, IsFace] using hσ
  · have h1 : τ ∪ σ ≠ ∅ := (hτ.mono subset_union_left).ne_empty
    change (τ = ∅ ∨ τ.Nonempty ∧ Disjoint τ σ ∧ τ ∪ σ ∈ Δ) ↔
      Disjoint τ σ ∧ (τ ∪ σ = ∅ ∨ τ ∪ σ ∈ Δ)
    simp [hτ.ne_empty, hτ, h1]

theorem cohenMacaulay_iff (hε : Inc ε) (Δ : PreAbstractSimplicialComplex V) :
    CohenMacaulay K Δ ↔ CMFamily ε (faces Δ) := by
  refine forall₂_congr fun σ hσ => forall_congr' fun _ => ?_
  rw [homologyVanishes_iff _ _ hε, ← faces_link hσ]
  rfl

theorem acyclic_iff (hε : Inc ε) (Δ : PreAbstractSimplicialComplex V) :
    Acyclic K Δ ↔ ∀ j, ExactAt ε (faces Δ) j :=
  forall_congr' fun _ => homologyVanishes_iff _ _ hε

omit [Fintype V] in
theorem lnk_lnk {D : Set (Finset V)} {σ τ : Finset V} (h : Disjoint τ σ) :
    lnk (lnk D σ) τ = lnk D (τ ∪ σ) := by
  ext ρ
  simp only [lnk, Set.mem_ofPred_eq, disjoint_union_left, disjoint_union_right, union_assoc]
  tauto

omit [Fintype V] in
theorem empty_mem_lnk {D : Set (Finset V)} {σ : Finset V} (h : σ ∈ D) : ∅ ∈ lnk D σ :=
  ⟨disjoint_empty_left _, by simpa using h⟩

theorem CMFamily.link {D : Set (Finset V)} (h : CMFamily ε D) (σ : Finset V) :
    CMFamily ε (lnk D σ) := by
  intro τ hτ j hj
  rw [lnk_lnk hτ.1] at hj ⊢
  exact h _ hτ.2 j hj

/-! ### Purity -/

omit [DecidableEq V] in
theorem exists_facet {D : Set (Finset V)} {s : Finset V} (hs : s ∈ D) :
    ∃ F, Maximal (· ∈ D) F ∧ s ⊆ F := by
  obtain ⟨F, h1, h2⟩ := exists_maximal_ge_of_wellFoundedGT (· ∈ D) s hs
  exact ⟨F, h2, h1⟩

omit [Fintype V] in
theorem maximal_lnk {D : Set (Finset V)} {v : V} {F : Finset V} (hF : Maximal (· ∈ D) F)
    (hv : v ∈ F) : Maximal (· ∈ lnk D {v}) (F.erase v) := by
  refine ⟨mem_lnk_singleton.mpr ⟨notMem_erase v F, by rw [insert_erase hv]; exact hF.1⟩, ?_⟩
  intro G hG hle
  obtain ⟨h1, h2⟩ := mem_lnk_singleton.mp hG
  have h3 : F ⊆ insert v G := by rw [← insert_erase hv]; exact insert_subset_insert v hle
  intro x hx
  exact mem_erase.mpr ⟨fun e => h1 (e ▸ hx), hF.2 h2 h3 (mem_insert_of_mem hx)⟩

/-- A Cohen–Macaulay complex is pure. -/
theorem CMFamily.pure (hε : Inc ε) : ∀ (n : ℕ) (D : Set (Finset V)), Down D → CMFamily ε D →
    (∀ s ∈ D, #s ≤ n) → ∀ F G, Maximal (· ∈ D) F → Maximal (· ∈ D) G → #F = #G := by
  intro n
  induction n with
  | zero =>
    intro D _ _ hn F G hF hG
    have := hn F hF.1; have := hn G hG.1; omega
  | succ n ih =>
    intro D hD hcm hn F G hF hG
    have hloc : ∀ v F G, Maximal (· ∈ D) F → Maximal (· ∈ D) G → v ∈ F → v ∈ G → #F = #G := by
      intro v F G hF hG hvF hvG
      have h := ih (lnk D {v}) (hD.link _) (hcm.link _) (fun s hs => by
        obtain ⟨h1, h2⟩ := mem_lnk_singleton.mp hs
        have := hn _ h2
        rw [card_insert_of_notMem h1] at this
        omega) _ _ (maximal_lnk hF hvF) (maximal_lnk hG hvG)
      rw [card_erase_of_mem hvF, card_erase_of_mem hvG] at h
      have := card_pos.mpr ⟨v, hvF⟩; have := card_pos.mpr ⟨v, hvG⟩
      omega
    rcases F.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
    · rw [subset_empty.mp (hF.2 hG.1 (empty_subset _))]
    rcases G.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
    · rw [subset_empty.mp (hG.2 hF.1 (empty_subset _))]
    by_cases h2 : ∃ τ ∈ D, 1 < #τ
    · obtain ⟨τ, hτ, hc⟩ := h2
      have hex : ExactAt ε D 1 := by
        have h0 : ∅ ∈ D := hD _ hτ _ (empty_subset _)
        have he : lnk D ∅ = D := by ext; simp [lnk]
        have := hcm ∅ h0 1 ⟨τ, by rwa [he], hc⟩
        rwa [he] at this
      classical
      let S : Finset V := univ.filter fun v => ∀ H, Maximal (· ∈ D) H → v ∈ H → #H = #F
      have hwS : w ∈ S := hex.connected hε (S := S) (r := r) (fun u hu v huv => by
          obtain ⟨H, hH, hle⟩ := exists_facet huv
          refine mem_filter.mpr ⟨mem_univ _, fun H' hH' hv => ?_⟩
          rw [← (mem_filter.mp hu).2 H hH (hle (by simp))]
          exact hloc v _ _ hH' hH hv (hle (by simp)))
        (mem_filter.mpr ⟨mem_univ _, fun H hH hv => hloc r _ _ hH hF hv hr⟩)
        (hD _ hF.1 _ (singleton_subset_iff.mpr hr)) (hD _ hG.1 _ (singleton_subset_iff.mpr hw))
      exact ((mem_filter.mp hwS).2 G hG hw).symm
    · push Not at h2
      have := h2 F hF.1; have := h2 G hG.1
      have := card_pos.mpr ⟨r, hr⟩; have := card_pos.mpr ⟨w, hw⟩
      omega

theorem CMFamily.cmUpTo (hε : Inc ε) {D : Set (Finset V)} {m : ℕ} (hD : Down D)
    (h : CMFamily ε D) (hm : ∃ F ∈ D, m ≤ #F) : CMUpTo ε D m := by
  intro σ hσ j hj
  obtain ⟨F, hF, hmF⟩ := hm
  obtain ⟨F', hF', hle⟩ := exists_facet hF
  obtain ⟨G, hG, hσG⟩ := exists_facet hσ
  have h1 := h.pure hε _ D hD (fun s _ => card_le_univ s) _ _ hF' hG
  have := card_le_card hle
  refine h σ hσ j ⟨G \ σ, ⟨sdiff_disjoint, by rw [sdiff_union_of_subset hσG]; exact hG.1⟩, ?_⟩
  rw [card_sdiff_of_subset hσG]
  omega

omit [Fintype V] in
theorem CMUpTo.cmFamily [Fintype V] {D : Set (Finset V)} {m : ℕ} (h : CMUpTo ε D m)
    (hm : ∀ s ∈ D, #s ≤ m) : CMFamily ε D := by
  rintro σ hσ j ⟨τ, hτ, hj⟩
  refine h σ hσ j ?_
  have := hm _ hτ.2
  rw [card_union_of_disjoint hτ.1] at this
  omega

/-! ### The Euler characteristic -/

/-- The chains on the faces with `j` vertices. -/
def chains (K : Type*) [Field K] (D : Set (Finset V)) (j : ℕ) : Submodule K (Finset V → K) where
  carrier := {f | IsChainOn D j f}
  zero_mem' := fun s hs => absurd rfl hs
  add_mem' hf hg := hf.add hg
  smul_mem' c f hf := fun s hs => hf s fun h => hs (by simp [h])

omit [DecidableEq V] in
theorem finrank_chains (D : Set (Finset V)) (j : ℕ) :
    Module.finrank K (chains K D j) = {s | s ∈ D ∧ #s = j}.ncard := by
  classical
  let e : chains K D j ≃ₗ[K] ({s : Finset V // s ∈ D ∧ #s = j} → K) :=
    { toFun f s := f.1 s.1
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      invFun g := ⟨fun s => if h : s ∈ D ∧ #s = j then g ⟨s, h⟩ else 0, fun s hs => by
        by_contra h
        exact hs (dite_eq_right h)⟩
      left_inv f := by
        apply Subtype.ext
        funext s
        by_cases h : s ∈ D ∧ #s = j
        · simp [h]
        · have : f.1 s = 0 := by_contra fun h' => h (f.2 s h')
          simp [h, this]
      right_inv g := by
        funext s
        exact dite_eq_left s.2 }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card]
  rfl

theorem boundary_mem_chains {D : Set (Finset V)} (hD : Down D) {j : ℕ} {f : Finset V → K}
    (hf : IsChainOn D (j + 1) f) : IsChainOn D j (boundary ε f) := fun s hs => by
  rw [boundary_apply] at hs
  obtain ⟨v, hv, h⟩ := exists_ne_zero_of_sum_ne_zero hs
  obtain ⟨h1, h2⟩ := hf _ (right_ne_zero_of_mul h)
  rw [card_insert_of_notMem (by simpa using hv)] at h2
  exact ⟨hD _ h1 _ (subset_insert _ _), by omega⟩

/-- The alternating number of faces, where the empty face counts as `1`. -/
noncomputable def euler (D : Set (Finset V)) : ℤ := by
  classical exact ∑ s with s ∈ D, (-1) ^ #s

omit [DecidableEq V] in
theorem euler_eq (D : Set (Finset V)) {m : ℕ} (hm : ∀ s ∈ D, #s ≤ m) :
    euler D = ∑ j ∈ range (m + 1), (-1) ^ j * ({s | s ∈ D ∧ #s = j}.ncard : ℤ) := by
  classical
  rw [euler, ← sum_fiberwise_of_maps_to (t := range (m + 1)) (g := card)]
  · refine sum_congr rfl fun j _ => ?_
    rw [sum_congr rfl (g := fun _ => (-1) ^ j) fun s hs => by rw [(mem_filter.mp hs).2],
      sum_const, nsmul_eq_mul, mul_comm, filter_filter, Set.ncard_eq_toFinset_card']
    simp
  · intro s hs
    simpa [Nat.lt_succ_iff] using hm s (by simpa using hs)

/-- If the homology vanishes below the top, then the Euler characteristic has the sign of the
top. -/
theorem exists_euler_eq (hε : Inc ε) {D : Set (Finset V)} (hD : Down D) {m : ℕ}
    (hm : ∀ s ∈ D, #s ≤ m) (h : ∀ j < m, ExactAt ε D j) :
    ∃ r : ℕ, euler D = (-1) ^ m * r ∧ (ExactAt ε D m → r = 0) := by
  let Z : ℕ → Submodule K (Finset V → K) := fun j => chains K D j ⊓ (boundary ε).ker
  have hZ : ∀ j, ExactAt ε D j → (chains K D (j + 1)).map (boundary ε) = Z j := fun j hj => by
    ext f
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨boundary_mem_chains hD hg, boundary_boundary hε g⟩
    · rintro ⟨hf, h0⟩
      exact hj f hf h0
  have hc0 : Module.finrank K (chains K D 0) = Module.finrank K (Z 0) := by
    refine congrArg (fun p : Submodule K (Finset V → K) => Module.finrank K p) ?_
    refine (inf_eq_left.mpr fun f hf => ?_).symm
    change boundary ε f = 0
    funext s
    rw [boundary_apply]
    refine sum_eq_zero fun u _ => ?_
    by_contra h
    exact insert_ne_empty u s (card_eq_zero.mp (hf _ (right_ne_zero_of_mul h)).2)
  have hc : ∀ j, ExactAt ε D j → Module.finrank K (chains K D (j + 1)) =
      Module.finrank K (Z (j + 1)) + Module.finrank K (Z j) := fun j hj => by
    rw [← hZ j hj, add_comm (Module.finrank K (Z (j + 1)))]
    have := LinearMap.finrank_range_add_finrank_ker ((boundary ε).domRestrict (chains K D (j + 1)))
    rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at this
    rw [← this]
    congr 1
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]
  refine ⟨Module.finrank K (Z m), ?_, fun hj => ?_⟩
  · have key : ∀ n ≤ m, ∑ j ∈ range (n + 1), (-1 : ℤ) ^ j * ({s | s ∈ D ∧ #s = j}.ncard : ℤ) =
        (-1) ^ n * Module.finrank K (Z n) := by
      intro n
      induction n with
      | zero => intro _; simp [← hc0, ← finrank_chains (K := K)]
      | succ n ih =>
        intro hn
        rw [sum_range_succ, ih (by omega), ← finrank_chains (K := K), hc n (h n (by omega))]
        push_cast
        ring
    rw [euler_eq D hm, key m le_rfl]
  · rw [← hZ m hj, Submodule.finrank_eq_zero, eq_bot_iff]
    rintro _ ⟨f, hf, rfl⟩
    have : f = 0 := by
      funext s
      by_contra h'
      obtain ⟨h1, h2⟩ := hf s h'
      have := hm s h1
      omega
    simp [this]

end UnexpectedParametersAcyclic

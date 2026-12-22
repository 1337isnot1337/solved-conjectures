import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Simple quotients and separation by conjugates

Keeping a coordinate precisely when its kernel cuts down the intersection preserves
the joint kernel. Separate lifts commute modulo that intersection.
-/

namespace PermExpanders

open Subgroup

private theorem infimum_cons {ι α : Type*} [CompleteLattice α] (f : ι → α)
    (x : ι) (xs : List ι) :
    (⨅ i ∈ x :: xs, f i) = f x ⊓ ⨅ i ∈ xs, f i := by
  apply le_antisymm
  · exact le_inf (biInf_le _ List.mem_cons_self)
      (le_iInf fun i => le_iInf fun hi => biInf_le _ (List.mem_cons_of_mem _ hi))
  · refine le_iInf fun i => le_iInf fun hi => ?_
    rcases List.mem_cons.mp hi with rfl | hi
    · exact inf_le_left
    · exact inf_le_right.trans (biInf_le _ hi)

section IndependentCoordinates

variable {V : Type*} [Group V]

/-- State of the greedy coordinate-selection scan (`synchronization.md`). -/
structure ScanState {ι : Type*} (S : ι → Type*) [∀ i, Group (S i)]
    (φ : ∀ i, V →* S i) where
  kept : List ι
  kerMeet : Subgroup V
  hNormal : kerMeet.Normal
  hKerEq : kerMeet = ⨅ i ∈ kept, (φ i).ker
  hSurj : ∀ (y : ∀ i, S i), ∃ v : V, ∀ i ∈ kept, φ i v = y i

/-- Initial empty scan state: `kept = []`, `kerMeet = ⊤`. -/
def ScanState.init {ι : Type*} (S : ι → Type*) [∀ i, Group (S i)]
    (φ : ∀ i, V →* S i) : ScanState S φ where
  kept := []
  kerMeet := ⊤
  hNormal := inferInstance
  hKerEq := by simp
  hSurj := fun _ => ⟨1, fun _ h => by simp at h⟩

/-- One step of the greedy coordinate scan on a surjective map `φ i : V →* S i`
onto a simple group `S i`. -/
noncomputable def ScanState.step {ι : Type*} [DecidableEq ι]
    (S : ι → Type*) [∀ i, Group (S i)] [∀ i, IsSimpleGroup (S i)]
    (φ : ∀ i, V →* S i) (hφ : ∀ i, Function.Surjective (φ i))
    (st : ScanState S φ) (i : ι) : ScanState S φ := by
  classical
  by_cases hsub : st.kerMeet ≤ (φ i).ker
  · exact st
  · refine
      { kept := i :: st.kept
        kerMeet := st.kerMeet ⊓ (φ i).ker
        hNormal := by
          have : st.kerMeet.Normal := st.hNormal
          infer_instance
        hKerEq := by
          rw [st.hKerEq, infimum_cons, inf_comm]
        hSurj := fun y => ?_ }
    have hmap_norm : (st.kerMeet.map (φ i)).Normal :=
      st.hNormal.map (φ i) (hφ i)
    -- Since st.kerMeet is not contained in ker (φ i), its image is nontrivial.
    have hmap_ne_bot : st.kerMeet.map (φ i) ≠ ⊥ := by
      intro hbot
      apply hsub
      intro x hx
      rw [MonoidHom.mem_ker]
      have hmem : φ i x ∈ (⊥ : Subgroup (S i)) := hbot ▸ ⟨x, hx, rfl⟩
      exact Subgroup.mem_bot.mp hmem
    -- By simplicity of S i, st.kerMeet maps onto S i.
    have hmap_top : st.kerMeet.map (φ i) = ⊤ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal (st.kerMeet.map (φ i))).resolve_left hmap_ne_bot
    -- Match earlier coordinates with v₀, then correct coordinate i with b ∈ st.kerMeet.
    obtain ⟨v₀, hv₀⟩ := st.hSurj y
    have hmem_top : (φ i v₀)⁻¹ * y i ∈ st.kerMeet.map (φ i) := by
      rw [hmap_top]; trivial
    rcases hmem_top with ⟨b, hb_mem, hb_eq⟩
    refine ⟨v₀ * b, fun j hj => ?_⟩
    rw [List.mem_cons] at hj
    rcases hj with rfl | hj_old
    · rw [map_mul, hb_eq, mul_inv_cancel_left]
    · have hb_ker : b ∈ (φ j).ker := by
        rw [st.hKerEq] at hb_mem
        exact (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hb_mem j) hj_old)
      rw [map_mul, MonoidHom.mem_ker.mp hb_ker, mul_one, hv₀ j hj_old]

/-- Greedy scan over a full list `L` of simple quotients (`synchronization.md`):
selects indices `kept ⊆ L` whose joint projection is surjective and whose kernel
intersection equals the intersection of all kernels in `L`. -/
theorem greedy_independent_coordinates {ι : Type*} [DecidableEq ι]
    (S : ι → Type*) [∀ i, Group (S i)] [∀ i, IsSimpleGroup (S i)]
    (φ : ∀ i, V →* S i) (hφ : ∀ i, Function.Surjective (φ i)) (L : List ι) :
    ∃ kept : List ι,
      (∀ i ∈ kept, i ∈ L) ∧
      (⨅ i ∈ kept, (φ i).ker) = (⨅ i ∈ L, (φ i).ker) ∧
      (∀ y : ∀ i, S i, ∃ v : V, ∀ i ∈ kept, φ i v = y i) := by
  -- Prove by induction on L maintaining the invariant that every processed i has kerMeet ≤ ker (φ i).
  suffices h : ∀ (st : ScanState S φ) (M : List ι),
      ∃ st' : ScanState S φ,
        (∀ i ∈ st'.kept, i ∈ st.kept ∨ i ∈ M) ∧
        st'.kerMeet ≤ st.kerMeet ∧
        (∀ i ∈ M, st'.kerMeet ≤ (φ i).ker) ∧
        (st.kerMeet ⊓ ⨅ i ∈ M, (φ i).ker) ≤ st'.kerMeet by
    obtain ⟨st', hsub, _, hleM, hge⟩ := h (ScanState.init S φ) L
    refine ⟨st'.kept, fun i hi => (hsub i hi).resolve_left (by simp [ScanState.init]), ?_, st'.hSurj⟩
    apply le_antisymm
    · rw [← st'.hKerEq]
      exact le_iInf fun i => le_iInf fun hi => hleM i hi
    · rw [← st'.hKerEq]
      have hinit : (ScanState.init S φ).kerMeet = ⊤ := rfl
      rw [hinit, top_inf_eq] at hge
      exact hge
  intro st M
  induction M generalizing st with
  | nil =>
    exact ⟨st, fun _ h => Or.inl h, le_rfl, fun _ h => by simp at h, by simp⟩
  | cons a tl ih =>
    let st₁ := st.step S φ hφ a
    have hst₁_sub : ∀ i ∈ st₁.kept, i = a ∨ i ∈ st.kept := by
      intro i hi
      dsimp only [st₁, ScanState.step] at hi
      split_ifs at hi with hsub
      · exact Or.inr hi
      · exact List.mem_cons.mp hi
    have hst₁_le : st₁.kerMeet ≤ st.kerMeet := by
      dsimp only [st₁, ScanState.step]
      split_ifs
      · exact le_rfl
      · exact inf_le_left
    have hst₁_a : st₁.kerMeet ≤ (φ a).ker := by
      dsimp only [st₁, ScanState.step]
      split_ifs with hsub
      · exact hsub
      · exact inf_le_right
    have hst₁_ge : st.kerMeet ⊓ (φ a).ker ≤ st₁.kerMeet := by
      dsimp only [st₁, ScanState.step]
      split_ifs with hsub
      · exact inf_le_left
      · exact le_rfl
    obtain ⟨st', hsub', hle', hle_tl, hge'⟩ := ih st₁
    refine ⟨st', ?_, hle'.trans hst₁_le, ?_, ?_⟩
    · intro i hi
      rcases hsub' i hi with h1 | h2
      · rcases hst₁_sub i h1 with rfl | h0
        · exact Or.inr List.mem_cons_self
        · exact Or.inl h0
      · exact Or.inr (List.mem_cons_of_mem _ h2)
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | htl
      · exact hle'.trans hst₁_a
      · exact hle_tl i htl
    · refine (le_trans ?_ hge')
      rw [infimum_cons]
      rw [← inf_assoc]
      exact inf_le_inf_right _ hst₁_ge

variable {ι : Type*} {S : ι → Type*} [∀ i, Group (S i)]

/-- The projection indexed by retained coordinates. Repeated indices are counted once. -/
def joint (φ : ∀ i, V →* S i) (K : List ι) :
    V →* (∀ i : {j // j ∈ K}, S i.val) where
  toFun v i := φ i.val v
  map_one' := by funext i; exact map_one (φ i.val)
  map_mul' x y := by funext i; exact map_mul (φ i.val) x y

theorem joint_kernel (φ : ∀ i, V →* S i) (K : List ι) :
    (joint φ K).ker = ⨅ i ∈ K, (φ i).ker := by
  ext x
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    exact Subgroup.mem_iInf.mpr fun i => Subgroup.mem_iInf.mpr fun hi =>
      MonoidHom.mem_ker.mpr (congrFun h ⟨i, hi⟩)
  · intro h
    funext i
    exact MonoidHom.mem_ker.mp (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp h i.val) i.property)

/-- After selection the full image is a direct product with the original joint kernel. -/
theorem simple_quotient_product [∀ i, IsSimpleGroup (S i)]
    (φ : ∀ i, V →* S i) (hφ : ∀ i, Function.Surjective (φ i)) (L : List ι) :
    ∃ K : List ι, (∀ i ∈ K, i ∈ L) ∧ (joint φ K).ker = (joint φ L).ker ∧
      Function.Surjective (joint φ K) ∧
      Nonempty ((V ⧸ (joint φ L).ker) ≃* (∀ i : {j // j ∈ K}, S i.val)) := by
  classical
  obtain ⟨K, hsub, hker, hsurj⟩ := greedy_independent_coordinates S φ hφ L
  have he : (joint φ K).ker = (joint φ L).ker := by rw [joint_kernel, hker, joint_kernel]
  have hon : Function.Surjective (joint φ K) := by
    intro y
    obtain ⟨v, hv⟩ := hsurj (fun i => if h : i ∈ K then y ⟨i, h⟩ else 1)
    refine ⟨v, ?_⟩
    funext i
    exact (hv i.val i.property).trans (dite_eq_left i.property)
  refine ⟨K, hsub, he, hon, ?_⟩
  exact ⟨(QuotientGroup.quotientMulEquivOfEq he.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ hon)⟩

/-- Lift any coordinate while killing all other retained coordinates. -/
theorem single_coordinate_lift (φ : ∀ i, V →* S i) {K : List ι}
    (hon : Function.Surjective (joint φ K)) (i : ι) (hi : i ∈ K) (v : S i) :
    ∃ u : V, φ i u = v ∧ ∀ j ∈ K, j ≠ i → φ j u = 1 := by
  classical
  obtain ⟨u, hu⟩ := hon (fun j => if h : i = j.val then h ▸ v else 1)
  refine ⟨u, ?_, ?_⟩
  · simpa [joint] using congrFun hu ⟨i, hi⟩
  · intro j hj hji
    simpa [joint, Ne.symm hji] using congrFun hu ⟨j, hj⟩

/-- Elements lifted at different coordinates commute modulo the joint kernel. -/
theorem independent_lifts_commute (φ : ∀ i, V →* S i) {K : List ι} {i j : ι}
    (hij : i ≠ j) {a b : V} (ha : ∀ k ∈ K, k ≠ i → φ k a = 1)
    (hb : ∀ k ∈ K, k ≠ j → φ k b = 1) :
    a * b * (b * a)⁻¹ ∈ (joint φ K).ker := by
  rw [joint_kernel]
  refine Subgroup.mem_iInf.mpr fun k => Subgroup.mem_iInf.mpr fun hk => ?_
  rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul]
  by_cases he : k = i
  · subst k
    simp [hb i hk hij]
  · simp [ha k hk he]

end IndependentCoordinates

section ChiefConjugateSeparation

private theorem log_card_drop {P : Type*} [Group P] [Fintype P]
    {A F : Subgroup P} [Fintype A] [Fintype F] (hlt : A < F) :
    Nat.log 2 (Fintype.card A) + 1 ≤ Nat.log 2 (Fintype.card F) := by
  have hdvd : Fintype.card A ∣ Fintype.card F := by
    simpa only [Nat.card_eq_fintype_card] using Subgroup.card_dvd_of_le hlt.le
  have hlt_card : Fintype.card A < Fintype.card F := by
    simpa only [Nat.card_eq_fintype_card] using Subgroup.card_lt_of_lt hlt
  have hhalf : Fintype.card A * 2 ≤ Fintype.card F := by
    rcases hdvd with ⟨q, hq⟩
    have hq_ge : 2 ≤ q := by
      rcases q with _ | _ | q
      · simp at hq
      · simp at hq
        omega
      · omega
    exact (Nat.mul_le_mul_left _ hq_ge).trans_eq hq.symm
  rw [← Nat.log_mul_base (by norm_num) Fintype.card_pos.ne']
  exact Nat.log_mono_right hhalf

/-- At most ⌊log₂ |F|⌋ conjugates of a proper subgroup of a minimal normal subgroup
have trivial intersection. Each step, including the first, at least halves the order. -/
theorem minimal_normal_conjugate_separation {P : Type*} [Group P] [Fintype P]
    (F : Subgroup P) [F.Normal]
    (hF_min : ∀ N : Subgroup P, N.Normal → N ≤ F → N = ⊥ ∨ N = F)
    (A : Subgroup P) (hAF : A < F) :
    ∃ gs : List P,
      gs.length ≤ Nat.log 2 (Nat.card F) ∧
      (⨅ g ∈ gs, A.map (MulAut.conj g).toMonoidHom) = ⊥ := by
  classical
  rw [Nat.card_eq_fintype_card]
  -- Induction on the cardinality of the current intersection B ≤ F.
  suffices h : ∀ (n : ℕ) (gs : List P) (B : Subgroup P),
      B = (⨅ g ∈ gs, A.map (MulAut.conj g).toMonoidHom) →
      B ≤ F →
      B ≠ F →
      Fintype.card B ≤ n →
      ∃ gs' : List P,
        gs'.length ≤ gs.length + Nat.log 2 (Fintype.card B) ∧
        (⨅ g ∈ gs', A.map (MulAut.conj g).toMonoidHom) = ⊥ by
    have hA_ne_F : A ≠ F := hAF.ne
    have hA_le_F : A ≤ F := hAF.le
    have hbase : A = ⨅ g ∈ [1], A.map (MulAut.conj g).toMonoidHom := by
      rw [infimum_cons]
      have h1 : A.map (MulAut.conj (1 : P)).toMonoidHom = A := by
        ext a
        rw [Subgroup.mem_map]
        change (∃ b ∈ A, (1 : P) * b * 1⁻¹ = a) ↔ a ∈ A
        simp
      rw [h1]
      simp
    obtain ⟨gs', hlen, hbot⟩ := h (Fintype.card A) [1] A hbase hA_le_F hA_ne_F le_rfl
    have hlog_le := log_card_drop hAF
    refine ⟨gs', ?_, hbot⟩
    simp only [List.length_singleton] at hlen
    omega
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro gs B hBeq hBF hBneF hBcard
    by_cases hBbot : B = ⊥
    · exact ⟨gs, Nat.le_add_right _ _, hBeq ▸ hBbot⟩
    · -- B is nontrivial and strictly smaller than F, so B cannot be normal in P.
      have hB_not_norm : ¬ B.Normal := by
        intro hnorm
        rcases hF_min B hnorm hBF with rfl | rfl
        · exact hBbot rfl
        · exact hBneF rfl
      -- Therefore ∃ x ∈ P, ∃ b ∈ B, x * b * x⁻¹ ∉ B (equivalently B is not contained in B^{x⁻¹}).
      have hex : ∃ g ∈ gs, ∃ x : P, ¬ B ≤ (A.map (MulAut.conj (x * g)).toMonoidHom) := by
        by_contra hall
        push Not at hall
        apply hB_not_norm
        refine ⟨fun b hb x => ?_⟩
        rw [hBeq]
        refine Subgroup.mem_iInf.mpr fun g => Subgroup.mem_iInf.mpr fun hg => ?_
        -- We know B ≤ A^{x⁻¹ * g}, so x * b * x⁻¹ ∈ A^g.
        have hmem := hall g hg x⁻¹ hb
        rcases hmem with ⟨a, haA, haeq⟩
        refine ⟨a, haA, ?_⟩
        change g * a * g⁻¹ = x * b * x⁻¹
        have hval : x⁻¹ * g * a * (x⁻¹ * g)⁻¹ = b := haeq
        calc
          g * a * g⁻¹ = x * (x⁻¹ * g * a * (x⁻¹ * g)⁻¹) * x⁻¹ := by group
          _ = x * b * x⁻¹ := by rw [hval]
      rcases hex with ⟨g, _, x, hnotle⟩
      let B' : Subgroup P := B ⊓ A.map (MulAut.conj (x * g)).toMonoidHom
      have hB'_strict : B' < B := lt_of_le_of_ne inf_le_left fun heq => hnotle (heq ▸ inf_le_right)
      have hlt_card : Fintype.card B' < Fintype.card B := by
        simpa only [Nat.card_eq_fintype_card] using Subgroup.card_lt_of_lt hB'_strict
      have hlog_step := log_card_drop hB'_strict
      have hB'_eq : B' = ⨅ h ∈ (x * g) :: gs, A.map (MulAut.conj h).toMonoidHom := by
        rw [infimum_cons, inf_comm, ← hBeq]
      have hB'_neF : B' ≠ F := fun h => hBneF (le_antisymm hBF (h ▸ inf_le_left))
      obtain ⟨gs', hlen', hbot'⟩ := ih (Fintype.card B') (lt_of_lt_of_le hlt_card hBcard)
        ((x * g) :: gs) B' hB'_eq (inf_le_left.trans hBF) hB'_neF le_rfl
      refine ⟨gs', ?_, hbot'⟩
      simp only [List.length_cons] at hlen'
      omega

end ChiefConjugateSeparation

end PermExpanders

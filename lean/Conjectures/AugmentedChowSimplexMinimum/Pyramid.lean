import Conjectures.AugmentedChowSimplexMinimum.Polytope
import Conjectures.AugmentedChowSimplexMinimum.Vertex

/-!
# Pyramids and simplices
-/

namespace AugmentedChowSimplexMinimum

open Finset Module

/-- The polytope `R` is a pyramid over its base `Q`. -/
def IsPyramid {N : ℕ} (R Q : Polytope N) : Prop :=
  ∃ a ∉ affineSpan ℝ Q.carrier, R.carrier = convexHull ℝ (insert a Q.carrier)

/-- The polytope `D` is a simplex of dimension `n`. -/
def IsSimplex {N : ℕ} (D : Polytope N) (n : ℕ) : Prop :=
  ∃ p : Fin (n + 1) → Eu N, AffineIndependent ℝ p ∧ D.carrier = convexHull ℝ (Set.range p)

section rank

variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [OrderBot α] [LocallyFiniteOrder (α × Bool)]

/-- The rank function of a prism-like product with the two-element chain. -/
lemma prod_rank {r : α → ℕ} (hr : IsEulerian r) {s : α × Bool → ℕ} (hs : IsEulerian s) (h : s ⊥ = r ⊥) (x : α)
    (b : Bool) : s (x, b) = r x + b.toNat := by
  let f : α ↪o α × Bool :=
    { toFun := fun x => (x, false)
      inj' := fun x y h => (Prod.ext_iff.1 h).1
      map_rel_iff' := fun {x y} => ⟨fun h => h.1, fun h => ⟨h, le_rfl⟩⟩ }
  have h1 : IsEulerian fun x => s (x, false) :=
    IsEulerian.of_embed f (k := 0) (fun _ => rfl) (fun x z b _ h2 => ⟨b.1, Prod.ext rfl (le_bot_iff.1 h2.2).symm⟩) hs
  have h2 : s (x, false) = r x := rank_unique h1 hr h x
  cases b with
  | false => simpa using h2
  | true =>
    have h3 : ((x, false) : α × Bool) ⋖ (x, true) := by
      rw [Prod.mk_covBy_mk_iff]; simp [Bool.covBy_iff]
    rw [hs.cov _ _ h3, h2]; rfl

end rank

lemma convexHull_insert_convexHull {N : ℕ} (a : Eu N) (s : Set (Eu N)) :
    convexHull ℝ (insert a (convexHull ℝ s)) = convexHull ℝ (insert a s) := by
  rw [Set.insert_eq, convexHull_convexHull_union_right, Set.insert_eq]

section pyr

variable {ι : Type*} [Fintype ι] {N : ℕ}

/-- The family of generators of a pyramid. -/
def conePts (p : ι → Eu N) (a : Eu N) : Option ι → Eu N := fun o => o.elim a p

lemma exists_apex {p : ι → Eu N} {a : Eu N} (ha : a ∉ affineSpan ℝ (Set.range p)) :
    ∃ θ : Eu N × ℝ →ₗ[ℝ] ℝ, (∀ i, θ (lift p i) = 0) ∧ θ (a, 1) = 1 := by
  have h1 : ((a, 1) : Eu N × ℝ) ∉ Submodule.span ℝ (Set.range (lift p)) := by
    rw [Submodule.mem_span_range_iff_exists_fun]
    rintro ⟨c, hc⟩
    have h2 := congrArg Prod.fst hc
    have h3 := congrArg Prod.snd hc
    rw [Prod.fst_sum] at h2
    rw [Prod.snd_sum] at h3
    simp only [lift, Prod.smul_mk, smul_eq_mul, mul_one] at h2 h3
    refine ha ?_
    rw [← h2, ← Finset.affineCombination_eq_linear_combination _ _ _ h3]
    exact affineCombination_mem_affineSpan h3 p
  obtain ⟨θ, h2, h3⟩ := Submodule.exists_le_ker_of_notMem h1
  refine ⟨(θ (a, 1))⁻¹ • θ, fun i => ?_, ?_⟩
  · have : θ (lift p i) = 0 := h3 (Submodule.subset_span ⟨i, rfl⟩)
    simp [this]
  · simp [h2]

lemma isF_conePts {p : ι → Eu N} {a : Eu N} (ha : a ∉ affineSpan ℝ (Set.range p)) (I : Finset (Option ι)) :
    IsF (lift (conePts p a)) I ↔ IsF (lift p) (Finset.eraseNone I) := by
  constructor
  · rintro ⟨φ, h1, h2⟩
    exact ⟨φ, fun i => h1 (some i), fun i => by rw [Finset.mem_eraseNone]; exact h2 (some i)⟩
  · rintro ⟨φ, h1, h2⟩
    classical
    obtain ⟨θ, h3, h4⟩ := exists_apex ha
    let c : ℝ := if none ∈ I then 0 else -1
    have e1 : ∀ i, (φ - (φ (a, 1) - c) • θ) (lift (conePts p a) (some i)) = φ (lift p i) := fun i => by
      have : lift (conePts p a) (some i) = lift p i := rfl
      simp [this, h3]
    have e2 : (φ - (φ (a, 1) - c) • θ) (lift (conePts p a) none) = c := by
      have : lift (conePts p a) none = (a, 1) := rfl
      simp [this, h4]
    refine ⟨φ - (φ (a, 1) - c) • θ, fun o => ?_, fun o => ?_⟩
    · cases o with
      | none => rw [e2]; dsimp only [c]; split_ifs <;> norm_num
      | some i => rw [e1]; exact h1 i
    · cases o with
      | none => rw [e2]; dsimp only [c]; split_ifs with h <;> simp [h]
      | some i => rw [e1, ← h2, Finset.mem_eraseNone]

/-- The faces of a pyramid. -/
noncomputable def conePtsIso {p : ι → Eu N} {a : Eu N} (ha : a ∉ affineSpan ℝ (Set.range p)) :
    CF (lift (conePts p a)) ≃o CF (lift p) × Bool := by
  classical
  refine
  { toFun := fun I => (⟨Finset.eraseNone I.1, (isF_conePts ha _).1 I.2⟩, decide (none ∈ I.1))
    invFun := fun J => ⟨if J.2 then Finset.insertNone J.1.1 else J.1.1.map Function.Embedding.some,
      (isF_conePts ha _).2 (by split_ifs <;> simp [J.1.2])⟩
    left_inv := fun I => Subtype.ext ?_
    right_inv := fun J => Prod.ext (Subtype.ext ?_) ?_
    map_rel_iff' := fun {I J} => ?_ }
  · ext o
    cases o <;> by_cases h : none ∈ I.1 <;> simp [h]
  · obtain ⟨J, b⟩ := J
    cases b <;> ext i <;> simp
  · obtain ⟨J, b⟩ := J
    cases b <;> simp
  · rw [Equiv.coe_fn_mk, Prod.mk_le_mk]
    constructor
    · rintro ⟨h1, h2⟩ o ho
      cases o with
      | none => exact of_decide_eq_true (h2 (decide_eq_true ho))
      | some i => exact Finset.mem_eraseNone.1 (h1 (Finset.mem_eraseNone.2 ho))
    · intro h
      refine ⟨fun i hi => Finset.mem_eraseNone.2 (h (Finset.mem_eraseNone.1 hi)), fun h2 => ?_⟩
      exact decide_eq_true (h (of_decide_eq_true h2))

end pyr

section

variable {N : ℕ} {R Q : Polytope N}

/-- The face lattice of a pyramid is the product of the face lattice of the base and a two-element chain. -/
theorem IsPyramid.iso (h : IsPyramid R Q) : Nonempty (Face R ≃o Face Q × Bool) := by
  obtain ⟨a, ha, hR⟩ := h
  obtain ⟨s, hs⟩ := Q.exists_family
  have ha' : a ∉ affineSpan ℝ (Set.range fun i : s => i.1) := by
    rwa [hs, affineSpan_convexHull] at ha
  have hR' : R.carrier = convexHull ℝ (Set.range (conePts (fun i : s => i.1) a)) := by
    rw [hR, hs, convexHull_insert_convexHull]
    congr 1
    ext x
    simp [conePts, Option.exists, eq_comm]
  let e := faceIso Q _ hs
  let e' : CF (lift fun i : s => i.1) × Bool ≃o Face Q × Bool :=
    { toEquiv := e.toEquiv.prodCongr (Equiv.refl Bool)
      map_rel_iff' := fun {x y} => and_congr e.le_iff_le Iff.rfl }
  exact ⟨((faceIso R _ hR').symm.trans (conePtsIso ha')).trans e'⟩

/-- **The pyramid formula**: the `cd`-index of a pyramid. -/
theorem IsPyramid.cdIndex (h : IsPyramid R Q) : cdIndex R = pyrCD (cdIndex Q) ∧ R.dim = Q.dim + 1 := by
  classical
  obtain ⟨e⟩ := h.iso
  let _ : LocallyFiniteOrder (Face Q × Bool) := Fintype.toLocallyFiniteOrder
  have h1 := isEulerian_iso e.symm (isEulerian_face R)
  have h2 := prod_rank (isEulerian_face Q) h1 (by simp [map_bot])
  have h3 : (fun x => frank R (e.symm x)) = fun p : Face Q × Bool => frank Q p.1 + p.2.toNat :=
    funext fun x => h2 x.1 x.2
  rw [h3] at h1
  constructor
  · have h4 := cdx_iso e (isEulerian_face R) h1 (frank_bot R) (by simp) ⊥ ⊤
    rw [map_bot, map_top] at h4
    exact h4.symm.trans (cdx_pyramid (isEulerian_face Q) ⊥ ⊤ (face_bot_lt_top Q))
  · have := h2 ⊤ true
    rw [show ((⊤ : Face Q), true) = ⊤ from rfl, map_top, frank_top, frank_top] at this
    simpa using this

end

/-- Every polytope is combinatorially the base of a pyramid. -/
theorem exists_pyramid {N : ℕ} (Q : Polytope N) : ∃ (M : ℕ) (Q' R : Polytope M),
    Nonempty (Face Q' ≃o Face Q) ∧ IsPyramid R Q' := by
  obtain ⟨s, hs⟩ := Q.exists_family
  have hne : Nonempty s := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact Q.nonempty.ne_empty (by rw [hs, Set.range_eq_empty, convexHull_empty])
  let T : (Eu N × ℝ) ≃ₗ[ℝ] Eu (N + 1) := LinearEquiv.ofFinrankEq _ _ (by simp)
  let p : s → Eu (N + 1) := fun i => T (i.1, 0)
  have h1 : ∀ x ∈ affineSpan ℝ (Set.range p), (T.symm x).2 = 0 := by
    intro x hx
    have h2 : affineSpan ℝ (Set.range p) ≤ (LinearMap.ker ((LinearMap.snd ℝ (Eu N) ℝ).comp T.symm.toLinearMap)).toAffineSubspace := by
      rw [affineSpan_le]
      rintro _ ⟨i, rfl⟩
      simp [p]
    exact h2 hx
  have ha : T (0, 1) ∉ affineSpan ℝ (Set.range p) := fun h => by simpa using h1 _ h
  have h3 : ∀ I : Finset s, IsF (lift p) I ↔ IsF (lift fun i : s => i.1) I := isF_congr
    (fun φ hφ => ⟨φ.comp (((T.toLinearMap.comp (LinearMap.inl ℝ _ _)).comp (LinearMap.fst ℝ _ _)).prod (LinearMap.snd ℝ _ _)),
      fun i => ⟨hφ i, Iff.rfl⟩⟩)
    (fun φ hφ => ⟨φ.comp ((((LinearMap.fst ℝ _ _).comp T.symm.toLinearMap).comp (LinearMap.fst ℝ _ _)).prod (LinearMap.snd ℝ _ _)),
      fun i => by
        have : (φ.comp ((((LinearMap.fst ℝ _ _).comp T.symm.toLinearMap).comp (LinearMap.fst ℝ _ _)).prod (LinearMap.snd ℝ _ _)))
          (lift p i) = φ (lift (fun i : s => i.1) i) := by simp [lift, p]
        rw [this]; exact ⟨hφ i, Iff.rfl⟩⟩)
  let e1 : CF (lift p) ≃o CF (lift fun i : s => i.1) :=
    { toFun := fun I => ⟨I.1, (h3 _).1 I.2⟩
      invFun := fun I => ⟨I.1, (h3 _).2 I.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  refine ⟨N + 1, hullP p, hullP (conePts p (T (0, 1))), ⟨((faceIso (hullP p) p rfl).symm.trans e1).trans (faceIso Q _ hs)⟩,
    T (0, 1), ?_, ?_⟩
  · change _ ∉ affineSpan ℝ (convexHull ℝ (Set.range p))
    rwa [affineSpan_convexHull]
  · change convexHull ℝ _ = convexHull ℝ (insert _ (convexHull ℝ (Set.range p)))
    rw [convexHull_insert_convexHull]
    congr 1
    ext x
    simp [conePts, Option.exists, eq_comm]

lemma cdIndex_point {N : ℕ} {P : Polytope N} (h : P.dim = 0) : cdIndex P = 1 := by
  rw [cdIndex, cdx_eq, frank_top, frank_bot, h, show Ioo (⊥ : Face P) ⊤ = ∅ from ?_]
  · simp [show ee 0 = 1 from by simpa using ee_even 0]
  · refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨h1, h2⟩ := mem_Ioo.1 hx
    have h3 := (isEulerian_face P).mono h1
    have h4 := (isEulerian_face P).mono h2
    rw [frank_top, h] at h4; omega

/-- The `cd`-index of a simplex. -/
theorem IsSimplex.cdIndex {N : ℕ} {D : Polytope N} {n : ℕ} (h : IsSimplex D n) :
    cdIndex D = (pyrCD^[n]) 1 ∧ D.dim = n := by
  induction n generalizing D with
  | zero =>
    obtain ⟨p, hp, hD⟩ := h
    have : D.dim = 0 := by
      have := hp.finrank_vectorSpan (n := 0) (by simp)
      rw [Polytope.dim, ← direction_affineSpan, hD, affineSpan_convexHull, direction_affineSpan, this]
    exact ⟨cdIndex_point this, this⟩
  | succ n ih =>
    obtain ⟨p, hp, hD⟩ := h
    have h1 : IsSimplex (hullP fun i : Fin (n + 1) => p i.succ) n :=
      ⟨_, hp.comp_embedding (Fin.succEmb (n + 1)), rfl⟩
    have h2 : IsPyramid D (hullP fun i : Fin (n + 1) => p i.succ) := by
      refine ⟨p 0, ?_, ?_⟩
      · change _ ∉ affineSpan ℝ (convexHull ℝ _)
        rw [affineSpan_convexHull]
        have := hp.notMem_affineSpan_sdiff 0 Set.univ
        refine fun h => this (affineSpan_mono ℝ ?_ h)
        rintro _ ⟨i, rfl⟩
        exact ⟨i.succ, ⟨trivial, by simp⟩, rfl⟩
      · change _ = convexHull ℝ (insert _ (convexHull ℝ _))
        rw [convexHull_insert_convexHull, hD, Fin.range_fin_succ]; rfl
    obtain ⟨h3, h4⟩ := ih h1
    obtain ⟨h5, h6⟩ := h2.cdIndex
    rw [h5, h6, h3, h4, Function.iterate_succ_apply']
    exact ⟨rfl, rfl⟩

/-- Simplices exist in every dimension. -/
lemma exists_simplex (n : ℕ) : ∃ D : Polytope n, IsSimplex D n := by
  obtain ⟨b⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional (ι := Fin (n + 1)) (k := ℝ) (P := Eu n) (by simp)
  exact ⟨hullP b, b, b.ind, rfl⟩

end AugmentedChowSimplexMinimum

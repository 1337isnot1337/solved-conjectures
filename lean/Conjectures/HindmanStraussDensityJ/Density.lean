import Conjectures.EssentialCrMatrixPreimages.Necessity
import Conjectures.HindmanStraussDensityJ.Stages

/-!
# Positive upper Banach density under rational matrices

This file has the finite induction of the written proof (Lemma 4, in a form that uses the layers of
the matrix in place of a first entries matrix) and the resulting theorem: positive upper Banach
density of a set `C` always passes to its preimage under a rational matrix `A` exactly when `A` is
image partition regular and `A z = 1` for some integer vector `z`.
-/

open Finset
open scoped Classical

namespace HindmanStraussDensityJ

open EssentialCrMatrixPreimages (im im_apply ImagePartitionRegular solPNat sol Hits)
open EssentialCrMatrixPreimages.Scalar (toInt)

variable {ι κ : Type} [Fintype κ]

/-- For each number `t ≤ R` of variables the set `subsums D` has mass at least `γ t` for some
invariant mean. -/
def Dense (γ : ℕ → ℝ) (R : ℕ) (D : Set ℤ) : Prop :=
  ∀ (σ : Type) [Fintype σ], Fintype.card σ ≤ R →
    ∃ ν : Mean (σ → ℤ), ν.Inv ∧ Far ν ∧ γ (Fintype.card σ) ≤ ν.mass (subsums σ D)

/-- Adding the groups with index in `J`. -/
def addGroups {σ α : Type} (J : Finset α) (X : α × σ → κ → ℤ) : σ → κ → ℤ :=
  fun s => ∑ j ∈ J, X (j, s)

omit [Fintype κ] in
theorem addGroups_mem {σ α : Type} {J : Finset α} (hJ : J.Nonempty) {E : Set (κ → ℤ)}
    {X : α × σ → κ → ℤ} (hX : X ∈ subsums (α × σ) E) : addGroups J X ∈ subsums σ E := by
  intro I hI
  have := hX (J ×ˢ I) (hJ.product hI)
  rwa [sum_product_right] at this

/-- **Lemma 4**, for the rows of rank at least `l`. The modulus `Q` is independent of the thresholds
`γ`, and `R` is independent of the set `D`. -/
theorem exists_stage [Finite ι] {A : Matrix ι κ ℚ} {ρ : ι → ℕ} {g : ℕ → κ → ℚ}
    (hg : ∀ l j, 0 ≤ g l j)
    (hAg : ∀ l i, (ρ i = l → (A.mulVec (g l)) i = 1) ∧ (l < ρ i → (A.mulVec (g l)) i = 0))
    {m : ℕ} (hm : ∀ i, ρ i < m) (n : ℕ) : ∀ l, m ≤ l + n → ∀ N : ℕ, 0 < N → ∃ Q : ℕ, 0 < Q ∧
      ∀ γ : ℕ → ℝ, (∀ t, 0 < γ t) → ∀ (σ : Type) [Fintype σ], ∃ R : ℕ, ∀ D : Set ℤ,
        (∀ x ∈ D, (Q : ℤ) ∣ x) → Dense γ R D →
        ∃ M : Mean (σ → κ → ℤ), M.Inv ∧ Far₂ M ∧ 0 < M.mass (subsums σ (stage A ρ D N l)) := by
  induction n with
  | zero =>
    intro l hl N hN
    refine ⟨1, one_pos, fun γ _ σ _ => ⟨0, fun D _ _ => ?_⟩⟩
    obtain ⟨M, h1, h2⟩ := exists_far₂ σ κ
    have : NeZero N := ⟨hN.ne'⟩
    let φ : (σ → κ → ℤ) →+ (σ → κ → ZMod N) :=
      { toFun := fun X s j => X s j
        map_zero' := by ext; simp
        map_add' := fun X Y => by ext; simp }
    refine ⟨M, h1, h2, (h1.ker_pos φ).trans_le (M.mass_mono fun X hX I _ => ⟨fun j => ?_,
      fun i hi => absurd (hm i) (by omega)⟩)⟩
    rw [Finset.sum_apply]
    refine dvd_sum fun s _ => ?_
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun (congrFun hX s) j)
  | succ n ih =>
    intro l hl N hN
    obtain ⟨S⟩ := exists_step hg hAg l hN
    obtain ⟨Q, hQ, h1⟩ := ih (l + 1) (by omega) S.N' S.N'_pos
    refine ⟨S.K * Q, Nat.mul_pos S.K_pos hQ, fun γ hγ σ _ => ?_⟩
    have := Fintype.ofFinite ι
    obtain ⟨n', η, hη, h2⟩ := exists_recurrence {i // ρ i = l} (hγ (Fintype.card σ))
    obtain ⟨R, h3⟩ := h1 γ hγ (Fin n' × σ)
    refine ⟨max (Fintype.card σ) R, fun D hD hdense => ?_⟩
    have hK : (0 : ℤ) < S.K := by exact_mod_cast S.K_pos
    obtain ⟨M, hM1, hM2, hM3⟩ := h3 D
      (fun x hx => (Int.natCast_dvd_natCast.2 (dvd_mul_left _ _)).trans (hD x hx))
      fun τ _ hτ => hdense τ (hτ.trans (le_max_right _ _))
    obtain ⟨ν₀, hν1, hν2, hν3⟩ := hdense σ (le_max_left _ _)
    let ν := ν₀.map fun x s => x s / (S.K : ℤ)
    have hν : γ (Fintype.card σ) ≤ ν.mass (S.V σ D) := by
      refine hν3.trans (mass_floor_ge ν₀ fun x hx s => ?_)
      have h4 := hD _ (hx {s} (singleton_nonempty s))
      rw [sum_singleton] at h4
      exact (Int.natCast_dvd_natCast.2 (dvd_mul_right _ _)).trans h4
    -- some sum of groups is good
    have h5 : subsums (Fin n' × σ) (stage A ρ D S.N' (l + 1)) ⊆
        ⋃ J ∈ (univ : Finset (Finset (Fin n'))).filter Finset.Nonempty,
          addGroups J ⁻¹' S.good σ D ν η := by
      intro X hX
      have h6 : ∀ p : Fin n' × σ, ∀ j, (S.N' : ℤ) ∣ X p j := fun p j => by
        have := (hX {p} (singleton_nonempty p)).1 j
        rwa [sum_singleton] at this
      choose z hz using h6
      obtain ⟨J, hJ, h7⟩ := h2 (σ → ℤ) ν (hν1.floor hK) (S.V σ D) hν (σ → κ → ℤ)
        (fun j s => z (j, s)) fun i => S.row σ i
      refine Set.mem_iUnion₂.2 ⟨J, mem_filter.2 ⟨mem_univ _, hJ⟩, addGroups_mem hJ hX, _, ?_, h7⟩
      funext s j
      simp only [addGroups, Finset.sum_apply, hz, mul_sum]
    obtain ⟨J, hJ, h6⟩ := M.exists_pos _ hM3 h5
    have hJ : J.Nonempty := (mem_filter.1 hJ).2
    refine S.exists_mean (hν1.floor hK) (hν2.floor hK) hη (M := M.map (addGroups J)) ?_ ?_ h6
    · refine hM1.map (fun X Y => ?_) fun Y => ?_
      · funext s; simp only [addGroups, Pi.add_apply, sum_add_distrib]
      · obtain ⟨j₀, hj₀⟩ := hJ
        refine ⟨fun p => if p.1 = j₀ then Y p.2 else 0, funext fun s => ?_⟩
        simp only [addGroups]
        rw [sum_ite_eq' J j₀ fun _ => Y s, ite_eq_left hj₀]
    · intro K
      refine le_antisymm (Mean.mass_le_one _ _) ?_
      rw [← hM2 (max K 0), Mean.mass_map]
      refine M.mass_mono fun X hX s j => ?_
      obtain ⟨j₀, hj₀⟩ := hJ
      have h7 : ∀ p, max K 0 < X p j := fun p => hX p j
      have h8 := single_le_sum (f := fun a => X (a, s) j)
        (fun a _ => ((le_max_right K 0).trans_lt (h7 (a, s))).le) hj₀
      have h9 := (le_max_left K 0).trans_lt (h7 (j₀, s))
      simp only [addGroups, Finset.sum_apply]
      exact h9.trans_le h8

/-- The upper Banach density of a set of positive integers. -/
noncomputable def upperDensity (C : Set ℕ+) : ℝ :=
  upperBanachDensity {x : Unit → ℕ+ | x () ∈ C}

/-- The upper Banach density of a set of positive integers in terms of intervals. -/
theorem upperDensity_eq (C : Set ℕ+) : upperDensity C =
    ⨅ L : ℕ+, ⨆ p : {p : ℕ+ × ℕ+ // L ≤ p.2}, proportion C (Ico p.1.1 (p.1.1 + p.1.2)) := by
  refine iInf_congr fun L => ?_
  let e : {p : (Unit → ℕ+) × (Unit → ℕ+) // ∀ j, L ≤ p.2 j} ≃ {p : ℕ+ × ℕ+ // L ≤ p.2} :=
    { toFun := fun p => ⟨(p.1.1 (), p.1.2 ()), p.2 ()⟩
      invFun := fun p => ⟨(fun _ => p.1.1, fun _ => p.1.2), fun _ => p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine e.iSup_congr fun p => ?_
  have h1 : Function.Injective fun x : Unit → ℕ+ => x () := fun x y h => funext fun _ => h
  rw [← proportion_image h1]
  have h2 : (box p.1.1 p.1.2).image (fun x : Unit → ℕ+ => x ()) =
      Ico (p.1.1 ()) (p.1.1 () + p.1.2 ()) := by
    ext n
    rw [mem_image, Finset.mem_Ico]
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact mem_box.1 hx (),
      fun h => ⟨fun _ => n, mem_box.2 fun _ => h, rfl⟩⟩
  have h3 : (fun x : Unit → ℕ+ => x ()) '' {x | x () ∈ C} = C :=
    Set.ext fun n => ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun h => ⟨fun _ => n, h, rfl⟩⟩
  rw [h2, h3]
  rfl

/-- The integers in a set of positive integers. -/
def ints (C : Set ℕ+) : Set ℤ := {n | ∃ c ∈ C, toInt c = n}

/-- A set of positive integers has positive density exactly when it has positive mass for some
invariant mean on the integers that is concentrated on large integers. -/
theorem upperDensity_pos_iff {C : Set ℕ+} :
    0 < upperDensity C ↔ ∃ M : Mean ℤ, M.Inv ∧ Far₁ M ∧ 0 < M.mass (ints C) := by
  rw [upperDensity, density_pos_iff]
  constructor
  · rintro ⟨M, h1, h2, h3⟩
    refine ⟨M.map fun x => x (), h1.map (fun _ _ => rfl) fun x => ⟨fun _ => x, rfl⟩, fun K => ?_,
      h3.trans_le (M.mass_mono ?_)⟩
    · rw [← h2 K]
      exact congrArg M.mass (Set.ext fun x => ⟨fun h _ => h, fun h => h ()⟩)
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x (), hx, rfl⟩
  · rintro ⟨M, h1, h2, h3⟩
    refine ⟨M.map fun x _ => x, h1.map (fun _ _ => rfl) fun x => ⟨x (), rfl⟩, fun K => ?_,
      h3.trans_le (M.mass_mono ?_)⟩
    · rw [← h2 K]
      exact congrArg M.mass (Set.ext fun x => ⟨fun h => h (), fun h _ => h⟩)
    · rintro _ ⟨c, hc, rfl⟩
      exact ⟨fun _ => c, hc, rfl⟩

/-- Positive density of a preimage from an invariant mean on the integer vectors. -/
theorem density_solPNat_pos {A : Matrix ι κ ℚ} {C : Set ℕ+} {M : Mean (κ → ℤ)} (h1 : M.Inv)
    (h2 : Far M) (h : 0 < M.mass {x | ∀ i, ∃ y ∈ ints C, im A x i = (y : ℚ)}) :
    0 < upperBanachDensity (solPNat A C) := by
  refine density_pos_iff.2 ⟨M, h1, h2, h.trans_le ?_⟩
  rw [← M.mass_inter_of_one (h2 0)]
  refine M.mass_mono fun x hx => ?_
  obtain ⟨y, rfl⟩ := exists_toZ hx.2
  refine ⟨y, ?_, rfl⟩
  rw [EssentialCrMatrixPreimages.solPNat_eq]
  intro i
  obtain ⟨_, ⟨c, hc, rfl⟩, h3⟩ := hx.1 i
  exact ⟨c, hc, h3⟩

/-- **Lemma 2** gives one translate with all the conditions of Lemma 4. -/
theorem dense_of_common {M : Mean ℤ} (h1 : M.Inv) (h2 : Far₁ M) {γ : ℕ → ℝ} {R : ℕ} {D : Set ℤ}
    (h : ∀ s ≤ R, γ s ≤ (M.pow s).mass (subsums (Fin s) D)) : Dense γ R D := by
  intro σ _ hσ
  let e := Fintype.equivFin σ
  refine ⟨(M.pow _).map fun x s => x (e s), (h1.pow _).map (fun _ _ => rfl) fun x =>
    ⟨fun t => x (e.symm t), funext fun s => by simp⟩, fun K => ?_, (h _ hσ).trans
      (Mean.mass_mono _ fun x hx I hI => ?_)⟩
  · refine le_antisymm (Mean.mass_le_one _ _) ?_
    rw [← h2.pow (Fintype.card σ) K]
    exact Mean.mass_mono _ fun x hx s => hx (e s)
  · have h3 := hx (I.map e.toEmbedding) (hI.map)
    rwa [sum_map] at h3

/-- Positive upper Banach density passes to preimages. -/
theorem density_preimage [Finite ι] {A : Matrix ι κ ℚ} (hA : ImagePartitionRegular A) {z : κ → ℤ}
    (hz : ∀ i, im A z i = 1) {C : Set ℕ+} (hC : 0 < upperDensity C) :
    0 < upperBanachDensity (solPNat A C) := by
  have := Fintype.ofFinite ι
  obtain ⟨ρ, g, hg, hAg⟩ := hA.exists_layers
  obtain ⟨Q, hQ, h1⟩ := exists_stage hg hAg (m := univ.sup ρ + 1)
    (fun i => Nat.lt_succ_of_le (Finset.le_sup (mem_univ i))) (univ.sup ρ + 1) 0 (by omega) 1 one_pos
  obtain ⟨M, hM1, hM2, hM3⟩ := upperDensity_pos_iff.1 hC
  -- one residue class modulo `Q`
  have : NeZero Q := ⟨hQ.ne'⟩
  obtain ⟨r, -, hr⟩ := M.exists_pos (univ : Finset (ZMod Q))
    (B := fun r => {n | n ∈ ints C ∧ (n : ZMod Q) = r}) hM3 fun n hn =>
      Set.mem_iUnion₂.2 ⟨n, mem_univ _, hn, rfl⟩
  set C₀ : Set ℤ := {n | n ∈ ints C ∧ (n : ZMod Q) = r}
  set δ := M.mass C₀
  obtain ⟨R, hR⟩ := h1 (fun s => (δ / 2 ^ (s + 1)) ^ 2 ^ s / 2) (fun t => by positivity) Unit
  obtain ⟨n, hn, h2⟩ := exists_common_translate hM1 hr le_rfl R
  obtain ⟨M', h3, h4, h5⟩ := hR {x | n + x ∈ C₀} (fun x hx => by
    have h6 := hx.2
    rw [Int.cast_add, hn.2, add_eq_left] at h6
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h6) (dense_of_common hM1 hM2 h2)
  have h6 : (M'.map fun X => X ()).Inv := h3.map (fun _ _ => rfl) fun x => ⟨fun _ => x, rfl⟩
  refine density_solPNat_pos h6 (fun K => ?_) ?_
  · rw [← h4 K]
    exact congrArg M'.mass (Set.ext fun x => ⟨fun h _ => h, fun h => h ()⟩)
  · rw [← h6.mass (n • z)]
    refine h5.trans_le (M'.mass_mono fun X hX i => ?_)
    have h7 := hX {()} (singleton_nonempty _)
    rw [sum_singleton] at h7
    obtain ⟨y, hy, h8⟩ := h7.2 i (Nat.zero_le _)
    refine ⟨n + y, hy.1, ?_⟩
    rw [map_add, map_zsmul, Pi.add_apply, Pi.smul_apply, h8, hz]
    push_cast
    simp [add_comm]

/-- The set of all positive integers has positive density, and so has some class of each finite
colouring. -/
theorem exists_dense_class {r : ℕ} (χ : ℕ+ → Fin r) : ∃ a, 0 < upperDensity (χ ⁻¹' {a}) := by
  obtain ⟨M, h1, h2⟩ := exists_far Unit
  have h3 : Far₁ (M.map fun x => x ()) := fun K => by
    rw [← h2 K]
    exact congrArg M.mass (Set.ext fun x => ⟨fun h _ => h, fun h => h ()⟩)
  obtain ⟨a, -, ha⟩ := (M.map fun x => x ()).exists_pos (univ : Finset (Fin r))
    (A := {x | 0 < x}) (B := fun a => ints (χ ⁻¹' {a})) (by rw [h3 0]; exact one_pos)
    fun x hx => by
      obtain ⟨c, hc⟩ := EssentialCrMatrixPreimages.Scalar.exists_toInt (S := ℕ+) x hx
      exact Set.mem_iUnion₂.2 ⟨χ c, mem_univ _, c, rfl, hc⟩
  exact ⟨a, upperDensity_pos_iff.2
    ⟨_, h1.map (fun _ _ => rfl) fun x => ⟨fun _ => x, rfl⟩, h3, ha⟩⟩

/-- The set `1 + d ℕ` has positive density. -/
theorem density_residue {d : ℕ} (hd : 0 < d) :
    0 < upperDensity {s : ℕ+ | (d : ℤ) ∣ toInt s - 1} := by
  obtain ⟨M, h1, h2⟩ := exists_far Unit
  have h3 : Far₁ (M.map fun x => x ()) := fun K => by
    rw [← h2 K]
    exact congrArg M.mass (Set.ext fun x => ⟨fun h _ => h, fun h => h ()⟩)
  have h4 : (M.map fun x => x ()).Inv := h1.map (fun _ _ => rfl) fun x => ⟨fun _ => x, rfl⟩
  have : NeZero d := ⟨hd.ne'⟩
  refine upperDensity_pos_iff.2 ⟨_, h4, h3, ?_⟩
  have h5 := h4.ker_pos (Int.castAddHom (ZMod d))
  rw [← h4.mass (-1), ← Mean.mass_inter_of_one _ (h3 0)] at h5
  refine h5.trans_le (Mean.mass_mono _ fun x hx => ?_)
  obtain ⟨c, rfl⟩ := EssentialCrMatrixPreimages.Scalar.exists_toInt (S := ℕ+) x hx.2
  exact ⟨c, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hx.1, rfl⟩

/-- If the preimages of all sets `1 + d ℕ` are nonempty, then `A z = 1` has an integral solution. -/
theorem exists_unit_solution [Finite ι] {A : Matrix ι κ ℚ}
    (h : ∀ d : ℕ, 0 < d → (solPNat A {s : ℕ+ | (d : ℤ) ∣ toInt s - 1}).Nonempty) :
    ∃ z, ∀ i, im A z i = 1 := by
  by_contra hcon
  obtain ⟨d, hd, h1⟩ := EssentialCrMatrixPreimages.exists_empty_preimage hcon
  obtain ⟨x, hx⟩ := h d hd
  refine (h1 ▸ (?_ : (fun j => toInt (x j)) ∈
    (sol A {s : ℤ | (d : ℤ) ∣ s - 1} : Set (κ → ℤ))) : (_ : κ → ℤ) ∈ (∅ : Set (κ → ℤ)))
  rw [EssentialCrMatrixPreimages.solPNat_eq] at hx
  intro i
  obtain ⟨c, hc, h2⟩ := hx i
  exact ⟨toInt c, hc, h2⟩

end HindmanStraussDensityJ

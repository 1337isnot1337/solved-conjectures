import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Configurations, the three properties and gluing

Section 2 of the written proof. The written proof uses the alphabets `Aₙ = [0,1] × {0,1}ⁿ`. Here all
levels share the alphabet `[0,1] × (ℕ → Bool)`, and a set of level `n` consists of configurations
whose marker coordinates `n, n + 1, …` are blank (`false`).

* `PropW`, `PropM`, `PropN`: the properties (W), (M), (N).
* `Linked`: two points are linked off a set.
* `exists_glue`: Lemma 3.
-/

namespace MinimalUpmd

open Set Topology
open scoped Pointwise unitInterval

/-- The common alphabet: a number in `[0,1]` and a sequence of marker bits. -/
abbrev Symbol := I × (ℕ → Bool)

/-- Configurations on the group. -/
abbrev Config (Γ : Type*) := Γ → Symbol

variable {Γ : Type*} [Group Γ]

/-- The action `(g y)(h) = y(g⁻¹ h)`. -/
def shift {A : Type*} (g : Γ) (y : Γ → A) : Γ → A := fun h => y (g⁻¹ * h)

/-- The projection of a configuration to its real coordinate. -/
def proj (y : Config Γ) : Γ → I := fun g => (y g).1

omit [Group Γ] in
lemma continuous_proj : Continuous (proj : Config Γ → Γ → I) :=
  continuous_pi fun g => (continuous_apply g).fst

/-- Property (W): membership is decided by a closed set of patterns on the translates of `W`. The
pattern of `y` on `gW` is `s ↦ y (g s)`. -/
def PropW (Y : Set (Config Γ)) (W : Set Γ) : Prop :=
  ∃ P : Set (W → Symbol), IsClosed P ∧ ∀ y, y ∈ Y ↔ ∀ g : Γ, (fun s : W => y (g * s)) ∈ P

/-- Property (M): two points can be glued across the collar `RM`. -/
def PropM (Y : Set (Config Γ)) (M : Set Γ) : Prop :=
  ∀ y ∈ Y, ∀ y' ∈ Y, ∀ R : Set Γ, ∃ y'' ∈ Y, (∀ g ∈ R, y'' g = y g) ∧ ∀ g ∉ R * M, y'' g = y' g

/-- `y` and `y'` are linked in `Y` off `T`: there are finitely many paths `η₀, …, ηᵣ` in `Y` from `y`
to `y'`, all of whose points agree with `y` off `T`, such that the end of each path and the start of
the next one have the same real coordinates. -/
def Linked (Y : Set (Config Γ)) (T : Set Γ) (y y' : Config Γ) : Prop :=
  ∃ (r : ℕ) (η : ℕ → I → Config Γ), (∀ i ≤ r, Continuous (η i)) ∧
    (∀ i ≤ r, ∀ t, η i t ∈ Y ∧ ∀ g ∉ T, η i t g = y g) ∧ η 0 0 = y ∧ η r 1 = y' ∧
    ∀ i < r, proj (η i 1) = proj (η (i + 1) 0)

/-- Property (N): two points that agree off `R` are linked off `RN`. -/
def PropN (Y : Set (Config Γ)) (N : Set Γ) : Prop :=
  ∀ R : Set Γ, ∀ y ∈ Y, ∀ y' ∈ Y, (∀ g ∉ R, y g = y' g) → Linked Y (R * N) y y'

/-! ### Property (W) -/

section W

variable {Y : Set (Config Γ)} {W W' : Set Γ}

/-- A configuration that looks like some point of `Y` on every window belongs to `Y`. -/
lemma PropW.mem_of_local (h : PropW Y W) {v : Config Γ}
    (hv : ∀ g, ∃ y ∈ Y, ∀ s ∈ W, v (g * s) = y (g * s)) : v ∈ Y := by
  obtain ⟨P, -, hP⟩ := h
  refine (hP v).2 fun g => ?_
  obtain ⟨y, hy, hvy⟩ := hv g
  have : (fun s : W => v (g * s)) = fun s : W => y (g * s) := funext fun s => hvy s s.2
  rw [this]
  exact (hP y).1 hy g

lemma PropW.isClosed (h : PropW Y W) : IsClosed Y := by
  obtain ⟨P, hc, hP⟩ := h
  have : Y = ⋂ g : Γ, (fun y : Config Γ => fun s : W => y (g * s)) ⁻¹' P := by
    ext y; simp [hP]
  rw [this]
  exact isClosed_iInter fun g => hc.preimage (by fun_prop)

lemma PropW.shift_mem (h : PropW Y W) (a : Γ) {y : Config Γ} (hy : y ∈ Y) : shift a y ∈ Y := by
  obtain ⟨P, -, hP⟩ := h
  refine (hP _).2 fun g => ?_
  simpa [shift, mul_assoc] using (hP y).1 hy (a⁻¹ * g)

end W

/-! ### Lemma 3 -/

/-- **Lemma 3.** Prescribed values on sets `Rᵢ` with `RᵢM ∩ Rⱼ = ∅` can be realized at the same time,
with the values of a given point off all collars. The index set may be arbitrary. -/
theorem exists_glue {Y : Set (Config Γ)} {M : Set Γ} (hc : IsClosed Y) (hM : PropM Y M)
    {ι : Type*} (R : ι → Set Γ) (y : ι → Config Γ) (hy : ∀ i, y i ∈ Y) {y' : Config Γ} (hy' : y' ∈ Y)
    (hR : ∀ i j, i ≠ j → Disjoint (R i * M) (R j)) :
    ∃ z ∈ Y, (∀ i, ∀ g ∈ R i, z g = y i g) ∧ ∀ g, (∀ i, g ∉ R i * M) → z g = y' g := by
  classical
  have hfin : ∀ s : Finset ι, ∃ z ∈ Y, (∀ i ∈ s, ∀ g ∈ R i, z g = y i g) ∧
      ∀ g, (∀ i, g ∉ R i * M) → z g = y' g := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨y', hy', by simp, fun _ _ => rfl⟩
    | insert k s hk ih =>
      obtain ⟨z, hz, h1, h2⟩ := ih
      obtain ⟨z', hz', h3, h4⟩ := hM (y k) (hy k) z hz (R k)
      refine ⟨z', hz', fun i hi g hg => ?_, fun g hg => (h4 g (hg k)).trans (h2 g hg)⟩
      by_cases hik : i = k
      · subst hik; exact h3 g hg
      · rw [h4 g fun h => disjoint_left.1 (hR k i (Ne.symm hik)) h hg]
        exact h1 i ((Finset.mem_insert.1 hi).resolve_left hik) g hg
  let Z : Finset ι → Set (Config Γ) := fun s => {z | z ∈ Y ∧ (∀ i ∈ s, ∀ g ∈ R i, z g = y i g) ∧
      ∀ g, (∀ i, g ∉ R i * M) → z g = y' g}
  have hZc : ∀ s, IsClosed (Z s) := by
    intro s
    have h1 : IsClosed {z : Config Γ | ∀ i ∈ s, ∀ g ∈ R i, z g = y i g} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun g =>
        isClosed_iInter fun _ => isClosed_eq (continuous_apply g) continuous_const
    have h2 : IsClosed {z : Config Γ | ∀ g, (∀ i, g ∉ R i * M) → z g = y' g} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun g => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply g) continuous_const
    exact hc.inter (h1.inter h2)
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed Z
    (fun s t => ⟨s ∪ t, fun z hz => ⟨hz.1, fun i hi => hz.2.1 i (Finset.mem_union_left _ hi), hz.2.2⟩,
      fun z hz => ⟨hz.1, fun i hi => hz.2.1 i (Finset.mem_union_right _ hi), hz.2.2⟩⟩)
    (fun s => hfin s) (fun s => (hZc s).isCompact) hZc
  rw [mem_iInter] at hz
  exact ⟨z, (hz ∅).1, fun i => (hz {i}).2.1 i (Finset.mem_singleton_self i), (hz ∅).2.2⟩

/-! ### Links -/

section Links

variable {Y : Set (Config Γ)} {T T' : Set Γ} {y y' y'' : Config Γ}

omit [Group Γ] in
lemma Linked.agree (h : Linked Y T y y') : ∀ g ∉ T, y' g = y g := by
  obtain ⟨r, η, -, h2, -, h4, -⟩ := h
  exact fun g hg => h4 ▸ (h2 r le_rfl 1).2 g hg

omit [Group Γ] in
lemma Linked.mono (h : Linked Y T y y') (hT : T ⊆ T') : Linked Y T' y y' := by
  obtain ⟨r, η, h1, h2, h3⟩ := h
  exact ⟨r, η, h1, fun i hi t => ⟨(h2 i hi t).1, fun g hg => (h2 i hi t).2 g fun h => hg (hT h)⟩, h3⟩

omit [Group Γ] in
/-- One path is a link. -/
lemma Linked.of_path (η : I → Config Γ) (hη : Continuous η) (hY : ∀ t, η t ∈ Y)
    (hT : ∀ t, ∀ g ∉ T, η t g = η 0 g) : Linked Y T (η 0) (η 1) :=
  ⟨0, fun _ => η, fun _ _ => hη, fun _ _ t => ⟨hY t, hT t⟩, rfl, rfl, by simp⟩

omit [Group Γ] in
/-- Two points with the same real coordinates are linked by two constant paths. -/
lemma Linked.of_proj_eq (hy : y ∈ Y) (hy' : y' ∈ Y) (h : proj y = proj y')
    (hT : ∀ g ∉ T, y' g = y g) : Linked Y T y y' := by
  refine ⟨1, fun i _ => if i = 0 then y else y', fun i _ => continuous_const, fun i _ t => ?_,
    by simp, by simp, fun i hi => ?_⟩
  · by_cases hi : i = 0
    · simp [hi, hy]
    · simpa [hi, hy'] using hT
  · obtain rfl : i = 0 := by omega
    simpa using h

omit [Group Γ] in
/-- Links can be reversed. -/
lemma Linked.symm (h : Linked Y T y y') : Linked Y T y' y := by
  have ha := h.agree
  obtain ⟨r, η, h1, h2, h3, h4, h5⟩ := h
  refine ⟨r, fun i t => η (r - i) (unitInterval.symm t), fun i _ =>
    (h1 _ (Nat.sub_le _ _)).comp unitInterval.continuous_symm, fun i _ t =>
    ⟨(h2 _ (Nat.sub_le _ _) _).1, fun g hg => ?_⟩, by simpa using h4, by simpa using h3, fun i hi => ?_⟩
  · exact ((h2 _ (Nat.sub_le _ _) _).2 g hg).trans (ha g hg).symm
  · have := h5 (r - (i + 1)) (by omega)
    rw [show r - (i + 1) + 1 = r - i by omega] at this
    simpa using this.symm

omit [Group Γ] in
/-- Links can be joined. -/
lemma Linked.trans (h : Linked Y T y y') (h' : Linked Y T y' y'') : Linked Y T y y'' := by
  have ha := h.agree
  obtain ⟨r, η, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨s, θ, k1, k2, k3, k4, k5⟩ := h'
  refine ⟨r + 1 + s, fun i => if i ≤ r then η i else θ (i - (r + 1)), fun i hi => ?_, fun i hi t => ?_,
    by simpa using h3, ?_, fun i hi => ?_⟩
  · by_cases hir : i ≤ r
    · simpa [hir] using h1 i hir
    · simpa [hir] using k1 _ (by omega)
  · by_cases hir : i ≤ r
    · simpa [hir] using h2 i hir t
    · simp only [hir, ite_false]
      exact ⟨(k2 _ (by omega) t).1, fun g hg => ((k2 _ (by omega) t).2 g hg).trans (ha g hg)⟩
  · simpa [show ¬ r + 1 + s ≤ r by omega] using k4
  · rcases lt_trichotomy i r with hir | rfl | hir
    · simpa [hir.le, Nat.succ_le_of_lt hir] using h5 i hir
    · simp [h4, k3]
    · have := k5 (i - (r + 1)) (by omega)
      rw [show i - (r + 1) + 1 = i + 1 - (r + 1) by omega] at this
      simpa [show ¬ i ≤ r by omega, show ¬ i + 1 ≤ r by omega] using this

omit [Group Γ] in
/-- The real coordinates of a link form one path, and every point of it lifts to `Y`. -/
lemma Linked.exists_path (h : Linked Y T y y') : ∃ γ : Path (proj y) (proj y'),
    ∀ t, ∃ w ∈ Y, proj w = γ t ∧ ∀ g ∉ T, w g = y g := by
  obtain ⟨r, η, h1, h2, h3, h4, h5⟩ := h
  suffices H : ∀ i ≤ r, JoinedIn (proj '' {w | w ∈ Y ∧ ∀ g ∉ T, w g = y g}) (proj y)
      (proj (η i 1)) by
    obtain ⟨γ, hγ⟩ := H r le_rfl
    subst h4
    refine ⟨γ, fun t => ?_⟩
    obtain ⟨w, hw, hw'⟩ := hγ t
    exact ⟨w, hw.1, hw', hw.2⟩
  have hp : ∀ i ≤ r, JoinedIn (proj '' {w | w ∈ Y ∧ ∀ g ∉ T, w g = y g}) (proj (η i 0))
      (proj (η i 1)) := fun i hi =>
    ⟨⟨⟨fun t => proj (η i t), continuous_proj.comp (h1 i hi)⟩, rfl, rfl⟩,
      fun t => ⟨η i t, h2 i hi t, rfl⟩⟩
  intro i
  induction i with
  | zero => intro hi; simpa [h3] using hp 0 hi
  | succ i ih => intro hi; exact (ih (by omega)).trans (h5 i (by omega) ▸ hp (i + 1) hi)

end Links

end MinimalUpmd

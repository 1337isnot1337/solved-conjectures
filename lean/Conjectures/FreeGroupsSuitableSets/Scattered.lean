import Conjectures.BohrSuitableSets.Space
import Conjectures.FreeGroupsSuitableSets.Thin
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Order.Zorn

/-!
# Theorem 1: a scattered compact space

There is a scattered compact space of cardinality `𝔠` for which neither `F(X)` nor `A(X)` has a
suitable set (`theorem_1`).

The ordinals below `ω₁` are the elements of `Omega1`. A node `node t γ` is the restriction of a
function `t : ω₁ → ω₁` to the ordinals `≤ γ`. In the written proof this is the function `t|_β` for
the successor ordinal `β = γ + 1`.
-/

universe u v

open Set Filter Topology Cardinal
open EGHShelahGraphAvoidance (Omega1 mk_omega1 exists_upper countable_Iio countable_Iic)
open BohrSuitableSets (Limits exists_closure_point exists_ladder)

namespace FreeGroupsSuitableSets

/-! ## Recursion on `ω₁`, and maximal families -/

/-- Recursive choice along `ω₁`. The condition `R α f` on the value at `α` depends only on the
values of `f` below `α`. -/
theorem exists_recursion {V : Type u} [Nonempty V] {R : Omega1 → (Omega1 → V) → V → Prop}
    (hR : ∀ α f g v, (∀ β < α, f β = g β) → R α f v → R α g v)
    (hstep : ∀ α f, (∀ β < α, R β f (f β)) → ∃ v, R α f v) :
    ∃ f : Omega1 → V, ∀ α, R α f (f α) := by
  classical
  let ext (α : Omega1) (ih : ∀ β, β < α → V) : Omega1 → V := fun β =>
    if h : β < α then ih β h else Classical.arbitrary V
  let step (α : Omega1) (ih : ∀ β, β < α → V) : V :=
    if h : ∃ v, R α (ext α ih) v then h.choose else Classical.arbitrary V
  let f : Omega1 → V := (wellFounded_lt (α := Omega1)).fix step
  have hf α : f α = step α fun β _ => f β := (wellFounded_lt (α := Omega1)).fix_eq step α
  have hext α β (h : β < α) : ext α (fun β _ => f β) β = f β := dite_eq_left h
  refine ⟨f, fun α => ?_⟩
  induction α using WellFoundedLT.induction with
  | ind α ih =>
  have h1 : ∃ v, R α (ext α fun β _ => f β) v := hstep α _ fun β hβ => by
    rw [hext α β hβ]
    exact hR β f _ _ (fun γ hγ => (hext α γ (hγ.trans hβ)).symm) (ih β hβ)
  have h2 : f α = h1.choose := (hf α).trans (dite_eq_left h1)
  rw [h2]
  exact hR α _ f _ (hext α) h1.choose_spec

/-- In every class of infinite sets there is a maximal family with pairwise finite
intersections. -/
theorem exists_maximal_family {N : Type u} (C : Set (Set N)) (hC : ∀ A ∈ C, A.Infinite) :
    ∃ F ⊆ C, F.Pairwise (fun A B => (A ∩ B).Finite) ∧
      ∀ A₀ ∈ C, ∃ A ∈ F, (A ∩ A₀).Infinite := by
  obtain ⟨F, hF⟩ := zorn_subset {F : Set (Set N) | F ⊆ C ∧ F.Pairwise fun A B => (A ∩ B).Finite}
    fun c hc hchain => ⟨⋃₀ c, ⟨sUnion_subset fun F hF => (hc hF).1,
      (pairwise_sUnion hchain.directedOn).2 fun F hF => (hc hF).2⟩, fun F hF =>
        subset_sUnion_of_mem hF⟩
  refine ⟨F, hF.prop.1, hF.prop.2, fun A₀ hA₀ => ?_⟩
  by_contra! h
  have h1 : insert A₀ F ⊆ F := hF.le_of_ge ⟨insert_subset hA₀ hF.prop.1,
    hF.prop.2.insert fun A hA _ => ⟨inter_comm A A₀ ▸ h A hA, h A hA⟩⟩ (subset_insert _ _)
  have h2 := h A₀ (h1 (mem_insert _ _))
  rw [inter_self] at h2
  exact hC A₀ hA₀ h2

/-! ## The tree -/

/-- The nodes: functions `{β | β ≤ γ} → ω₁` with `γ < ω₁`. -/
abbrev Node : Type := Σ γ : Omega1, Iic γ → Omega1

/-- The restriction of `t` to the ordinals `≤ γ`. -/
def node (t : Omega1 → Omega1) (γ : Omega1) : Node := ⟨γ, fun x => t x⟩

theorem node_eq_iff {t t' : Omega1 → Omega1} {γ γ' : Omega1} :
    node t γ = node t' γ' ↔ γ = γ' ∧ ∀ β ≤ γ, t β = t' β := by
  constructor
  · intro h
    obtain rfl : γ = γ' := congrArg Sigma.fst h
    refine ⟨rfl, fun β hβ => ?_⟩
    have h1 := eq_of_heq (Sigma.mk.inj h).2
    exact congrFun h1 ⟨β, hβ⟩
  · rintro ⟨rfl, h⟩
    exact congrArg (Sigma.mk γ) (funext fun x => h x x.2)

/-- `B` is a countably infinite set of ordinals in which every initial segment is finite. So its
order type is `ω`. -/
def IsLadder (B : Set Omega1) : Prop :=
  B.Infinite ∧ B.Countable ∧ ∀ γ ∈ B, (B ∩ Iic γ).Finite

/-- The sets `{t|_β : β ∈ B}` for functions `t` and sets `B` of order type `ω`. -/
def branches : Set (Set Node) := {A | ∃ t B, IsLadder B ∧ A = node t '' B}

theorem node_injective (t : Omega1 → Omega1) : Function.Injective (node t) :=
  fun _ _ h => (node_eq_iff.1 h).1

theorem infinite_of_mem_branches {A : Set Node} (hA : A ∈ branches) : A.Infinite := by
  obtain ⟨t, B, hB, rfl⟩ := hA
  exact hB.1.image (node_injective t).injOn

theorem countable_of_mem_branches {A : Set Node} (hA : A ∈ branches) : A.Countable := by
  obtain ⟨t, B, hB, rfl⟩ := hA
  exact hB.2.1.image _

/-- The family `𝒜`: a maximal family with pairwise finite intersections of sets from `branches`. -/
def treeFamily : Set (Set Node) :=
  (exists_maximal_family branches fun _ => infinite_of_mem_branches).choose

theorem treeFamily_subset : treeFamily ⊆ branches :=
  (exists_maximal_family branches fun _ => infinite_of_mem_branches).choose_spec.1

theorem treeFamily_pairwise : treeFamily.Pairwise fun A B => (A ∩ B).Finite :=
  (exists_maximal_family branches fun _ => infinite_of_mem_branches).choose_spec.2.1

theorem treeFamily_maximal : ∀ A₀ ∈ branches, ∃ A ∈ treeFamily, (A ∩ A₀).Infinite :=
  (exists_maximal_family branches fun _ => infinite_of_mem_branches).choose_spec.2.2

/-- The space `X(N, 𝒜)` of Theorem 1. -/
abbrev TreeSpace : Type := ADSpace (fun A : treeFamily => (A : Set Node))

instance : CompactSpace TreeSpace := ADSpace.compactSpace fun A B hAB =>
  treeFamily_pairwise A.2 B.2 fun h => hAB (Subtype.ext h)

/-! ## The space has no thin set -/

/-- The elements of a thin set with a nonzero coefficient at an isolated point. -/
theorem countable_coeff_iso {N : Type u} {I : Type v} {A : I → Set N}
    {S : ℕ → Set (FreeTopAbGroup (ADSpace A))} (hS : IsThin S) (q : N) :
    {s | s ∈ ⋃ n, S n ∧ s.coeff (.iso q) ≠ 0}.Countable ∧
      {s | s ∈ ⋃ n, S n ∧ s.coeff (.iso q) ≠ 0}.Nonempty := by
  have h := (lemma_2 hS (ADSpace.isClopen_base (.inl q)) ⟨.iso q, rfl⟩).2
  have h1 (s : FreeTopAbGroup (ADSpace A)) : chi (ADSpace.base (.inl q)) s = s.coeff (.iso q) :=
    chi_eq rfl fun x hx hne => (hne hx).elim
  simpa only [h1] using h

theorem not_countable_omega1 : ¬ (univ : Set Omega1).Countable := fun h => by
  obtain ⟨b, hb⟩ := exists_upper univ h
  exact lt_irrefl b (hb b (mem_univ b))

/-- The branch: no element of `S` has nonzero coefficients at two of the points `node b β`. -/
theorem exists_branch {S : ℕ → Set (FreeTopAbGroup TreeSpace)} (hS : IsThin S) :
    ∃ b : Omega1 → Omega1, ∀ β γ, β ≠ γ → ∀ s ∈ ⋃ n, S n,
      s.coeff (.iso (node b β)) ≠ 0 → s.coeff (.iso (node b γ)) = 0 := by
  classical
  let R : Omega1 → (Omega1 → Omega1) → Omega1 → Prop := fun α f v => ∀ β < α, ∀ s ∈ ⋃ n, S n,
    s.coeff (.iso (node f β)) ≠ 0 → s.coeff (.iso (node (Function.update f α v) α)) = 0
  obtain ⟨b, hb⟩ := exists_recursion (R := R) (fun α f g v hfg h β hβ s hs h1 => by
    have h2 : node g β = node f β := node_eq_iff.2 ⟨rfl, fun γ hγ => (hfg γ (hγ.trans_lt hβ)).symm⟩
    have h3 : node (Function.update g α v) α = node (Function.update f α v) α :=
      node_eq_iff.2 ⟨rfl, fun γ hγ => by
        rcases hγ.eq_or_lt with rfl | hγ
        · simp
        · rw [Function.update_of_ne hγ.ne, Function.update_of_ne hγ.ne, hfg γ hγ]⟩
    rw [h3]
    exact h β hβ s hs (h2 ▸ h1)) fun α f _ => by
    let Z : Set TreeSpace := ⋃ β ∈ Iio α, ⋃ s ∈ {s | s ∈ ⋃ n, S n ∧
      s.coeff (.iso (node f β)) ≠ 0}, (s.coeff.support : Set TreeSpace)
    have hZ : Z.Countable := (countable_Iio α).biUnion fun β _ =>
      (countable_coeff_iso hS _).1.biUnion fun s _ => s.coeff.support.finite_toSet.countable
    have hinj : Function.Injective fun v =>
        (ADSpace.iso (node (Function.update f α v) α) : TreeSpace) := fun v v' h => by
      have := (node_eq_iff.1 (ADSpace.iso_injective h)).2 α le_rfl
      simpa using this
    obtain ⟨v, hv⟩ : ∃ v, (ADSpace.iso (node (Function.update f α v) α) : TreeSpace) ∉ Z := by
      by_contra! h
      exact not_countable_omega1 ((hZ.preimage hinj).mono fun v _ => h v)
    refine ⟨v, fun β hβ s hs h1 => ?_⟩
    by_contra h2
    exact hv (mem_biUnion (x := β) hβ (mem_biUnion (x := s) ⟨hs, h1⟩
      (Finsupp.mem_support_iff.2 h2)))
  have h1 (β γ : Omega1) (h : β < γ) (s) (hs : s ∈ ⋃ n, S n)
      (h2 : s.coeff (.iso (node b β)) ≠ 0) : s.coeff (.iso (node b γ)) = 0 := by
    have := hb γ β h s hs h2
    rwa [Function.update_eq_self] at this
  refine ⟨b, fun β γ hne s hs h2 => ?_⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact h1 β γ h s hs h2
  · by_contra h3
    exact h2 (h1 γ β h s hs h3)

/-- The space of Theorem 1 has no thin set. -/
theorem not_isThin_treeSpace (S : ℕ → Set (FreeTopAbGroup TreeSpace)) : ¬ IsThin S := by
  intro hS
  obtain ⟨b, hb⟩ := exists_branch hS
  choose s hs using fun β => (countable_coeff_iso hS (node b β)).2
  have hsinj : Function.Injective s := fun β γ h => by
    by_contra hne
    exact (hs γ).2 (hb β γ hne (s γ) (hs γ).1 (h ▸ (hs β).2))
  obtain ⟨n, hn⟩ : ∃ n, ¬ {β | s β ∈ S n}.Countable := by
    by_contra! h
    refine not_countable_omega1 ((countable_iUnion h).mono fun β _ => ?_)
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hs β).1
    exact mem_iUnion.2 ⟨n, hn⟩
  have hg (β : Omega1) : ∃ ζ, ∀ A : treeFamily, (s β).coeff (.lim A) ≠ 0 →
      ∀ q ∈ (A : Set Node), q.1 < ζ := by
    let F : Set treeFamily := ADSpace.lim ⁻¹' ((s β).coeff.support : Set TreeSpace)
    have hF : F.Finite := (s β).coeff.support.finite_toSet.preimage ADSpace.lim_injective.injOn
    obtain ⟨ζ, hζ⟩ := exists_upper (⋃ A ∈ F, Sigma.fst '' (A : Set Node))
      (hF.countable.biUnion fun A _ => (countable_of_mem_branches (treeFamily_subset A.2)).image _)
    exact ⟨ζ, fun A hA q hq => hζ _ (mem_biUnion (x := A) (Finsupp.mem_support_iff.2 hA)
      ⟨q, hq, rfl⟩)⟩
  choose g hg using hg
  have hj (β : Omega1) : ∃ γ ∈ {β | s β ∈ S n}, β < γ := by
    by_contra! h
    exact hn ((countable_Iic β).mono h)
  choose j hjJ hj using hj
  obtain ⟨x₀⟩ : Nonempty Omega1 := inferInstance
  obtain ⟨l, hl, -, hcl⟩ := exists_closure_point (fun β => max (g β) (j β)) x₀
  obtain ⟨L, hLl, hL, hLf⟩ := exists_ladder ⟨l, hl⟩
  have hB₀l : ∀ β ∈ j '' L, β < l := by
    rintro _ ⟨β, hβ, rfl⟩
    exact (le_max_right _ _).trans_lt (hcl β (hLl hβ))
  have hB₀f (γ : Omega1) (hγ : γ < l) : (j '' L ∩ Iic γ).Finite := by
    refine ((hLf γ hγ).image j).subset ?_
    rintro _ ⟨⟨β, hβ, rfl⟩, h⟩
    exact ⟨β, ⟨hβ, (hj β).le.trans h⟩, rfl⟩
  have hB₀ : IsLadder (j '' L) := by
    refine ⟨fun hf => ?_, ((countable_Iio l).mono hLl).image j, fun γ hγ => hB₀f γ (hB₀l γ hγ)⟩
    obtain ⟨m, hm, hmax⟩ := hf.exists_maximal (hL.nonempty.image j)
    refine hL ((hLf m (hB₀l m hm)).subset fun β hβ => ⟨hβ, (hj β).le.trans ?_⟩)
    exact (le_total (j β) m).elim id fun h => hmax ⟨β, hβ, rfl⟩ h
  obtain ⟨A, hA, hinf⟩ := treeFamily_maximal _ ⟨b, _, hB₀, rfl⟩
  let Q : Set Omega1 := {β | β ∈ j '' L ∧ node b β ∈ A}
  have hQ : Q.Infinite := fun h => hinf ((h.image (node b)).subset (by
    rintro _ ⟨h1, β, hβ, rfl⟩
    exact ⟨β, ⟨hβ, h1⟩, rfl⟩))
  obtain ⟨t, B, hB, hAB⟩ := treeFamily_subset hA
  have hchi (β : Omega1) (hβ : β ∈ Q) :
      chi (ADSpace.base (.inr ⟨A, hA⟩)) (s β) = (s β).coeff (.iso (node b β)) := by
    refine chi_eq (ADSpace.iso_mem_base_inr.2 hβ.2) fun x hx hne => ?_
    by_contra h0
    rcases hx with rfl | ⟨q, hq, rfl⟩
    · refine hQ ((hB₀f (g β) ((le_max_left _ _).trans_lt (hcl β (hB₀l β hβ.1)))).subset
        fun γ hγ => ⟨hγ.1, ?_⟩)
      exact (hg β ⟨A, hA⟩ h0 _ hγ.2).le
    · change q ∈ A at hq
      rw [hAB] at hq
      obtain ⟨γ, hγ, rfl⟩ := hq
      obtain ⟨β', hβ', hle⟩ : ∃ β' ∈ Q, γ ≤ β' := by
        by_contra! h
        refine hQ ((hB.2.2 γ hγ).subset fun β' h' => ⟨?_, (h β' h').le⟩)
        have h1 := h'.2
        rw [hAB] at h1
        obtain ⟨γ', h2, h3⟩ := h1
        exact (node_eq_iff.1 h3).1 ▸ h2
      have h1 := hβ'.2
      rw [hAB] at h1
      obtain ⟨γ', -, h3⟩ := h1
      obtain ⟨rfl, h4⟩ := node_eq_iff.1 h3
      have h5 : node t γ = node b γ := node_eq_iff.2 ⟨rfl, fun δ hδ => h4 δ (hδ.trans hle)⟩
      rw [h5] at h0 hne
      exact h0 (hb β γ (fun h => hne (h ▸ rfl)) (s β) (hs β).1 (hs β).2)
  refine hQ (Finite.of_finite_image (((lemma_2 hS (ADSpace.isClopen_base (.inr ⟨A, hA⟩))
    ⟨_, .inl rfl⟩).1 n).subset ?_) hsinj.injOn)
  rintro _ ⟨β, hβ, rfl⟩
  refine ⟨?_, by rw [hchi β hβ]; exact (hs β).2⟩
  obtain ⟨γ, -, rfl⟩ := hβ.1
  exact hjJ γ

/-! ## The cardinality -/

instance : Infinite Omega1 := infinite_iff.2 (mk_omega1 ▸ aleph0_le_aleph 1)

theorem mk_node : #Node = 𝔠 := by
  have h1 : ℵ₁ ≤ 𝔠 := aleph_one_le_continuum
  refine le_antisymm ?_ ?_
  · rw [mk_sigma]
    refine (sum_le_mk_mul_iSup _).trans ?_
    rw [mk_omega1]
    refine mul_le_of_le aleph0_le_continuum h1 (ciSup_le' fun γ => ?_)
    rw [← power_def, mk_omega1]
    calc ℵ₁ ^ #(Iic γ) ≤ 𝔠 ^ ℵ₀ := (power_le_power_right h1).trans
          (power_le_power_left continuum_ne_zero (le_aleph0_iff_set_countable.2 (countable_Iic γ)))
      _ = 𝔠 := continuum_power_aleph0
  · obtain ⟨e⟩ : Nonempty (ℕ ↪ Omega1) := ⟨Infinite.natEmbedding _⟩
    obtain ⟨γ, hγ⟩ := exists_upper (range e) (countable_range e)
    obtain ⟨a, b, hab⟩ := exists_pair_ne Omega1
    classical
    let φ : Set ℕ → Node := fun T => node (fun β => if β ∈ e '' T then a else b) γ
    have hφ : Function.Injective φ := fun T T' h => by
      ext n
      have h1 := (node_eq_iff.1 h).2 (e n) (hγ _ (mem_range_self n)).le
      simp only [e.injective.mem_set_image] at h1
      by_cases h2 : n ∈ T <;> by_cases h3 : n ∈ T' <;> simp [h2, h3, hab, hab.symm] at h1 ⊢
    rw [← mk_set_nat]
    exact mk_le_of_injective hφ

theorem mk_treeSpace : #TreeSpace = 𝔠 := by
  have h1 : #treeFamily ≤ 𝔠 := by
    have h2 : treeFamily ⊆ range (range : (ℕ → Node) → Set Node) := fun A hA =>
      have hA := treeFamily_subset hA
      ((countable_of_mem_branches hA).exists_eq_range
        (infinite_of_mem_branches hA).nonempty).imp fun _ h => h.symm
    refine (mk_le_mk_of_subset h2).trans (mk_range_le.trans ?_)
    rw [← power_def, mk_node, mk_nat, continuum_power_aleph0]
  change #(Option (Node ⊕ treeFamily)) = 𝔠
  rw [mk_option, mk_sum, lift_id, lift_id, mk_node, add_eq_left aleph0_le_continuum h1,
    add_one_eq aleph0_le_continuum]

/-- **Theorem 1.** There is a scattered compact Hausdorff space `X` of cardinality `𝔠` whose third
Cantor–Bendixson derivative is empty, such that neither `F(X)` nor `A(X)` has a suitable set. -/
theorem theorem_1 : ∃ (X : Type) (_ : TopologicalSpace X), CompactSpace X ∧ T2Space X ∧
    IsScattered X ∧ derivedSet (derivedSet (derivedSet (univ : Set X))) = ∅ ∧ #X = 𝔠 ∧
      (¬ ∃ S : Set (FreeTopGroup X), IsSuitable S) ∧
        ¬ ∃ S : Set (FreeTopAbGroup X), IsSuitable S := by
  refine ⟨TreeSpace, inferInstance, inferInstance, inferInstance,
    isScattered_of_derivedSet ADSpace.derivedSet_three, ADSpace.derivedSet_three, mk_treeSpace,
    fun h => ?_, fun h => ?_⟩
  · obtain ⟨S, hS⟩ := lemma_1 (.inl h)
    exact not_isThin_treeSpace S hS
  · obtain ⟨S, hS⟩ := lemma_1 (.inr h)
    exact not_isThin_treeSpace S hS

end FreeGroupsSuitableSets

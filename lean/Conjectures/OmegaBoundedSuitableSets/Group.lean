import Conjectures.OmegaBoundedSuitableSets.Sequence
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Finsupp.Encodable
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The group `G`

For a family `e` of functions `e α : α → ω`, `spanB e` is the subspace of `𝔽₂^(ω₁ × ω)` spanned by
the indicator functions of points and by the graphs of all `e α` with `α` a nonzero limit ordinal.
`groupG e` is the group of all linear functionals on `spanB e` that depend only on the values below
some `α < ω₁`.

* `no_convergent`: for coherent finite-to-one functions, no set in `groupG e` converges to `0` and
  separates the points of `spanB e`;
* `exists_extension`: a functional in `groupG e` with prescribed values at the points.
-/

open Set EGHShelahGraphAvoidance

namespace OmegaBoundedSuitableSets

/-- The vector space `𝔽₂^(ω₁ × ω)`. -/
abbrev Fn : Type := Omega1 × ℕ → ZMod 2

theorem zmod_two_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

theorem eq_one_of_ne_zero {x : ZMod 2} (h : x ≠ 0) : x = 1 := (zmod_two_cases x).resolve_left h

theorem add_self_eq_zero : ∀ x : ZMod 2, x + x = 0 := by decide

theorem eq_of_add_eq_zero : ∀ {x y : ZMod 2}, x + y = 0 → x = y := by decide

theorem fn_add_self (f : Fn) : f + f = 0 := funext fun _ => add_self_eq_zero _

/-- The indicator function of the point `i`. -/
noncomputable def pt (i : Omega1 × ℕ) : Fn := by
  classical exact Pi.single i 1

theorem pt_self (i : Omega1 × ℕ) : pt i i = 1 := by simp [pt]

theorem pt_of_ne {i j : Omega1 × ℕ} (h : j ≠ i) : pt i j = 0 := by simp [pt, h]

/-- A function with finite support is in the span of the indicators of the points in its
support. -/
theorem mem_span_pt {f : Fn} (hf : {i | f i ≠ 0}.Finite) :
    f ∈ Submodule.span (ZMod 2) (pt '' {i | f i ≠ 0}) := by
  classical
  have h : f = ∑ i ∈ hf.toFinset, f i • pt i := by
    funext j
    rw [Finset.sum_apply]
    by_cases hj : f j = 0
    · rw [hj, Finset.sum_eq_zero]
      intro i hi
      have : j ≠ i := by
        rintro rfl
        simp [hj] at hi
      simp [pt_of_ne this]
    · rw [Finset.sum_eq_single j]
      · simp [pt_self]
      · intro i _ hi
        simp [pt_of_ne hi.symm]
      · intro h
        simp [hj] at h
  rw [h]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  rw [← h]
  exact ⟨i, by simpa using hi, rfl⟩

/-- Restriction to `α × ω`, extended by `0`. -/
noncomputable def cut (α : Omega1) : Fn →ₗ[ZMod 2] Fn := by
  classical
  exact
  { toFun := fun b i => if i.1 < α then b i else 0
    map_add' := fun b c => by funext i; by_cases h : i.1 < α <;> simp [h]
    map_smul' := fun a b => by funext i; by_cases h : i.1 < α <;> simp [h] }

theorem cut_of_lt {α : Omega1} {i : Omega1 × ℕ} (h : i.1 < α) (b : Fn) : cut α b i = b i := by
  simp [cut, h]

theorem cut_of_le {α : Omega1} {i : Omega1 × ℕ} (h : α ≤ i.1) (b : Fn) : cut α b i = 0 := by
  simp [cut, h.not_gt]

section Graph

variable (e : Omega1 → Omega1 → ℕ)

/-- The indicator function of the graph of `e α : α → ω`. -/
noncomputable def graphFn (α : Omega1) : Fn := by
  classical exact fun i => if i.1 < α ∧ e α i.1 = i.2 then 1 else 0

variable {e}

theorem graphFn_eq_one_iff {α : Omega1} {i : Omega1 × ℕ} :
    graphFn e α i = 1 ↔ i.1 < α ∧ e α i.1 = i.2 := by
  by_cases h : i.1 < α ∧ e α i.1 = i.2
  · simp [graphFn, h]
  · simp only [graphFn, h, ite_false, iff_false]
    exact zero_ne_one

theorem graphFn_of_le {α : Omega1} {i : Omega1 × ℕ} (h : α ≤ i.1) : graphFn e α i = 0 := by
  simp [graphFn, h.not_gt]

theorem graphFn_eq_iff {α β ξ : Omega1} (h1 : ξ < α) (h2 : ξ < β) (n : ℕ) (h : e α ξ = e β ξ) :
    graphFn e α (ξ, n) = graphFn e β (ξ, n) := by
  simp [graphFn, h1, h2, h]

/-- The graphs of `e α` and `e β` differ only at finitely many places below `α ≤ β`. -/
theorem finite_graph_ne (he : IsCoherent e) {α β : Omega1} (h : α ≤ β) :
    {i : Omega1 × ℕ | i.1 < α ∧ graphFn e α i ≠ graphFn e β i}.Finite := by
  rcases h.eq_or_lt with rfl | h
  · exact finite_empty.subset fun i hi => hi.2 rfl
  have hf := he.finite_ne α β h
  refine ((hf.image fun ξ => (ξ, e α ξ)).union (hf.image fun ξ => (ξ, e β ξ))).subset ?_
  rintro ⟨ξ, n⟩ ⟨hξ, hne⟩
  have h1 : e α ξ ≠ e β ξ := fun h' => hne (graphFn_eq_iff hξ (hξ.trans h) n h')
  by_cases hn : e α ξ = n
  · exact .inl ⟨ξ, ⟨hξ, h1⟩, Prod.ext rfl hn⟩
  by_cases hn' : e β ξ = n
  · exact .inr ⟨ξ, ⟨hξ, h1⟩, Prod.ext rfl hn'⟩
  · exact absurd (by simp [graphFn, hn, hn']) hne

variable (e)

/-- The space `B`, spanned by the points and the graphs of `e α` for limit ordinals `α`. -/
noncomputable def spanB : Submodule (ZMod 2) Fn :=
  Submodule.span (ZMod 2) (range pt ∪ graphFn e '' Limits)

/-- The functional `s` on `B` is additive, hence linear, and `s b = 0` for all `b` that vanish
on `α × ω`. -/
def Level (α : Omega1) (s : spanB e → ZMod 2) : Prop :=
  (∀ b c, s (b + c) = s b + s c) ∧ ∀ b : spanB e, (∀ i, i.1 < α → b.1 i = 0) → s b = 0

variable {e}

theorem Level.mono {α β : Omega1} (h : α ≤ β) {s : spanB e → ZMod 2} (hs : Level e α s) :
    Level e β s :=
  ⟨hs.1, fun b hb => hs.2 b fun i hi => hb i (hi.trans_le h)⟩

theorem Level.congr {α : Omega1} {s : spanB e → ZMod 2} (hs : Level e α s) {b c : spanB e}
    (h : ∀ i, i.1 < α → b.1 i = c.1 i) : s b = s c := by
  have h1 := hs.2 (b + c) fun i hi => by
    change b.1 i + c.1 i = 0
    rw [h i hi, add_self_eq_zero]
  rw [hs.1] at h1
  exact eq_of_add_eq_zero h1

variable (e)

/-- The group `G` of all functionals on `B` that depend only on the values below some `α < ω₁`,
as a subgroup of the product `𝔽₂^B`. It carries the topology of pointwise convergence. -/
def groupG : AddSubgroup (spanB e → ZMod 2) where
  carrier := {s | ∃ α, Level e α s}
  zero_mem' := ⟨Classical.arbitrary _, fun _ _ => by simp, fun _ _ => rfl⟩
  add_mem' := by
    rintro s t ⟨α, hs⟩ ⟨β, ht⟩
    have hs := hs.mono (le_max_left α β)
    have ht := ht.mono (le_max_right α β)
    refine ⟨max α β, fun b c => ?_, fun b hb => ?_⟩
    · simp only [Pi.add_apply, hs.1, ht.1]
      abel
    · simp [hs.2 b hb, ht.2 b hb]
  neg_mem' := by
    rintro s ⟨α, hs⟩
    refine ⟨α, fun b c => ?_, fun b hb => ?_⟩
    · simp only [Pi.neg_apply, hs.1, neg_add]
    · simp [hs.2 b hb]

/-- The point `i` as an element of `B`. -/
noncomputable def ptB (i : Omega1 × ℕ) : spanB e :=
  ⟨pt i, Submodule.subset_span (.inl ⟨i, rfl⟩)⟩

/-- The graph of `e α` as an element of `B`. -/
noncomputable def graphB (α : Limits) : spanB e :=
  ⟨graphFn e α, Submodule.subset_span (.inr ⟨α, α.2, rfl⟩)⟩

variable {e}

theorem mem_spanB_of_finite {f : Fn} (hf : {i | f i ≠ 0}.Finite) : f ∈ spanB e :=
  Submodule.span_mono ((image_subset_range _ _).trans subset_union_left) (mem_span_pt hf)

/-- Induction on `B`. -/
theorem spanB_induction {p : spanB e → Prop} (h0 : p 0) (hp : ∀ i, p (ptB e i))
    (hg : ∀ α, p (graphB e α)) (ha : ∀ b c, p b → p c → p (b + c)) (b : spanB e) : p b := by
  obtain ⟨b, hb⟩ := b
  induction hb using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩ | ⟨α, hα, rfl⟩
    · exact hp i
    · exact hg ⟨α, hα⟩
  | zero => exact h0
  | add x y hx hy h1 h2 => exact ha _ _ h1 h2
  | smul a x hx h1 =>
    rcases zmod_two_cases a with rfl | rfl
    · convert h0 using 1
      exact Subtype.ext (zero_smul _ x)
    · convert h1 using 1
      exact Subtype.ext (one_smul _ x)

theorem groupG_map_add (s : groupG e) (b c : spanB e) : s.1 (b + c) = s.1 b + s.1 c :=
  s.2.choose_spec.1 b c

theorem groupG_map_zero (s : groupG e) : s.1 0 = 0 := by
  have h := groupG_map_add s 0 0
  rwa [add_zero, add_self_eq_zero] at h

/-- An element of `G` that vanishes at all points vanishes at every function with finite
support. -/
theorem map_eq_zero_of_finite {s : groupG e} {b : spanB e} (hb : {i | b.1 i ≠ 0}.Finite)
    (hs : ∀ i, b.1 i ≠ 0 → s.1 (ptB e i) = 0) : s.1 b = 0 := by
  let p : spanB e →ₗ[ZMod 2] ZMod 2 := AddMonoidHom.toZModLinearMap 2
    { toFun := s.1, map_zero' := groupG_map_zero s, map_add' := groupG_map_add s }
  have h1 : pt '' {i | b.1 i ≠ 0} ⊆ (LinearMap.ker p).map (spanB e).subtype := by
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨ptB e i, hs i hi, rfl⟩
  obtain ⟨c, hc, hcb⟩ := Submodule.span_le.2 h1 (mem_span_pt hb)
  obtain rfl : c = b := Subtype.ext hcb
  exact hc

/-- The evaluation at `i ∈ ω₁ × ω`, an element of `G`. -/
noncomputable def ev (i : Omega1 × ℕ) : groupG e :=
  ⟨fun b => b.1 i, (exists_gt i.1).choose, fun _ _ => rfl,
    fun _ hb => hb i (exists_gt i.1).choose_spec⟩

/-- `B|_{α × ω}` is countable: countably many elements of `B` have all restrictions. -/
theorem exists_countable_restrict (he : IsCoherent e) (α : Omega1) :
    ∃ D : Set (spanB e), D.Countable ∧ ∀ b : spanB e, ∃ d ∈ D, ∀ i, i.1 < α → b.1 i = d.1 i := by
  obtain ⟨γ, -, hγ⟩ := exists_limit_gt α
  let T : Set Fn := pt '' (Iio α ×ˢ univ) ∪ (fun β => cut α (graphFn e β)) '' Iic γ
  have hT : T.Countable := (((countable_Iio α).prod countable_univ).image _).union
    ((countable_Iic γ).image _)
  have hspan : (Submodule.span (ZMod 2) T : Set Fn).Countable := by
    have := hT.to_subtype
    have h1 : (Submodule.span (ZMod 2) T : Set Fn) ⊆
        range (Finsupp.linearCombination (ZMod 2) ((↑) : T → Fn)) := by
      intro x hx
      exact (Finsupp.mem_span_iff_linearCombination _ _ _).1 hx
    exact (countable_range _).mono h1
  have hmem (b : spanB e) : cut α b.1 ∈ Submodule.span (ZMod 2) T := by
    have hfin (f : Fn) (hf : {i | f i ≠ 0}.Finite) (hα : ∀ i, α ≤ i.1 → f i = 0) :
        f ∈ Submodule.span (ZMod 2) T := by
      refine Submodule.span_mono ?_ (mem_span_pt hf)
      refine (image_mono fun i hi => ?_).trans subset_union_left
      exact ⟨not_le.1 fun h => hi (hα i h), mem_univ _⟩
    induction b using spanB_induction with
    | h0 => simp
    | hp i =>
      refine hfin _ ((finite_singleton i).subset fun j hj => ?_) fun j hj => cut_of_le hj _
      by_contra hne
      rcases lt_or_ge j.1 α with h | h
      · exact hj ((cut_of_lt h _).trans (pt_of_ne hne))
      · exact hj (cut_of_le h _)
    | hg β =>
      rcases le_or_gt β.1 γ with h | h
      · exact Submodule.subset_span (.inr ⟨β, h, rfl⟩)
      · have h1 : cut α (graphFn e β) =
            cut α (graphFn e γ) + cut α (graphFn e γ + graphFn e β) := by
          rw [map_add, ← add_assoc, fn_add_self, zero_add]
        change cut α (graphFn e β) ∈ _
        rw [h1]
        refine Submodule.add_mem _ (Submodule.subset_span (.inr ⟨γ, le_refl γ, rfl⟩))
          (hfin _ ((finite_graph_ne he h.le).subset fun j hj => ?_) fun j hj => cut_of_le hj _)
        rcases lt_or_ge j.1 α with h2 | h2
        · refine ⟨h2.trans hγ, fun h3 => hj ?_⟩
          rw [cut_of_lt h2, Pi.add_apply, h3, add_self_eq_zero]
        · exact absurd (cut_of_le h2 _) hj
    | ha b c hb hc =>
      change cut α (b.1 + c.1) ∈ _
      rw [map_add]
      exact Submodule.add_mem _ hb hc
  have hc : (range fun b : spanB e => cut α b.1).Countable :=
    hspan.mono (range_subset_iff.2 hmem)
  have := hc.to_subtype
  choose g hg using fun x : range fun b : spanB e => cut α b.1 => x.2
  refine ⟨range g, countable_range g, fun b => ⟨g ⟨_, b, rfl⟩, ⟨_, rfl⟩, fun i hi => ?_⟩⟩
  have h : cut α (g ⟨_, b, rfl⟩).1 i = cut α b.1 i := congrFun (hg ⟨_, b, rfl⟩) i
  rw [cut_of_lt hi, cut_of_lt hi] at h
  exact h.symm

/-! ### No set converges to `0` and separates the points of `B` -/

/-- Finitely many functionals, each of them determined below some `β < α`, are determined below a
common `β < α`. -/
theorem exists_common_level {α : Omega1} (hα : α ∈ Limits) {F : Set (groupG e)} (hF : F.Finite)
    (h : ∀ s ∈ F, ∃ β < α, Level e β s.1) : ∃ β < α, ∀ s ∈ F, Level e β s.1 := by
  induction F, hF using Set.Finite.induction_on with
  | empty =>
    obtain ⟨β, hβ⟩ := exists_lt_of_mem_limits hα
    exact ⟨β, hβ, fun s hs => absurd hs (notMem_empty s)⟩
  | @insert a F _ _ ih =>
    obtain ⟨β, hβ, h1⟩ := ih fun s hs => h s (mem_insert_of_mem _ hs)
    obtain ⟨γ, hγ, h2⟩ := h a (mem_insert _ _)
    refine ⟨max β γ, max_lt hβ hγ, fun s hs => ?_⟩
    rcases hs with rfl | hs
    · exact h2.mono (le_max_right _ _)
    · exact (h1 s hs).mono (le_max_left _ _)

/-- The core of the proof. There is no set `S ⊆ G` such that every `b ∈ B` satisfies `s b = 1` for
only finitely many `s ∈ S`, and every `b ≠ 0` for at least one. -/
theorem no_convergent (he : IsCoherent e) (S : Set (groupG e))
    (ha : ∀ b, {s ∈ S | s.1 b = 1}.Finite) (hb : ∀ b, b ≠ 0 → ∃ s ∈ S, s.1 b = 1) : False := by
  -- `S ∩ G_α` is countable.
  have hcount (α : Omega1) : {s ∈ S | Level e α s.1}.Countable := by
    obtain ⟨D, hD, h⟩ := exists_countable_restrict he α
    refine ((countable_singleton 0).union (hD.biUnion fun d _ => (ha d).countable)).mono ?_
    rintro s ⟨hs, hl⟩
    by_cases h0 : s = 0
    · exact .inl h0
    · obtain ⟨b, hb⟩ : ∃ b, s.1 b ≠ 0 := by
        by_contra! hc
        exact h0 (Subtype.ext (funext hc))
      obtain ⟨d, hd, hbd⟩ := h b
      refine .inr (mem_biUnion hd ⟨hs, ?_⟩)
      rw [← hl.congr hbd]
      exact eq_one_of_ne_zero hb
  -- `P α` is the property (1) in the proof, and `F α` the finite set of functionals from below
  -- `α` that see the graph of `e α`.
  let P : Omega1 → Prop := fun α =>
    ∀ s ∈ S, ∀ i, i.1 < α → s.1 (ptB e i) = 1 → ∃ β < α, Level e β s.1
  let F : Limits → Set (groupG e) := fun α =>
    {s ∈ S | (∃ β < α.1, Level e β s.1) ∧ s.1 (graphB e α) = 1}
  -- One finite set `F₀` is equal to `F α` for unboundedly many `α`.
  have hF₀ : ∃ F₀, ∀ x, ∃ α : Limits, x < α.1 ∧ P α.1 ∧ F α = F₀ := by
    by_contra! hc
    choose u hu using hc
    have h1 (β : Omega1) : ∃ z, ∀ T : Set (groupG e), T.Finite →
        T ⊆ {s ∈ S | Level e β s.1} → u T < z := by
      obtain ⟨z, hz⟩ := exists_upper _ ((countable_ofPred_finite_subset (hcount β)).image u)
      exact ⟨z, fun T h1 h2 => hz _ ⟨T, ⟨h1, h2⟩, rfl⟩⟩
    have h2 (ξ : Omega1) : ∃ z, ∀ s ∈ S, ∀ n, s.1 (ptB e (ξ, n)) = 1 → Level e z s.1 := by
      choose l hl using fun s : groupG e => s.2
      obtain ⟨z, hz⟩ := exists_upper _
        ((countable_iUnion fun n => (ha (ptB e (ξ, n))).countable).image l)
      exact ⟨z, fun s hs n hn => (hl s).mono (hz _ ⟨s, mem_iUnion.2 ⟨n, hs, hn⟩, rfl⟩).le⟩
    choose h1 hh1 using h1
    choose h2 hh2 using h2
    obtain ⟨α, hα, -, hcl⟩ := exists_closure_point (fun x => max (h1 x) (h2 x))
      (Classical.arbitrary _)
    have hP : P α := fun s hs i hi h =>
      ⟨h2 i.1, (le_max_right _ _).trans_lt (hcl _ hi), hh2 _ s hs i.2 h⟩
    have hfin : (F ⟨α, hα⟩).Finite := (ha (graphB e ⟨α, hα⟩)).subset fun s hs => ⟨hs.1, hs.2.2⟩
    obtain ⟨β, hβ, h⟩ := exists_common_level hα hfin fun s hs => hs.2.1
    have h3 := hh1 β _ hfin fun s hs => ⟨hs.1, h s hs⟩
    exact hu (F ⟨α, hα⟩) ⟨α, hα⟩ (h3.trans ((le_max_left _ _).trans_lt (hcl β hβ))) hP rfl
  obtain ⟨F₀, hF₀⟩ := hF₀
  refine not_agree_unbounded he (E := {α | ∃ h : α ∈ Limits, P α ∧ F ⟨α, h⟩ = F₀}) (fun x => ?_) ?_
  · obtain ⟨α, h1, h2, h3⟩ := hF₀ x
    exact ⟨α.1, ⟨α.2, h2, h3⟩, h1⟩
  rintro α ⟨hα, hPα, hFα⟩ α' ⟨hα', -, hFα'⟩ hlt ξ hξ
  -- `h` is the sum of the points of `α × ω` at which the two graphs differ.
  have hfin : {i | cut α (graphFn e α + graphFn e α') i ≠ 0}.Finite := by
    refine (finite_graph_ne he hlt.le).subset fun i hi => ?_
    rcases lt_or_ge i.1 α with h | h
    · refine ⟨h, fun h3 => hi ?_⟩
      rw [cut_of_lt h, Pi.add_apply, h3, add_self_eq_zero]
    · exact absurd (cut_of_le h _) hi
  let h : spanB e := ⟨_, mem_spanB_of_finite hfin⟩
  have hs0 (s : groupG e) (hs : s ∈ S) : s.1 h = 0 := by
    by_cases hl : ∃ β < α, Level e β s.1
    · obtain ⟨β, hβ, hl⟩ := hl
      have h1 : s.1 h = s.1 (graphB e ⟨α, hα⟩ + graphB e ⟨α', hα'⟩) :=
        (hl.mono hβ.le).congr fun i hi => cut_of_lt hi _
      have h2 : s.1 (graphB e ⟨α, hα⟩) = 1 ↔ s.1 (graphB e ⟨α', hα'⟩) = 1 := by
        have h3 : s ∈ F ⟨α, hα⟩ ↔ s ∈ F ⟨α', hα'⟩ := by rw [hFα, hFα']
        exact ⟨fun h4 => (h3.1 ⟨hs, ⟨β, hβ, hl⟩, h4⟩).2.2,
          fun h4 => (h3.2 ⟨hs, ⟨β, hβ.trans hlt, hl⟩, h4⟩).2.2⟩
      rw [h1, groupG_map_add]
      rcases zmod_two_cases (s.1 (graphB e ⟨α, hα⟩)) with h4 | h4
      · rcases zmod_two_cases (s.1 (graphB e ⟨α', hα'⟩)) with h5 | h5
        · rw [h4, h5, add_zero]
        · exact absurd (h4.symm.trans (h2.2 h5)) zero_ne_one
      · rw [h4, h2.1 h4, add_self_eq_zero]
    · refine map_eq_zero_of_finite hfin fun i hi => ?_
      by_contra hne
      refine hl (hPα s hs i ?_ (eq_one_of_ne_zero hne))
      exact not_le.1 fun h => hi (cut_of_le h _)
  have h0 : h = 0 := by
    by_contra hne
    obtain ⟨s, hs, h1⟩ := hb h hne
    exact zero_ne_one ((hs0 s hs).symm.trans h1)
  have h1 : cut α (graphFn e α + graphFn e α') (ξ, e α ξ) = 0 :=
    congrFun (congrArg Subtype.val h0) _
  rw [cut_of_lt hξ, Pi.add_apply, graphFn_eq_one_iff.2 ⟨hξ, rfl⟩] at h1
  exact (graphFn_eq_one_iff.1 (eq_of_add_eq_zero h1).symm).2

/-! ### Functionals with prescribed values at the points -/

theorem exists_support_le (b : spanB e) : ∃ α, ∀ i, α ≤ i.1 → b.1 i = 0 := by
  induction b using spanB_induction with
  | h0 => exact ⟨Classical.arbitrary _, fun _ _ => rfl⟩
  | hp i =>
    obtain ⟨α, hα⟩ := exists_gt i.1
    exact ⟨α, fun j hj => pt_of_ne fun h => (h ▸ hj).not_gt hα⟩
  | hg α => exact ⟨α, fun i hi => graphFn_of_le hi⟩
  | ha b c hb hc =>
    obtain ⟨α, hα⟩ := hb
    obtain ⟨β, hβ⟩ := hc
    refine ⟨max α β, fun i hi => ?_⟩
    change b.1 i + c.1 i = 0
    rw [hα i ((le_max_left _ _).trans hi), hβ i ((le_max_right _ _).trans hi), add_zero]

/-- A functional that vanishes on the kernel of `f` factors through `f`. -/
theorem exists_factor {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (f : V →ₗ[K] W) (φ : V →ₗ[K] K) (h : ∀ v, f v = 0 → φ v = 0) :
    ∃ ψ : W →ₗ[K] K, ∀ v, ψ (f v) = φ v := by
  obtain ⟨ψ, hψ⟩ := (LinearMap.range_dualMap_eq_dualAnnihilator_ker f).ge
    ((Submodule.mem_dualAnnihilator φ).2 h)
  exact ⟨ψ, LinearMap.congr_fun hψ⟩

/-- For every finite `F ⊆ B` there is a finite set `J` of points such that every `σ` with bounded
support that vanishes on `J` is given by an element of `G` that vanishes on `F`. For `F = ∅` one can
take `J = ∅`. -/
theorem exists_extension {F : Set (spanB e)} (hF : F.Finite) :
    ∃ J : Set (Omega1 × ℕ), J.Finite ∧ (F = ∅ → J = ∅) ∧ ∀ σ : Fn, (∃ α, ∀ i, α ≤ i.1 → σ i = 0) →
      (∀ i ∈ J, σ i = 0) → ∃ s : groupG e, (∀ b ∈ F, s.1 b = 0) ∧ ∀ i, s.1 (ptB e i) = σ i := by
  let L : Submodule (ZMod 2) Fn := Submodule.span (ZMod 2) (Subtype.val '' F)
  have hFi : (Subtype.val '' F : Set Fn).Finite := hF.image _
  have : Module.Finite (ZMod 2) L := .span_of_finite _ hFi
  have hL : Finite L := Module.finite_of_finite (ZMod 2)
  refine ⟨⋃ f ∈ {f | f ∈ L ∧ {i | f i ≠ 0}.Finite}, {i | f i ≠ 0},
    ((toFinite (L : Set Fn)).subset fun f hf => hf.1).biUnion fun f hf => hf.2, ?_, ?_⟩
  · rintro rfl
    refine eq_empty_of_forall_notMem fun i hi => ?_
    obtain ⟨f, ⟨hf, -⟩, hi⟩ := mem_iUnion₂.1 hi
    have hf : f = 0 := by simpa [L] using hf
    exact hi (congrFun hf i)
  rintro σ ⟨α, hα⟩ hJ
  -- a common bound `γ` of all supports
  choose l hl using exists_support_le (e := e)
  have hc : (insert α (l '' F)).Countable := (hF.image l).countable.insert α
  obtain ⟨γ, hγ⟩ := exists_upper _ hc
  -- a linear functional on all functions
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (Fn ⧸ L) →ₗ[ZMod 2] ZMod 2, ∀ h : Omega1 × ℕ →₀ ZMod 2,
      ψ (L.mkQ (h : Fn)) = Finsupp.linearCombination (ZMod 2) σ h := by
    refine exists_factor (L.mkQ ∘ₗ Finsupp.lcoeFun) (Finsupp.linearCombination (ZMod 2) σ)
      fun h hh => ?_
    have hh : (h : Fn) ∈ L := (Submodule.Quotient.mk_eq_zero L).1 hh
    rw [Finsupp.linearCombination_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    have : σ i = 0 := hJ i (mem_biUnion (x := (h : Fn)) ⟨hh,
      h.support.finite_toSet.subset fun j hj => Finsupp.mem_support_iff.2 hj⟩
      (Finsupp.mem_support_iff.1 hi))
    change h i • σ i = 0
    rw [this, smul_zero]
  refine ⟨⟨fun b => ψ (L.mkQ (cut γ b.1)), γ, fun b c => ?_, fun b hb => ?_⟩, fun b hb => ?_,
    fun i => ?_⟩
  · change ψ (L.mkQ (cut γ (b.1 + c.1))) = _
    rw [map_add, map_add, map_add]
  · have : cut γ b.1 = 0 := by
      funext i
      rcases lt_or_ge i.1 γ with h | h
      · rw [cut_of_lt h, hb i h, Pi.zero_apply]
      · rw [cut_of_le h, Pi.zero_apply]
    change ψ (L.mkQ (cut γ b.1)) = 0
    rw [this, map_zero, map_zero]
  · have h1 : cut γ b.1 = b.1 := by
      funext i
      rcases lt_or_ge i.1 γ with h | h
      · rw [cut_of_lt h]
      · rw [cut_of_le h, hl b i ((hγ _ (mem_insert_of_mem _ ⟨b, hb, rfl⟩)).le.trans h)]
    change ψ (L.mkQ (cut γ b.1)) = 0
    rw [h1, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).2
      (Submodule.subset_span ⟨b, hb, rfl⟩), map_zero]
  · change ψ (L.mkQ (cut γ (pt i))) = σ i
    rcases lt_or_ge i.1 γ with h | h
    · have h1 : cut γ (pt i) = (Finsupp.single i (1 : ZMod 2) : Fn) := by
        classical
        funext j
        rw [Finsupp.single_eq_pi_single]
        rcases lt_or_ge j.1 γ with h2 | h2
        · rw [cut_of_lt h2]
          simp [pt]
        · have : j ≠ i := fun h3 => (h3 ▸ h2).not_gt h
          rw [cut_of_le h2]
          simp [this]
      rw [h1, hψ, Finsupp.linearCombination_single, one_smul]
    · have h1 : cut γ (pt i) = 0 := by
        funext j
        rcases lt_or_ge j.1 γ with h2 | h2
        · rw [cut_of_lt h2, pt_of_ne fun h3 => (h3 ▸ h).not_gt h2, Pi.zero_apply]
        · rw [cut_of_le h2, Pi.zero_apply]
      rw [h1, map_zero, map_zero, hα i ((hγ _ (mem_insert _ _)).le.trans h)]

end Graph

end OmegaBoundedSuitableSets

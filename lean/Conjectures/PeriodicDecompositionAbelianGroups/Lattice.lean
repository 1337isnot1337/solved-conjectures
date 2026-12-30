import Conjectures.PeriodicDecompositionAbelianGroups.Monothetic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Group.Pi.Basic

/-!
# Discrete cocompact subgroups and real characters

A compactly generated locally compact abelian group contains a discrete subgroup isomorphic to `ℤⁿ`
with compact quotient (`exists_lattice`), and homomorphisms from such a subgroup to the real line
extend to continuous homomorphisms (`exists_real_char`). These statements replace the structure
theorem for locally compact abelian groups that is cited in the written proof.
-/

open Filter Topology Set Pointwise

namespace PeriodicDecompositionAbelianGroups

universe u

variable {A : Type u} [AddCommGroup A]

/-- The homomorphism `c ↦ ∑ c s • s` from `ℤ^S` to `A`. -/
def latHom (S : Finset A) : (S → ℤ) →+ A where
  toFun c := ∑ s : S, c s • (s : A)
  map_zero' := by simp
  map_add' c d := by simp [add_zsmul, Finset.sum_add_distrib]

lemma latHom_single [DecidableEq A] (S : Finset A) (s : S) : latHom S (Pi.single s 1) = s := by
  show ∑ t : S, (Pi.single s 1 : S → ℤ) t • (t : A) = s
  rw [Finset.sum_eq_single s] <;> simp +contextual

variable [TopologicalSpace A] [IsTopologicalAddGroup A]

lemma isCompact_sup {J K : AddSubgroup A} (hJ : IsCompact (J : Set A)) (hK : IsCompact (K : Set A)) :
    IsCompact ((J ⊔ K : AddSubgroup A) : Set A) := by
  have : ((J ⊔ K : AddSubgroup A) : Set A) = (J : Set A) + K := by
    ext x; simp only [SetLike.mem_coe, AddSubgroup.mem_sup, Set.mem_add]
  rw [this]; exact hJ.add hK

lemma exists_compact_subgroup (F : Finset A) (hF : ∀ a ∈ F, CompactElt a) :
    ∃ J : AddSubgroup A, IsCompact (J : Set A) ∧ (F : Set A) ⊆ J := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨⊥, by simp, by simp⟩
  | insert a F _ ih =>
    obtain ⟨J, hJ, hFJ⟩ := ih fun b hb => hF b (by simp [hb])
    refine ⟨(AddSubgroup.zmultiples a).topologicalClosure ⊔ J, isCompact_sup (hF a (by simp)) hJ, ?_⟩
    rw [Finset.coe_insert, Set.insert_subset_iff]
    exact ⟨AddSubgroup.mem_sup_left (AddSubgroup.le_topologicalClosure _
      (AddSubgroup.mem_zmultiples a)), fun b hb => AddSubgroup.mem_sup_right (hFJ hb)⟩

/-- A compact set of a quotient is covered by the image of a compact set. -/
lemma exists_compact_lift [LocallyCompactSpace A] (N : AddSubgroup A) {Q : Set (A ⧸ N)}
    (hQ : IsCompact Q) : ∃ C : Set A, IsCompact C ∧ Q ⊆ QuotientAddGroup.mk '' C := by
  obtain ⟨W, hWc, hW⟩ := exists_compact_mem_nhds (0 : A)
  have hopen : ∀ x : A, IsOpen ((QuotientAddGroup.mk : A → A ⧸ N) '' ((fun y => y - x) ⁻¹' interior W)) :=
    fun x => QuotientAddGroup.isOpenMap_coe _
      (isOpen_interior.preimage (continuous_id.sub continuous_const))
  obtain ⟨t, ht⟩ := hQ.elim_finite_subcover _ hopen (fun q _ => by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact mem_iUnion.2 ⟨x, x, by simpa using mem_interior_iff_mem_nhds.2 hW, rfl⟩)
  refine ⟨⋃ x ∈ t, (fun y => y + x) '' W, t.isCompact_biUnion fun x _ => hWc.image (by fun_prop), ?_⟩
  intro q hq
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_iUnion₂.1 (ht hq)
  exact ⟨y, mem_iUnion₂.2 ⟨x, hx, y - x, interior_subset hy, by simp⟩, rfl⟩

/-- Hewitt and Ross, Theorem 9.3: a compactly generated locally compact abelian group has a discrete
subgroup isomorphic to `ℤ^S` with compact quotient. -/
theorem exists_lattice [LocallyCompactSpace A] [T2Space A] {K : Set A} (hK : IsCompact K)
    (hgen : AddSubgroup.closure K = ⊤) :
    ∃ (S : Finset A) (C : Set A), IsoHom (latHom S) ∧ IsCompact C ∧
      ∀ x, ∃ c, x - latHom S c ∈ C := by
  classical
  obtain ⟨W, hWc, hW⟩ := exists_compact_mem_nhds (0 : A)
  let V : Set A := (K ∪ W) ∪ -(K ∪ W)
  have hVc : IsCompact V := (hK.union hWc).union (hK.union hWc).neg
  have hWV : W ⊆ V := fun x hx => Or.inl (Or.inr hx)
  have hKV : K ⊆ V := fun x hx => Or.inl (Or.inl hx)
  have hneg : ∀ x ∈ V, -x ∈ V := by
    rintro x (h | h)
    · exact Or.inr (by simpa using h)
    · exact Or.inl h
  obtain ⟨F, hF⟩ := (hVc.add hVc).elim_finite_subcover (fun x : A => (fun y => y - x) ⁻¹' interior W)
    (fun x => isOpen_interior.preimage (continuous_id.sub continuous_const))
    (fun x _ => mem_iUnion.2 ⟨x, by simpa using mem_interior_iff_mem_nhds.2 hW⟩)
  have hall : ∀ x : A, ∃ t ∈ AddSubgroup.closure (F : Set A), x - t ∈ V := by
    intro x
    have hx : x ∈ AddSubgroup.closure K := hgen ▸ AddSubgroup.mem_top x
    induction hx using AddSubgroup.closure_induction with
    | mem x hx => exact ⟨0, zero_mem _, by simpa using hKV hx⟩
    | zero => exact ⟨0, zero_mem _, by simpa using hWV (mem_of_mem_nhds hW)⟩
    | add x y _ _ hx hy =>
      obtain ⟨t, ht, hxt⟩ := hx
      obtain ⟨s, hs, hys⟩ := hy
      obtain ⟨f, hf, h1⟩ := mem_iUnion₂.1 (hF (Set.add_mem_add hxt hys))
      refine ⟨t + s + f, add_mem (add_mem ht hs) (AddSubgroup.subset_closure hf), hWV ?_⟩
      have h2 : x + y - (t + s + f) = x - t + (y - s) - f := by abel
      rw [h2]; exact interior_subset h1
    | neg x _ hx =>
      obtain ⟨t, ht, hxt⟩ := hx
      exact ⟨-t, neg_mem ht, by simpa [sub_eq_add_neg, add_comm] using hneg _ hxt⟩
  -- a maximal independent subset
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image (F.powerset.filter fun S => IsoHom (latHom S))
    Finset.card ⟨∅, Finset.mem_filter.2 ⟨by simp, univ, univ_mem, fun g _ => Subsingleton.elim _ _⟩⟩
  obtain ⟨hSF, hSi⟩ := Finset.mem_filter.1 hS
  let N := (latHom S).range
  have hNcl : IsClosed (N : Set A) := hSi.isClosed
  have hcomp : ∀ f ∈ F, CompactElt (QuotientAddGroup.mk f : A ⧸ N) := by
    intro f hf
    refine (compactElt_or_isolated _).resolve_right fun hiso => ?_
    obtain ⟨V1, hV1, h1⟩ := hiso
    have hfS : f ∉ S := fun hfS => by
      have h2 : (QuotientAddGroup.mk f : A ⧸ N) = 0 :=
        (QuotientAddGroup.eq_zero_iff f).2 ⟨_, latHom_single S ⟨f, hfS⟩⟩
      have := h1 1 (by rw [h2, smul_zero]; exact mem_of_mem_nhds hV1)
      exact one_ne_zero this
    have hins : IsoHom (latHom (insert f S)) := by
      obtain ⟨V0, hV0, h0⟩ := hSi
      refine ⟨V0 ∩ QuotientAddGroup.mk ⁻¹' V1, inter_mem hV0
        ((QuotientAddGroup.continuous_mk (N := N)).tendsto 0 (by simpa using hV1)), fun c hc => ?_⟩
      let c' : A → ℤ := fun a => if h : a ∈ insert f S then c ⟨a, h⟩ else 0
      have hc' : ∀ a (h : a ∈ insert f S), c' a = c ⟨a, h⟩ := fun a h => dite_eq_left h
      have e1 : latHom (insert f S) c = c' f • f + latHom S fun s => c' s := by
        show ∑ s : (insert f S : Finset A), c s • (s : A) = c' f • f + ∑ s : S, c' s • (s : A)
        rw [Finset.sum_coe_sort S fun a => c' a • a, ← Finset.sum_insert (f := fun a => c' a • a) hfS,
          ← Finset.sum_coe_sort (insert f S) fun a => c' a • a]
        exact Finset.sum_congr rfl fun s _ => by rw [hc' s s.2]
      have e2 : c' f = 0 := by
        refine h1 _ ?_
        have h2 : (QuotientAddGroup.mk (latHom (insert f S) c) : A ⧸ N) =
            c' f • QuotientAddGroup.mk f := by
          rw [e1, QuotientAddGroup.mk_add, QuotientAddGroup.mk_zsmul,
            (QuotientAddGroup.eq_zero_iff (N := N) _).2
              (AddMonoidHom.mem_range.2 ⟨_, rfl⟩), add_zero]
        rw [← h2]; exact hc.2
      have e3 := h0 (fun s => c' s) (by
        have := hc.1
        rwa [e1, e2, zero_smul, zero_add] at this)
      funext ⟨s, hs⟩
      rw [← hc' s hs]
      rcases Finset.mem_insert.1 hs with rfl | h
      · exact e2
      · exact congrFun e3 ⟨s, h⟩
    have := hmax (insert f S) (Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 (Finset.insert_subset hf (Finset.mem_powerset.1 hSF)), hins⟩)
    rw [Finset.card_insert_of_notMem hfS] at this
    omega
  obtain ⟨J, hJ, hFJ⟩ := exists_compact_subgroup (F.image (QuotientAddGroup.mk : A → A ⧸ N))
    (by simpa using hcomp)
  obtain ⟨C, hC, hJC⟩ := exists_compact_lift N hJ
  refine ⟨S, C + V, hSi, hC.add hVc, fun x => ?_⟩
  obtain ⟨t, ht, hxt⟩ := hall x
  have htJ : (QuotientAddGroup.mk t : A ⧸ N) ∈ J := by
    have : AddSubgroup.closure (F : Set A) ≤ J.comap (QuotientAddGroup.mk' N) :=
      (AddSubgroup.closure_le _).2 fun f hf => hFJ (by simpa using ⟨f, hf, rfl⟩)
    exact this ht
  obtain ⟨y, hy, hyt⟩ := hJC htJ
  obtain ⟨c, hc⟩ := QuotientAddGroup.eq.1 hyt
  refine ⟨c, y, hy, x - t, hxt, ?_⟩
  show y + (x - t) = x - latHom S c
  rw [hc]; abel

/-- A homomorphism to the real line that is bounded near `0` is continuous. -/
lemma continuous_of_bdd {χ : A →+ ℝ} {V : Set A} (hV : V ∈ 𝓝 0) {M : ℝ} (hM : ∀ x ∈ V, |χ x| ≤ M) :
    Continuous χ := by
  refine continuous_of_continuousAt_zero χ (Metric.tendsto_nhds.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := exists_nat_gt (M / ε)
  have h1 : Tendsto (fun x : A => (N + 1) • x) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_nsmul (N + 1)).tendsto (0 : A)
  filter_upwards [h1 hV] with x hx
  have h2 := hM _ hx
  rw [map_nsmul, nsmul_eq_mul, abs_mul, Nat.abs_cast] at h2
  rw [map_zero, Real.dist_eq, sub_zero]
  rw [div_lt_iff₀ hε] at hN
  push_cast at h2
  by_contra hcon
  push Not at hcon
  have h3 : ((N : ℝ) + 1) * ε ≤ (N + 1) * |χ x| := mul_le_mul_of_nonneg_left hcon (by positivity)
  linarith

/-- Extension of a homomorphism to `ℝ` from a discrete cocompact subgroup. -/
theorem exists_real_char [LocallyCompactSpace A] {G : Type*} [AddCommGroup G] {E : G →+ A}
    (hE : IsoHom E) {C : Set A} (hC : IsCompact C) (hEC : ∀ x, ∃ g, x - E g ∈ C) (l : G →+ ℝ) :
    ∃ χ : A →+ ℝ, Continuous χ ∧ ∀ g, χ (E g) = l g := by
  classical
  choose γ hγ using hEC
  let r : A → A := fun x => (QuotientAddGroup.mk x : A ⧸ E.range).out
  let s : A → A := fun x => r x - E (γ (r x))
  have hs : ∀ x, s x ∈ C := fun x => hγ _
  have hsE : ∀ x, ∃ g, E g = x - s x := by
    intro x
    have h1 : (QuotientAddGroup.mk (r x) : A ⧸ E.range) = QuotientAddGroup.mk x :=
      QuotientAddGroup.out_eq' _
    obtain ⟨g, hg⟩ := QuotientAddGroup.eq.1 h1
    refine ⟨g + γ (r x), ?_⟩
    rw [map_add, hg]; simp only [s]; abel
  choose p hp using hsE
  have hinj := hE.injective
  have hsp : ∀ x g, s (x + E g) = s x := by
    intro x g
    have : (QuotientAddGroup.mk (x + E g) : A ⧸ E.range) = QuotientAddGroup.mk x :=
      QuotientAddGroup.eq.2 ⟨-g, by rw [map_neg]; abel⟩
    simp only [s, r, this]
  have hpp : ∀ x g, p (x + E g) = p x + g := fun x g => hinj (by
    rw [map_add, hp, hp, hsp]; abel)
  let h : A → A → ℝ := fun x y => l (p (y + x) - p y)
  -- uniform bounds
  have hb : ∀ V : Set A, IsCompact V → ∃ M, ∀ x ∈ V, ∀ y, |h x y| ≤ M := by
    intro V hV
    have hfin := hE.finite_preimage ((hV.add hC.neg).add hC)
    obtain ⟨M, hM⟩ := (hfin.image fun g => |l g|).bddAbove
    refine ⟨M, fun x hx y => hM ⟨p (y + x) - p y, ?_, rfl⟩⟩
    refine ⟨x + -s (y + x), ⟨x, hx, _, by simpa using hs _, rfl⟩, s y, hs y, ?_⟩
    show x + -s (y + x) + s y = E (p (y + x) - p y)
    rw [map_sub, hp, hp]; abel
  have hbx : ∀ x, Bdd (h x) := fun x => by
    obtain ⟨M, hM⟩ := hb {x} isCompact_singleton
    exact ⟨M, hM x rfl⟩
  let χ : A →+ ℝ := AddMonoidHom.mk' (fun x => mean (h x)) (fun x z => by
    have h1 : h (x + z) = fun y => h x (y + z) + h z y := by
      funext y
      simp only [h]
      rw [← map_add, add_right_comm y z x, add_assoc y x z]; congr 1; abel
    rw [h1, mean_add ((hbx x).comp _) (hbx z), mean_shift (hbx x)])
  refine ⟨χ, ?_, fun g => ?_⟩
  · obtain ⟨W, hWc, hW⟩ := exists_compact_mem_nhds (0 : A)
    obtain ⟨M, hM⟩ := hb W hWc
    exact continuous_of_bdd hW fun x hx => mean_abs_le (hM x hx)
  · have h1 : h (E g) = fun _ => l g := by
      funext y; simp only [h]; rw [hpp]; congr 1; abel
    show mean (h (E g)) = l g
    rw [h1, mean_const]

/-- A compactly generated locally compact abelian group has a continuous homomorphism to `ℝ^S` for
which the preimages of bounded sets are contained in compact sets. -/
theorem exists_proper_real [LocallyCompactSpace A] [T2Space A] {K : Set A} (hK : IsCompact K)
    (hgen : AddSubgroup.closure K = ⊤) :
    ∃ (S : Finset A) (χ : A →+ (S → ℝ)), Continuous χ ∧ ∀ R : ℝ, IsCompact {x | ‖χ x‖ ≤ R} := by
  classical
  obtain ⟨S, C, hE, hC, hEC⟩ := exists_lattice hK hgen
  have h1 : ∀ s : S, ∃ χ : A →+ ℝ, Continuous χ ∧ ∀ c, χ (latHom S c) = (c s : ℝ) := fun s =>
    exists_real_char hE hC hEC ((Int.castAddHom ℝ).comp (Pi.evalAddMonoidHom _ s))
  choose χ hχ hχE using h1
  let X : A →+ (S → ℝ) := AddMonoidHom.pi χ
  have hX : Continuous X := continuous_pi hχ
  have hXE : ∀ c s, X (latHom S c) s = c s := fun c s => hχE s c
  refine ⟨S, X, hX, fun R => ?_⟩
  obtain ⟨M, hM⟩ := (hC.image hX).isBounded.exists_norm_le
  have hfin : {c : S → ℤ | ∀ s, |(c s : ℝ)| ≤ R + M}.Finite := by
    have h2 : {c : S → ℤ | ∀ s, |(c s : ℝ)| ≤ R + M} ⊆
        Set.pi univ fun _ => Icc (-⌈R + M⌉) ⌈R + M⌉ := by
      intro c hc s _
      have h3 := abs_le.1 ((hc s).trans (Int.le_ceil _))
      exact ⟨by exact_mod_cast h3.1, by exact_mod_cast h3.2⟩
    exact (Set.Finite.pi' fun _ => Set.finite_Icc _ _).subset fun c hc s => h2 hc s trivial
  have hsub : {x | ‖X x‖ ≤ R} ⊆ ⋃ c ∈ hfin.toFinset, (fun y => y + latHom S c) '' C := by
    intro x hx
    obtain ⟨c, hc⟩ := hEC x
    refine mem_iUnion₂.2 ⟨c, hfin.mem_toFinset.2 fun s => ?_, _, hc, by simp⟩
    have h3 := hM _ ⟨_, hc, rfl⟩
    have h4 : (c s : ℝ) = X x s - X (x - latHom S c) s := by
      rw [map_sub, Pi.sub_apply, hXE]; ring
    rw [h4]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · exact (norm_le_pi_norm (X x) s).trans hx
    · exact (norm_le_pi_norm (X (x - latHom S c)) s).trans h3
  exact IsCompact.of_isClosed_subset
    (Finset.isCompact_biUnion _ fun c _ => hC.image (by fun_prop))
    (isClosed_le hX.norm continuous_const) hsub

end PeriodicDecompositionAbelianGroups

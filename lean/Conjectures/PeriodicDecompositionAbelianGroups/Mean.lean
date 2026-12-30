import Conjectures.PeriodicDecompositionAbelianGroups.Basic
import Conjectures.PeriodicDecompositionSemigroups.Mean

/-!
# Invariant means

`av a f` is the generalized mean of `f (x + k a)` over the natural numbers `k`. It replaces the
Banach limit and the averages over compact monothetic groups in the written proof.
`mean f` is an invariant mean on the bounded real functions on an abelian group. It replaces the
Haar averages over other compact quotients.
-/

open Filter Topology Set
open PeriodicDecompositionSemigroups (uMean)

namespace PeriodicDecompositionAbelianGroups

universe u

lemma totallyBounded_range {a : ℕ → ℝ} (h : Bdd a) : TotallyBounded (range a) := by
  obtain ⟨C, hC⟩ := h
  refine (isCompact_Icc (a := -C) (b := C)).totallyBounded.subset ?_
  rintro _ ⟨k, rfl⟩
  exact abs_le.1 (hC k)

lemma uMean_abs_le {a : ℕ → ℝ} {C : ℝ} (h : ∀ k, |a k| ≤ C) : |uMean a| ≤ C :=
  PeriodicDecompositionSemigroups.norm_uMean_le (totallyBounded_range ⟨C, h⟩) h

lemma uMean_sub' {a b : ℕ → ℝ} (ha : Bdd a) (hb : Bdd b) :
    uMean (fun k => a k - b k) = uMean a - uMean b :=
  PeriodicDecompositionSemigroups.uMean_sub (totallyBounded_range ha) (totallyBounded_range hb)

lemma uMean_shift {a : ℕ → ℝ} (ha : Bdd a) : uMean (fun k => a (k + 1)) = uMean a :=
  PeriodicDecompositionSemigroups.uMean_succ (totallyBounded_range ha)

lemma uMean_const' (c : ℝ) : uMean (fun _ => c) = c :=
  PeriodicDecompositionSemigroups.uMean_const c

lemma uMean_add' {a b : ℕ → ℝ} (ha : Bdd a) (hb : Bdd b) :
    uMean (fun k => a k + b k) = uMean a + uMean b := by
  have h1 := uMean_sub' (a := fun k => a k + b k) (b := b) (ha.add hb) hb
  simp only [add_sub_cancel_right] at h1
  have h2 : uMean (fun k => a k) = uMean a := rfl
  linarith

lemma uMean_smul' (c : ℝ) {a : ℕ → ℝ} (ha : Bdd a) : uMean (fun k => c * a k) = c * uMean a :=
  PeriodicDecompositionSemigroups.uMean_map (totallyBounded_range ha) (AddMonoidHom.mulLeft c)
    (continuous_const.mul continuous_id)

variable {A : Type u} [AddCommGroup A]

/-- The generalized mean of `k ↦ f (x + k a)`. -/
noncomputable def av (a : A) (f : A → ℝ) (x : A) : ℝ := uMean fun k => f (x + k • a)

lemma av_abs_le (a : A) {f : A → ℝ} {C : ℝ} (h : ∀ x, |f x| ≤ C) (x : A) : |av a f x| ≤ C :=
  uMean_abs_le fun _ => h _

lemma av_bdd (a : A) {f : A → ℝ} (h : Bdd f) : Bdd (av a f) := by
  obtain ⟨C, hC⟩ := h; exact ⟨C, av_abs_le a hC⟩

lemma av_sub (a : A) {f g : A → ℝ} (hf : Bdd f) (hg : Bdd g) : av a (f - g) = av a f - av a g :=
  funext fun x => uMean_sub' (hf.comp fun k : ℕ => x + k • a) (hg.comp fun k : ℕ => x + k • a)

lemma av_add (a : A) {f g : A → ℝ} (hf : Bdd f) (hg : Bdd g) : av a (f + g) = av a f + av a g :=
  funext fun x => uMean_add' (hf.comp fun k : ℕ => x + k • a) (hg.comp fun k : ℕ => x + k • a)

lemma av_smul (a : A) (c : ℝ) {f : A → ℝ} (hf : Bdd f) : av a (c • f) = c • av a f :=
  funext fun x => uMean_smul' c (hf.comp fun k : ℕ => x + k • a)

lemma av_sum {ι : Type*} (a : A) (s : Finset ι) {f : ι → A → ℝ} (hf : ∀ i ∈ s, Bdd (f i)) :
    av a (∑ i ∈ s, f i) = ∑ i ∈ s, av a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => funext x; exact uMean_const' 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, av_add a (hf i (by simp))
      (Bdd.sum s fun j hj => hf j (by simp [hj])), ih fun j hj => hf j (by simp [hj])]

lemma av_eq_of_per {a : A} {f : A → ℝ} (h : Per a f) : av a f = f := by
  funext x
  have : (fun k : ℕ => f (x + k • a)) = fun _ => f x := funext fun k => h.nsmul k x
  unfold av; rw [this, uMean_const']

lemma av_per (a : A) {f : A → ℝ} (h : Bdd f) : Per a (av a f) := fun x => by
  have := uMean_shift (h.comp fun k : ℕ => x + k • a)
  unfold av
  rw [← this]; congr 1; funext k; rw [succ_nsmul', add_assoc]

lemma av_shift (a b : A) (f : A → ℝ) : av a (fun x => f (x + b)) = fun x => av a f (x + b) := by
  funext x; unfold av; congr 1; funext k; rw [add_right_comm]

lemma av_per_of_per (a : A) {b : A} {f : A → ℝ} (h : Per b f) : Per b (av a f) := fun x => by
  have := congrFun (av_shift a b f) x
  rw [← this]; congr 1; funext y; exact h y

lemma av_fwdDiff (a b : A) {f : A → ℝ} (hf : Bdd f) :
    fwdDiff b (av a f) = av a (fwdDiff b f) := by
  have h1 : fwdDiff b f = (fun x => f (x + b)) - f := rfl
  rw [h1, av_sub a (hf.comp _) hf, av_shift]; rfl

lemma Bdd.fwdDiff {f : A → ℝ} (hf : Bdd f) (b : A) : Bdd (fwdDiff b f) :=
  (hf.comp (· + b)).sub hf

lemma Bdd.diffs {f : A → ℝ} (hf : Bdd f) (l : List A) : Bdd (diffs l f) := by
  induction l with
  | nil => exact hf
  | cons b l ih => exact ih.fwdDiff b

lemma av_diffs (a : A) (l : List A) {f : A → ℝ} (hf : Bdd f) :
    diffs l (av a f) = av a (diffs l f) := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [diffs_cons, ih, av_fwdDiff a b (hf.diffs l), diffs_cons]

/-- Subtracting the mean over the translations by `a` removes the difference with step `a`. -/
lemma diffs_sub_av {a : A} {l : List A} {f : A → ℝ} (hf : Bdd f) (h : diffs (a :: l) f = 0) :
    diffs l (f - av a f) = 0 := by
  have hp : Per a (diffs l f) := per_iff.2 h
  rw [diffs_sub, av_diffs a l hf, av_eq_of_per hp, sub_self]

section Mean

/-- The iterated mean over the translations by the entries of a list. -/
noncomputable def avl (l : List A) (f : A → ℝ) : A → ℝ := l.foldr av f

lemma avl_abs_le (l : List A) {f : A → ℝ} {C : ℝ} (h : ∀ x, |f x| ≤ C) (x : A) :
    |avl l f x| ≤ C := by
  induction l generalizing x with
  | nil => exact h x
  | cons a l ih => exact av_abs_le a ih x

lemma avl_bdd (l : List A) {f : A → ℝ} (h : Bdd f) : Bdd (avl l f) := by
  obtain ⟨C, hC⟩ := h; exact ⟨C, avl_abs_le l hC⟩

lemma avl_shift (l : List A) (b : A) (f : A → ℝ) :
    avl l (fun x => f (x + b)) = fun x => avl l f (x + b) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show av a (avl l _) = fun x => av a (avl l f) (x + b)
    rw [ih, av_shift]

lemma avl_sub (l : List A) {f g : A → ℝ} (hf : Bdd f) (hg : Bdd g) :
    avl l (f - g) = avl l f - avl l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show av a (avl l _) = av a (avl l f) - av a (avl l g)
    rw [ih, av_sub a (avl_bdd l hf) (avl_bdd l hg)]

lemma avl_const (l : List A) (c : ℝ) : avl l (fun _ : A => c) = fun _ => c := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show av a (avl l _) = _
    rw [ih]; exact av_eq_of_per fun _ => rfl

lemma avl_per {l : List A} {a : A} (ha : a ∈ l) {f : A → ℝ} (hf : Bdd f) : Per a (avl l f) := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rcases List.mem_cons.1 ha with rfl | h
    · exact av_per a (avl_bdd l hf)
    · exact av_per_of_per b (ih h)

/-- An invariant mean on the bounded functions on an abelian group: the limit of iterated means
along an ultrafilter on the finite subsets of the group. -/
noncomputable def mean (f : A → ℝ) : ℝ :=
  limUnder ((Ultrafilter.of (atTop : Filter (Finset A)) : Ultrafilter _) : Filter (Finset A))
    fun F => avl F.toList f 0

lemma tendsto_mean {f : A → ℝ} (hf : Bdd f) :
    Tendsto (fun F : Finset A => avl F.toList f 0)
      ((Ultrafilter.of (atTop : Filter (Finset A)) : Ultrafilter _) : Filter (Finset A))
      (𝓝 (mean f)) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨l, -, hl⟩ := isCompact_iff_ultrafilter_le_nhds.1 (isCompact_Icc (a := -C) (b := C))
    ((Ultrafilter.of (atTop : Filter (Finset A))).map fun F => avl F.toList f 0) (by
      rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
      exact Filter.univ_mem' fun F => abs_le.1 (avl_abs_le _ hC 0))
  have hl' : Tendsto (fun F : Finset A => avl F.toList f 0)
      ((Ultrafilter.of (atTop : Filter (Finset A)) : Ultrafilter _) : Filter (Finset A))
      (𝓝 l) := hl
  rwa [show mean f = l from hl'.limUnder_eq]

lemma mean_eq {f : A → ℝ} {l : ℝ}
    (h : ∀ᶠ F in (Ultrafilter.of (atTop : Filter (Finset A)) : Filter (Finset A)),
      avl F.toList f 0 = l) : mean f = l :=
  (tendsto_const_nhds.congr' (h.mono fun _ hF => hF.symm)).limUnder_eq

lemma mean_abs_le {f : A → ℝ} {C : ℝ} (h : ∀ x, |f x| ≤ C) : |mean f| ≤ C :=
  le_of_tendsto (tendsto_mean ⟨C, h⟩).abs (Eventually.of_forall fun _ => avl_abs_le _ h 0)

lemma mean_const (c : ℝ) : mean (fun _ : A => c) = c :=
  mean_eq (Eventually.of_forall fun F => by rw [avl_const])

lemma mean_sub {f g : A → ℝ} (hf : Bdd f) (hg : Bdd g) :
    mean (fun x => f x - g x) = mean f - mean g := by
  refine tendsto_nhds_unique (tendsto_mean (hf.sub hg)) ?_
  refine ((tendsto_mean hf).sub (tendsto_mean hg)).congr fun F => ?_
  exact (congrFun (avl_sub _ hf hg) 0).symm

lemma mean_add {f g : A → ℝ} (hf : Bdd f) (hg : Bdd g) :
    mean (fun x => f x + g x) = mean f + mean g := by
  have h1 := mean_sub (f := fun x => f x + g x) (g := g) (hf.add hg) hg
  simp only [add_sub_cancel_right] at h1
  have h2 : mean (fun x => f x) = mean f := rfl
  linarith

lemma mean_shift {f : A → ℝ} (hf : Bdd f) (b : A) : mean (fun x => f (x + b)) = mean f := by
  refine tendsto_nhds_unique (tendsto_mean (hf.comp _)) ((tendsto_mean hf).congr' ?_)
  have h1 : ∀ᶠ F in (Ultrafilter.of (atTop : Filter (Finset A)) : Filter (Finset A)), b ∈ F :=
    (Ultrafilter.of_le (atTop : Filter (Finset A))) (eventually_ge_atTop {b} |>.mono fun F hF => by
      simpa using hF)
  filter_upwards [h1] with F hF
  rw [avl_shift]
  exact (avl_per (Finset.mem_toList.2 hF) hf 0).symm

end Mean

section Continuity

variable [TopologicalSpace A] [IsTopologicalAddGroup A]

/-- A continuous function is equicontinuous along a compact set of translations. -/
lemma eventually_shift_lt {f : A → ℝ} (hf : Continuous f) {K : Set A} (hK : IsCompact K) (x : A)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ y in 𝓝 x, ∀ h ∈ K, |f (y + h) - f (x + h)| < ε := by
  refine hK.eventually_forall_of_forall_eventually fun h _ => ?_
  have h1 : Continuous fun p : A × A => |f (p.1 + p.2) - f (x + p.2)| := by fun_prop
  have h2 := h1.tendsto (x, h)
  simp only [sub_self, abs_zero] at h2
  exact h2.eventually_lt_const hε

/-- If the translations by multiples of `a` act on `f` like translations by elements of a compact
set, then the mean of `f` over these translations is continuous. -/
lemma av_continuous {a : A} {f : A → ℝ} (hf : BC f) {K : Set A} (hK : IsCompact K)
    (h : ∀ k : ℕ, ∃ s ∈ K, ∀ x, f (x + k • a) = f (x + s)) : Continuous (av a f) := by
  refine continuous_iff_continuousAt.2 fun x => Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [eventually_shift_lt hf.1 hK x (half_pos hε)] with y hy
  have h1 : av a f y - av a f x = uMean fun k : ℕ => f (y + k • a) - f (x + k • a) :=
    (uMean_sub' (hf.2.comp fun k : ℕ => y + k • a) (hf.2.comp fun k : ℕ => x + k • a)).symm
  rw [Real.dist_eq, h1]
  refine lt_of_le_of_lt (uMean_abs_le fun k => ?_) (half_lt_self hε)
  obtain ⟨s, hs, h2⟩ := h k
  rw [h2, h2]; exact (hy s hs).le

/-- The element `a` is compact: the closure of the group generated by `a` is compact. -/
def CompactElt (a : A) : Prop := IsCompact ((AddSubgroup.zmultiples a).topologicalClosure : Set A)

lemma CompactElt.av_bc {a : A} (ha : CompactElt a) {f : A → ℝ} (hf : BC f) : BC (av a f) :=
  ⟨av_continuous hf ha fun k => ⟨k • a, AddSubgroup.le_topologicalClosure _
    (nsmul_mem (AddSubgroup.mem_zmultiples a) k), fun _ => rfl⟩, av_bdd a hf.2⟩

/-- The step for a compact element. -/
lemma CompactElt.dec_cons {a : A} (ha : CompactElt a) {l : List A} {f : A → ℝ} (hf : BC f)
    (hd : diffs (a :: l) f = 0)
    (ih : ∀ g : A → ℝ, BC g → diffs l g = 0 → Dec l g) : Dec (a :: l) f :=
  ⟨av a f, ha.av_bc hf, av_per a hf.2, ih _ (hf.sub (ha.av_bc hf)) (diffs_sub_av hf.2 hd)⟩

/-- Remark 2 of the written proof: condition (a) implies the decomposition property. -/
theorem dec_of_compactElt {l : List A} (hl : ∀ a ∈ l, CompactElt a) {f : A → ℝ} (hf : BC f)
    (hd : diffs l f = 0) : Dec l f := by
  induction l generalizing f with
  | nil => exact hd
  | cons a l ih =>
    exact (hl a (by simp)).dec_cons hf hd fun g hg hg' => ih (fun b hb => hl b (by simp [hb])) hg hg'

end Continuity

end PeriodicDecompositionAbelianGroups

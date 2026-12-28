import Mathlib.GroupTheory.PushoutI
import Mathlib.GroupTheory.HNNExtension
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.SetTheory.Cardinal.Free
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.Ring

/-!
# Thin subsets of groups of cardinality `ℵ₁`: the group

The almost disjoint injections of Lemma 2.1 of the written proof, and the HNN extension `G` of a
free group with one stable letter `b η` for each countable ordinal `η`.
-/

open Set Cardinal Monoid

namespace ThinSubsetsAlephOne

/-! ### The countable ordinals -/

/-- The countable ordinals, as a well-ordered type in the lowest universe. -/
abbrev Omega1 : Type := (Cardinal.aleph.{0} 1).ord.ToType

theorem mk_omega1 : #Omega1 = ℵ₁ := by simp

theorem countable_Iio (b : Omega1) : (Iio b).Countable := by
  have h : #(Iio b) < ℵ₁ := by simpa using mk_Iio_lt b (by simp)
  rwa [← le_aleph0_iff_set_countable, ← Order.lt_succ_iff, succ_aleph0]

/-- One step of the recursion in Lemma 2.1: given any functions `g η`, there is a function that
is injective below `μ` and that is, for each `η < μ`, close to `g η` at finitely many places. -/
theorem exists_next (g : Omega1 → Omega1 → ℕ) (μ : Omega1) :
    ∃ f : Omega1 → ℕ, InjOn f (Iio μ) ∧
      ∀ η < μ, {ξ | ξ < μ ∧ f ξ ≤ g η ξ + 1}.Finite := by
  obtain ⟨e, he⟩ := Set.countable_iff_exists_injOn.mp (countable_Iio μ)
  have hb : ∀ ξ, ∃ c, ∀ η < μ, e η ≤ e ξ → g η ξ + 1 < c := by
    intro ξ
    have hfin : {η | η < μ ∧ e η ≤ e ξ}.Finite :=
      Set.Finite.of_finite_image ((Set.finite_Iic (e ξ)).subset (by
        rintro _ ⟨η, h, rfl⟩; exact h.2)) (fun x hx y hy h => he hx.1 hy.1 h)
    obtain ⟨c, hc⟩ := (hfin.image fun η => g η ξ).bddAbove
    refine ⟨c + 2, fun η h1 h2 => ?_⟩
    have := hc ⟨η, ⟨h1, h2⟩, rfl⟩
    simp only at this
    omega
  choose c hc using hb
  refine ⟨fun ξ => Nat.pair (e ξ) (c ξ), fun x hx y hy h => ?_, fun η hη => ?_⟩
  · exact he hx hy (Nat.pair_eq_pair.mp h).1
  · refine Set.Finite.of_finite_image ((Set.finite_Iio (e η)).subset ?_)
      (fun x hx y hy h => he hx.1 hy.1 h)
    rintro _ ⟨ξ, ⟨-, h⟩, rfl⟩
    by_contra hlt
    have h1 := hc ξ η hη (not_lt.mp hlt)
    have h2 := Nat.right_le_pair (e ξ) (c ξ)
    simp only at h
    omega

/-- **Lemma 2.1.** There are functions `φ η` on the countable ordinals, injective below `η`, such
that for `η < μ` only finitely many `ξ < η` satisfy `|φ η ξ - φ μ ξ| ≤ 1`. -/
theorem exists_phi : ∃ φ : Omega1 → Omega1 → ℕ, (∀ η, InjOn (φ η) (Iio η)) ∧
    ∀ η μ, η < μ → {ξ | ξ < η ∧ φ η ξ ≤ φ μ ξ + 1 ∧ φ μ ξ ≤ φ η ξ + 1}.Finite := by
  classical
  choose N hN using exists_next
  let Φ : Omega1 → Omega1 → ℕ := (wellFounded_lt (α := Omega1)).fix
    fun μ ih => N (fun η => if h : η < μ then ih η h else 0) μ
  have hΦ : ∀ μ, Φ μ = N (fun η => if η < μ then Φ η else 0) μ := by
    intro μ
    have := (wellFounded_lt (α := Omega1)).fix_eq
      (fun μ ih => N (fun η => if h : η < μ then ih η h else 0) μ) μ
    simpa [Φ, dite_eq_ite] using this
  refine ⟨Φ, fun η => ?_, fun η μ h => ?_⟩
  · rw [hΦ]; exact (hN _ η).1
  · refine ((hN (fun η => if η < μ then Φ η else 0) μ).2 η h).subset ?_
    rintro ξ ⟨h1, -, h3⟩
    refine ⟨h1.trans h, ?_⟩
    rw [← hΦ]
    simpa [h] using h3

/-- The functions of Lemma 2.1. -/
noncomputable def phi : Omega1 → Omega1 → ℕ := exists_phi.choose

theorem phi_injOn (η : Omega1) : InjOn (phi η) (Iio η) := exists_phi.choose_spec.1 η

theorem phi_close {η μ : Omega1} (h : η ≠ μ) :
    {ξ | ξ < η ∧ ξ < μ ∧ phi η ξ ≤ phi μ ξ + 1 ∧ phi μ ξ ≤ phi η ξ + 1}.Finite := by
  rcases lt_or_gt_of_ne h with h | h
  · exact (exists_phi.choose_spec.2 η μ h).subset fun ξ hξ => ⟨hξ.1, hξ.2.2⟩
  · exact (exists_phi.choose_spec.2 μ η h).subset fun ξ hξ => ⟨hξ.2.1, hξ.2.2.2, hξ.2.2.1⟩

/-! ### The free group -/

/-- The free generators `h k`, `s k` for `k < ω` and `a ξ`, `p ξ` for `ξ < ω₁`. -/
inductive Gen : Type
  | h (k : ℕ)
  | s (k : ℕ)
  | a (ξ : Omega1)
  | p (ξ : Omega1)

/-- The free group on the generators `Gen`. -/
abbrev F : Type := FreeGroup Gen

/-- The free generator `h k`. -/
abbrev fh (k : ℕ) : F := FreeGroup.of (Gen.h k)
/-- The free generator `s k`. -/
abbrev fs (k : ℕ) : F := FreeGroup.of (Gen.s k)
/-- The free generator `a ξ`. -/
abbrev fa (ξ : Omega1) : F := FreeGroup.of (Gen.a ξ)
/-- The free generator `p ξ`. -/
abbrev fp (ξ : Omega1) : F := FreeGroup.of (Gen.p ξ)

open Classical in
/-- The exponent sum of the generator `g`. -/
noncomputable def ex (g : Gen) (w : F) : ℤ :=
  (FreeGroup.lift (fun g' => Multiplicative.ofAdd (if g' = g then (1 : ℤ) else 0)) w).toAdd

@[simp] theorem ex_one (g : Gen) : ex g 1 = 0 := by simp [ex]
@[simp] theorem ex_mul (g : Gen) (v w : F) : ex g (v * w) = ex g v + ex g w := by simp [ex]
@[simp] theorem ex_inv (g : Gen) (w : F) : ex g w⁻¹ = -ex g w := by simp [ex]
open Classical in
@[simp] theorem ex_of (g g' : Gen) : ex g (FreeGroup.of g') = if g' = g then 1 else 0 := by
  simp [ex]

/-- The homomorphism from the free group on `{ξ : ξ < η}` with values `h (φ η ξ) * a ξ`. -/
noncomputable def toA (η : Omega1) : FreeGroup (Iio η) →* F :=
  FreeGroup.lift fun ξ => fh (phi η ξ) * fa ξ

/-- The homomorphism from the free group on `{ξ : ξ < η}` with values `s (φ η ξ)`. -/
noncomputable def toB (η : Omega1) : FreeGroup (Iio η) →* F :=
  FreeGroup.lift fun ξ => fs (phi η ξ)

theorem toA_injective (η : Omega1) : Function.Injective (toA η) := by
  classical
  let r : F →* FreeGroup (Iio η) := FreeGroup.lift fun
    | Gen.a ξ => if h : ξ < η then FreeGroup.of ⟨ξ, h⟩ else 1
    | _ => 1
  have : r.comp (toA η) = MonoidHom.id _ := by
    ext ξ
    have := ξ.2
    simp only [mem_Iio] at this
    simp [r, toA, this]
  exact Function.LeftInverse.injective (g := r) fun x => DFunLike.congr_fun this x

theorem toB_injective (η : Omega1) : Function.Injective (toB η) := by
  classical
  let r : F →* FreeGroup (Iio η) := FreeGroup.lift fun
    | Gen.s k => if h : ∃ ξ : Iio η, phi η ξ = k then FreeGroup.of h.choose else 1
    | _ => 1
  have : r.comp (toB η) = MonoidHom.id _ := by
    ext ξ
    have h : ∃ ξ' : Iio η, phi η ξ' = phi η ξ := ⟨ξ, rfl⟩
    have h2 : h.choose = ξ := Subtype.ext (phi_injOn η h.choose.2 ξ.2 h.choose_spec)
    simp only [MonoidHom.comp_apply, toB, FreeGroup.lift_apply_of, r, MonoidHom.id_apply]
    rw [dite_eq_left h, h2]
  exact Function.LeftInverse.injective (g := r) fun x => DFunLike.congr_fun this x

/-- The subgroup `A η` generated by the elements `h (φ η ξ) * a ξ` with `ξ < η`. -/
noncomputable abbrev A (η : Omega1) : Subgroup F := (toA η).range

/-- The subgroup `B η` generated by the elements `s (φ η ξ)` with `ξ < η`. -/
noncomputable abbrev B (η : Omega1) : Subgroup F := (toB η).range

/-- The isomorphism `A η ≃* B η` with `h (φ η ξ) * a ξ ↦ s (φ η ξ)`. -/
noncomputable def isoAB (η : Omega1) : A η ≃* B η :=
  (MonoidHom.ofInjective (toA_injective η)).symm.trans (MonoidHom.ofInjective (toB_injective η))

theorem isoAB_toA (η : Omega1) (x : FreeGroup (Iio η)) :
    ((isoAB η ⟨toA η x, x, rfl⟩ : B η) : F) = toB η x := by
  have : (MonoidHom.ofInjective (toA_injective η)).symm ⟨toA η x, x, rfl⟩ = x := by
    rw [MulEquiv.symm_apply_eq]; rfl
  rw [isoAB, MulEquiv.trans_apply, this]
  rfl

theorem ex_p_of_mem_A {η : Omega1} {w : F} (h : w ∈ A η) (ξ : Omega1) : ex (Gen.p ξ) w = 0 := by
  obtain ⟨x, rfl⟩ := h
  induction x using FreeGroup.induction_on with
  | one => simp
  | of x => simp [toA]
  | inv_of x h => simpa using h
  | mul x y hx hy => simp [hx, hy]

/-! ### The HNN extension -/

/-- The HNN extension of `F` with the single stable letter belonging to `η`. -/
noncomputable abbrev HN (η : Omega1) : Type := HNNExtension F (A η) (B η) (isoAB η)

/-- The inclusions of `F` in the groups `HN η`. -/
noncomputable abbrev incl (η : Omega1) : F →* HN η := HNNExtension.of

/-- The HNN extension of `F` with the stable letters `b η`, `η < ω₁`, and the relations
`b η * (h (φ η ξ) * a ξ) * (b η)⁻¹ = s (φ η ξ)` for `ξ < η`. It is written as the amalgamated
product over `F` of the HNN extensions with one stable letter; `G_universal` states that it has
the universal property of this presentation. -/
noncomputable def G : Type := PushoutI incl

noncomputable instance : Group G := inferInstanceAs (Group (PushoutI incl))

/-- The inclusion of `HN η` in `G`. -/
noncomputable def inH (η : Omega1) : HN η →* G := PushoutI.of (φ := incl) η

/-- The inclusion of the free group in `G`. -/
noncomputable def io : F →* G := PushoutI.base incl

/-- The stable letters. -/
noncomputable def b (η : Omega1) : G := inH η HNNExtension.t

theorem incl_injective (η : Omega1) : Function.Injective (incl η) := HNNExtension.of_injective _

theorem io_injective : Function.Injective io := PushoutI.base_injective incl_injective

theorem inH_injective (η : Omega1) : Function.Injective (inH η) :=
  PushoutI.of_injective incl_injective η

@[simp] theorem inH_of (η : Omega1) (w : F) : inH η (HNNExtension.of w) = io w :=
  PushoutI.of_apply_eq_base incl η w

/-- The relations of `G`. -/
theorem b_rel {ξ η : Omega1} (h : ξ < η) :
    b η * io (fh (phi η ξ) * fa ξ) = io (fs (phi η ξ)) * b η := by
  have h1 := HNNExtension.t_mul_of (φ := isoAB η) ⟨toA η (FreeGroup.of ⟨ξ, h⟩), _, rfl⟩
  rw [isoAB_toA] at h1
  have h2 := congrArg (inH η) h1
  simpa [toA, toB, b] using h2

/-- `G` has the universal property of the HNN extension: homomorphisms from `G` are the same as
homomorphisms from `F` with a choice of images of the stable letters that satisfies the
relations. -/
theorem G_universal {K : Type*} [Group K] (f : F →* K) (c : Omega1 → K)
    (hc : ∀ ξ η, ξ < η → c η * f (fh (phi η ξ) * fa ξ) * (c η)⁻¹ = f (fs (phi η ξ))) :
    ∃! g : G →* K, g.comp io = f ∧ ∀ η, g (b η) = c η := by
  have key : ∀ η, ∀ a : A η, c η * f ↑a = f (isoAB η a : F) * c η := by
    rintro η ⟨_, x, rfl⟩
    rw [isoAB_toA, ← mul_inv_eq_iff_eq_mul]
    have : (MulAut.conj (c η)).toMonoidHom.comp (f.comp (toA η)) = f.comp (toB η) := by
      ext ξ
      simpa [toA, toB] using hc ξ η ξ.2
    simpa using DFunLike.congr_fun this x
  let L : ∀ η, HN η →* K := fun η => HNNExtension.lift f (c η) (key η)
  have hL : ∀ η, (L η).comp (incl η) = f := by intro η; ext x; simp [L]
  refine ⟨PushoutI.lift L f hL, ⟨?_, fun η => ?_⟩, ?_⟩
  · ext x; exact PushoutI.lift_base L f hL _
  · exact (PushoutI.lift_of L f hL _).trans (HNNExtension.lift_t ..)
  · rintro g ⟨h1, h2⟩
    refine PushoutI.hom_ext (fun η => HNNExtension.hom_ext ?_ ?_) ?_
    · ext x
      have := DFunLike.congr_fun h1 (FreeGroup.of x)
      simp only [MonoidHom.comp_apply, PushoutI.lift_of, L, HNNExtension.lift_of]
      rw [← this]
      exact congrArg g (inH_of η _)
    · simp only [MonoidHom.comp_apply, PushoutI.lift_of, L, HNNExtension.lift_t]
      exact h2 η
    · ext x
      simp only [MonoidHom.comp_apply, PushoutI.lift_base]
      exact DFunLike.congr_fun h1 _

theorem t_mul_notMem (η : Omega1) (u : F) :
    (HNNExtension.t * HNNExtension.of u : HN η) ∉ (incl η).range := by
  intro h
  let w : HNNExtension.NormalWord.ReducedWord F (A η) (B η) :=
    { head := 1, toList := [(1, u)], chain := by simp }
  have := HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range (isoAB η) w
    (by simpa [w, HNNExtension.NormalWord.ReducedWord.prod] using h)
  simp [w] at this

theorem t_conj_mem {η : Omega1} {w : F}
    (h : (HNNExtension.t * HNNExtension.of w * HNNExtension.t⁻¹ : HN η) ∈ (incl η).range) :
    w ∈ A η := by
  by_contra hw
  let v : HNNExtension.NormalWord.ReducedWord F (A η) (B η) :=
    { head := 1, toList := [(1, w), (-1, 1)], chain := by simp [hw] }
  have := HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range (isoAB η) v
    (by simpa [v, HNNExtension.NormalWord.ReducedWord.prod] using h)
  simp [v] at this

/-- Reduced words in the amalgamated product are not in `F`. -/
theorem word_notMem (L : List (Σ η, HN η)) (hL : L ≠ [])
    (h1 : ∀ l ∈ L, l.2 ∉ (incl l.1).range) (h2 : L.IsChain fun l l' => l.1 ≠ l'.1) :
    (L.map fun l => inH l.1 l.2).prod ∉ io.range := by
  intro h
  let w : CoprodI.Word HN := ⟨L, fun l hl h => h1 l hl (h ▸ one_mem _), h2⟩
  have := PushoutI.Reduced.eq_empty_of_mem_range (φ := incl) (w := w) incl_injective h1 (by
    rw [CoprodI.Word.prod, map_list_prod, List.map_map]
    exact h)
  exact hL (congrArg CoprodI.Word.toList this)

theorem inH_mem {η : Omega1} {x : HN η} : inH η x ∈ io.range ↔ x ∈ (incl η).range := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, inH_injective η (by rw [← hw]; exact inH_of η w)⟩
  · rintro ⟨w, rfl⟩
    exact ⟨w, (inH_of η w).symm⟩

theorem b_mul_eq (η : Omega1) (u : F) :
    b η * io u = inH η (HNNExtension.t * HNNExtension.of u) := by simp [b]

/-- (2.2), first part. -/
theorem b_mul_notMem (η : Omega1) (u : F) : b η * io u ∉ io.range := by
  rw [b_mul_eq, inH_mem]; exact t_mul_notMem η u

/-- (2.2), first part. -/
theorem b_mul_inj {η μ : Omega1} {u v : F} (h : b η * io u = b μ * io v) : η = μ ∧ u = v := by
  by_cases hη : η = μ
  · subst hη
    exact ⟨rfl, io_injective (mul_left_cancel h)⟩
  · refine absurd ?_ (b_mul_notMem η u)
    have : b η * io u ∈ (inH η).range ⊓ (inH μ).range :=
      ⟨⟨_, (b_mul_eq η u).symm⟩, ⟨_, by rw [h]; exact (b_mul_eq μ v).symm⟩⟩
    exact (PushoutI.inf_of_range_eq_base_range (φ := incl) incl_injective hη).le this

theorem b_inj {η μ : Omega1} (h : b η = b μ) : η = μ :=
  (b_mul_inj (u := 1) (v := 1) (by simpa using h)).1

/-- (2.2), second part. -/
theorem b_conj_mem {μ η : Omega1} {w : F} (h : b μ * io w * (b η)⁻¹ ∈ io.range) :
    μ = η ∧ w ∈ A η := by
  obtain ⟨v, hv⟩ := h
  by_cases hμ : μ = η
  · subst hμ
    refine ⟨rfl, t_conj_mem (inH_mem.mp ⟨v, ?_⟩)⟩
    rw [hv]; simp [b]
  · refine absurd ?_ (b_mul_notMem μ w)
    have h1 : b μ * io w = inH η (HNNExtension.of v * HNNExtension.t) := by
      rw [map_mul, inH_of, hv]; simp [b]
    have : b μ * io w ∈ (inH μ).range ⊓ (inH η).range :=
      ⟨⟨_, (b_mul_eq μ w).symm⟩, ⟨_, h1.symm⟩⟩
    exact (PushoutI.inf_of_range_eq_base_range (φ := incl) incl_injective hμ).le this

theorem t_notMem (η : Omega1) : (HNNExtension.t : HN η) ∉ (incl η).range := by
  simpa using t_mul_notMem η 1

theorem t_inv_notMem (η : Omega1) : (HNNExtension.t⁻¹ : HN η) ∉ (incl η).range := by
  rw [inv_mem_iff]; exact t_notMem η

/-- (2.2), second part. -/
theorem b_conj_inj {μ η μ' η' : Omega1} {w w' : F} (hn : b μ * io w * (b η)⁻¹ ∉ io.range)
    (h : b μ * io w * (b η)⁻¹ = b μ' * io w' * (b η')⁻¹) : μ = μ' ∧ η = η' ∧ w = w' := by
  by_cases hμ : μ = μ'
  · subst hμ
    have h1 : b η * io w⁻¹ = b η' * io w'⁻¹ := by
      have := congrArg (·⁻¹) (mul_left_cancel ((mul_assoc _ _ _).symm.trans
        (h.trans (mul_assoc _ _ _))))
      simpa using this
    obtain ⟨h2, h3⟩ := b_mul_inj h1
    exact ⟨rfl, h2, inv_injective h3⟩
  · exfalso
    by_cases hη : η = η'
    · subst hη
      exact hμ (b_mul_inj (mul_right_cancel h)).1
    have hw : (b μ')⁻¹ * (b μ * io w * (b η)⁻¹) * b η' = io w' := by
      rw [h]; simp [mul_assoc]
    by_cases h3 : μ = η
    · subst h3
      refine word_notMem [⟨μ', HNNExtension.t⁻¹⟩,
        ⟨μ, HNNExtension.t * HNNExtension.of w * HNNExtension.t⁻¹⟩, ⟨η', HNNExtension.t⟩]
        (by simp) ?_ (by simp [Ne.symm hμ, hη]) ⟨w', ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        refine ⟨t_inv_notMem _, fun h => hn ?_, t_notMem _⟩
        simpa [b] using inH_mem.mpr h
      · rw [← hw]; simp [b, mul_assoc]
    · refine word_notMem [⟨μ', HNNExtension.t⁻¹⟩, ⟨μ, HNNExtension.t * HNNExtension.of w⟩,
        ⟨η, HNNExtension.t⁻¹⟩, ⟨η', HNNExtension.t⟩]
        (by simp) ?_ (by simp [Ne.symm hμ, hη, h3]) ⟨w', ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨t_inv_notMem _, t_mul_notMem _ _, t_inv_notMem _, t_notMem _⟩
      · rw [← hw]; simp [b, mul_assoc]

/-! ### The cardinality -/

theorem mk_G : #G = ℵ₁ := by
  apply le_antisymm
  · let f : FreeGroup (Gen ⊕ Omega1) →* G := FreeGroup.lift (Sum.elim (fun g => io (.of g)) b)
    have hio : ∀ w, io w ∈ f.range := by
      intro w
      refine ⟨FreeGroup.map Sum.inl w, ?_⟩
      have : (f.comp (FreeGroup.map Sum.inl)) = io := by ext; simp [f]
      exact DFunLike.congr_fun this w
    have hf : Function.Surjective f := by
      intro x
      change x ∈ f.range
      refine PushoutI.induction_on (φ := incl) (motive := fun x => x ∈ f.range) x
        (fun η g => ?_) hio (fun x y hx hy => mul_mem hx hy)
      refine HNNExtension.induction_on (motive := fun g => inH η g ∈ f.range) g
        (fun w => by rw [inH_of]; exact hio w) ⟨.of (Sum.inr η), by simp [f, b]⟩
        (fun x y hx hy => by rw [map_mul]; exact mul_mem hx hy)
        (fun x hx => by rw [map_inv]; exact inv_mem hx)
    refine (mk_le_of_surjective hf).trans ?_
    have hG : #Gen ≤ ℵ₁ := by
      let g : ℕ ⊕ ℕ ⊕ Omega1 ⊕ Omega1 → Gen :=
        Sum.elim Gen.h (Sum.elim Gen.s (Sum.elim Gen.a Gen.p))
      have hg : Function.Surjective g := by
        rintro (k | k | ξ | ξ)
        exacts [⟨.inl k, rfl⟩, ⟨.inr (.inl k), rfl⟩, ⟨.inr (.inr (.inl ξ)), rfl⟩,
          ⟨.inr (.inr (.inr ξ)), rfl⟩]
      refine (mk_le_of_surjective hg).trans ?_
      have h0 : ℵ₀ ≤ ℵ₁ := aleph0_le_aleph 1
      simp only [mk_sum, lift_id, mk_nat, mk_omega1]
      exact add_le_of_le h0 h0 (add_le_of_le h0 h0 (add_le_of_le h0 le_rfl le_rfl))
    have : Nonempty (Gen ⊕ Omega1) := ⟨.inl (.h 0)⟩
    rw [mk_freeGroup]
    refine max_le ?_ (aleph0_le_aleph 1)
    simp only [mk_sum, lift_id, mk_omega1]
    exact add_le_of_le (aleph0_le_aleph 1) hG le_rfl
  · rw [← mk_omega1]
    exact mk_le_of_injective (f := b) fun _ _ h => b_inj h

end ThinSubsetsAlephOne

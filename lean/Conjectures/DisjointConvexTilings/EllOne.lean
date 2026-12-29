module

public import Conjectures.DisjointConvexTilings.Examples
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Remark 1: the hypothesis on the space cannot be dropped

If `Γ` is infinite and `|Γ| ^ ℵ₀ = |Γ|`, then `ℓ₁(Γ)` has a disjoint tiling by closed balls of
radius one (Klee) and also a disjoint tiling by bounded rotund bodies. Both tilings are built by the
same transfinite greedy procedure.
-/

@[expose] public section

namespace DisjointConvexTilings

open Set Metric Topology Pointwise Filter Cardinal

universe u

section Greedy

variable {E Γ : Type u}

/-- A transfinite greedy choice of pairwise disjoint sets that cover `E`. The set `N (γ, x)`
contains `x`, and it avoids an earlier set `N (β, a)` as soon as `x ∉ N (β, a)` and `γ` is fresh. -/
lemma exists_greedy (hE : #E ≤ #Γ) (hΓ : ℵ₀ < #Γ) (supp : E → Set Γ)
    (hsupp : ∀ x, (supp x).Countable) (N : Γ × E → Set E) (hmem : ∀ γ x, x ∈ N (γ, x))
    (hdis : ∀ β a γ x, γ ∉ supp a → γ ≠ β → γ ∉ supp x → x ∉ N (β, a) →
      Disjoint (N (β, a)) (N (γ, x))) :
    ∃ I : Set (Γ × E), (∀ x, ∃ p ∈ I, x ∈ N p) ∧
      ∀ p ∈ I, ∀ q ∈ I, p ≠ q → Disjoint (N p) (N q) := by
  classical
  obtain ⟨r, hr, hord⟩ := Cardinal.exists_ord_eq E
  -- a fresh coordinate exists at every step
  have hfresh : ∀ (x : E) (h : ∀ y, r y x → Γ × E), ∃ γ, γ ∉ supp x ∧
      ∀ y (hy : r y x), γ ≠ (h y hy).1 ∧ γ ∉ supp (h y hy).2 := by
    intro x h
    by_contra! hcon
    have hcov : (univ : Set Γ) ⊆ supp x ∪
        ⋃ y : {y // r y x}, insert (h y.1 y.2).1 (supp (h y.1 y.2).2) := by
      intro γ _
      by_cases hγ : γ ∈ supp x
      · exact Or.inl hγ
      · obtain ⟨y, hy, h'⟩ := hcon γ hγ
        refine Or.inr (mem_iUnion.2 ⟨⟨y, hy⟩, ?_⟩)
        by_cases h1 : γ = (h y hy).1
        · exact Or.inl h1
        · exact Or.inr (h' h1)
    have h1 : #{y // r y x} < #E := by
      have := Cardinal.card_typein_lt x hord
      rwa [Ordinal.card_typein] at this
    have h2 : #(⋃ y : {y // r y x}, insert (h y.1 y.2).1 (supp (h y.1 y.2).2) : Set Γ) < #Γ := by
      refine (Cardinal.mk_iUnion_le _).trans_lt ?_
      refine (mul_le_mul_right (ciSup_le' fun y => ?_) _).trans_lt
        (Cardinal.mul_lt_of_lt hΓ.le (h1.trans_le hE) hΓ)
      exact Cardinal.le_aleph0_iff_set_countable.2 ((hsupp _).insert _)
    have h3 := (Cardinal.mk_le_mk_of_subset hcov).trans (Cardinal.mk_union_le _ _)
    rw [Cardinal.mk_univ] at h3
    exact h3.not_gt (Cardinal.add_lt_of_lt hΓ.le
      ((Cardinal.le_aleph0_iff_set_countable.2 (hsupp x)).trans_lt hΓ) h2)
  let F : ∀ x, (∀ y, r y x → Γ × E) → Γ × E := fun x h =>
    if hx : ∃ y, ∃ hy : r y x, x ∈ N (h y hy) then h hx.choose hx.choose_spec.choose
    else ((hfresh x h).choose, x)
  let f : E → Γ × E := hr.wf.fix F
  have hf : ∀ x, f x = F x fun y _ => f y := fun x => hr.wf.fix_eq F x
  have hspec : ∀ x, (∃ y, r y x ∧ f x = f y ∧ x ∈ N (f x)) ∨
      ((f x).2 = x ∧ (∀ y, r y x → x ∉ N (f y)) ∧ (f x).1 ∉ supp x ∧
        ∀ y, r y x → (f x).1 ≠ (f y).1 ∧ (f x).1 ∉ supp (f y).2) := by
    intro x
    by_cases hx : ∃ y, ∃ hy : r y x, x ∈ N (f y)
    · left
      have : f x = f hx.choose := by rw [hf]; exact dite_eq_left hx
      exact ⟨hx.choose, hx.choose_spec.choose, this, this ▸ hx.choose_spec.choose_spec⟩
    · right
      have : f x = ((hfresh x fun y _ => f y).choose, x) := by rw [hf]; exact dite_eq_right hx
      rw [this]
      refine ⟨rfl, fun y hy h => hx ⟨y, hy, h⟩, (hfresh x fun y _ => f y).choose_spec⟩
  have hP : ∀ x, x ∈ N (f x) ∧ ∀ y, r y x → f x = f y ∨ Disjoint (N (f y)) (N (f x)) := by
    intro x
    induction x using hr.wf.induction with
    | _ x ih =>
      rcases hspec x with ⟨z, hz, hxz, hxN⟩ | ⟨h1, h2, h3, h4⟩
      · refine ⟨hxN, fun y hy => ?_⟩
        rw [hxz]
        rcases trichotomous_of r y z with h | rfl | h
        · exact (ih z hz).2 y h
        · exact Or.inl rfl
        · exact ((ih y hy).2 z h).imp Eq.symm fun h' => h'.symm
      · have hfx : f x = ((f x).1, x) := Prod.ext rfl h1
        refine ⟨by rw [hfx]; exact hmem _ _, fun y hy => Or.inr ?_⟩
        rw [hfx]
        exact hdis (f y).1 (f y).2 _ x (h4 y hy).2 (h4 y hy).1 h3 (h2 y hy)
  refine ⟨range f, fun x => ⟨f x, ⟨x, rfl⟩, (hP x).1⟩, ?_⟩
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
  rcases trichotomous_of r x y with h | rfl | h
  · exact ((hP y).2 x h).resolve_left hne.symm
  · exact absurd rfl hne
  · exact (((hP x).2 y h).resolve_left hne).symm

end Greedy

/-- The Banach space `ℓ₁(Γ)`. -/
abbrev Ell1 (Γ : Type u) : Type u := lp (fun _ : Γ => ℝ) 1

section Ell1

variable {Γ : Type u}

lemma Ell1.hasSum_norm (x : Ell1 Γ) : HasSum (fun γ => |x γ|) ‖x‖ := by
  simpa using lp.hasSum_norm (p := 1) (by simp) x

lemma Ell1.abs_le (x : Ell1 Γ) (γ : Γ) : |x γ| ≤ ‖x‖ := lp.norm_apply_le_norm one_ne_zero x γ

lemma Ell1.countable_support (x : Ell1 Γ) : {γ | x γ ≠ 0}.Countable := by
  have := (Ell1.hasSum_norm x).summable.countable_support
  simpa [Function.support] using this

/-- If `|Γ| ^ ℵ₀ = |Γ|`, then `ℓ₁(Γ)` has at most `|Γ|` elements. -/
lemma Ell1.mk_le [Infinite Γ] (hΓ : #Γ ^ ℵ₀ = #Γ) : #(Ell1 Γ) ≤ #Γ := by
  classical
  have hcont : 𝔠 ≤ #Γ := by
    rw [← two_power_aleph0, ← hΓ]
    exact Cardinal.power_le_power_right ((natCast_lt_aleph0 (n := 2)).le.trans (aleph0_le_mk Γ))
  let dec : (ℕ → Γ × ULift.{u} ℝ) → Γ → ℝ := fun s γ =>
    if h : ∃ n, (s n).1 = γ then (s h.choose).2.down else 0
  have hsurj : ∀ x : Ell1 Γ, ∃ s, dec s = x := by
    intro x
    obtain ⟨e, he⟩ : ∃ e : ℕ → Γ, {γ | x γ ≠ 0} ⊆ range e := by
      rcases Set.eq_empty_or_nonempty {γ | x γ ≠ 0} with h | h
      · exact ⟨fun _ => Classical.arbitrary Γ, by rw [h]; exact empty_subset _⟩
      · obtain ⟨e, he⟩ := (Ell1.countable_support x).exists_eq_range h
        exact ⟨e, he.subset⟩
    refine ⟨fun n => (e n, ⟨x (e n)⟩), funext fun γ => ?_⟩
    by_cases h : ∃ n, e n = γ
    · simp only [dec]
      rw [dite_eq_left h, h.choose_spec]
    · simp only [dec]
      rw [dite_eq_right h]
      by_contra hne
      exact h (he (Ne.symm hne))
  choose s hs using hsurj
  have hinj : Function.Injective s := fun x y hxy => lp.ext (by rw [← hs x, ← hs y, hxy])
  calc #(Ell1 Γ) ≤ #(ℕ → Γ × ULift.{u} ℝ) := Cardinal.mk_le_of_injective hinj
    _ = (#Γ * 𝔠) ^ ℵ₀ := by simp [Cardinal.mk_real]
    _ = #Γ ^ ℵ₀ := by rw [Cardinal.mul_eq_left (aleph0_le_mk Γ) hcont Cardinal.continuum_ne_zero]
    _ = #Γ := hΓ

lemma aleph0_lt_of_power [Infinite Γ] (hΓ : #Γ ^ ℵ₀ = #Γ) : ℵ₀ < #Γ := by
  refine aleph0_lt_continuum.trans_le ?_
  rw [← two_power_aleph0, ← hΓ]
  exact Cardinal.power_le_power_right ((natCast_lt_aleph0 (n := 2)).le.trans (aleph0_le_mk Γ))

open Classical in
/-- The vector with the value `s` at `γ` and zero elsewhere. -/
noncomputable def Ell1.vec (γ : Γ) (s : ℝ) : Ell1 Γ := lp.single 1 γ s

open Classical in
lemma Ell1.vec_apply (γ : Γ) (s : ℝ) (δ : Γ) : Ell1.vec γ s δ = if δ = γ then s else 0 := by
  by_cases h : δ = γ
  · subst h; simp [Ell1.vec]
  · simp [Ell1.vec, h]

lemma Ell1.vec_self (γ : Γ) (s : ℝ) : Ell1.vec γ s γ = s := by simp [Ell1.vec_apply]

lemma Ell1.vec_ne {γ δ : Γ} (h : δ ≠ γ) (s : ℝ) : Ell1.vec γ s δ = 0 := by
  simp [Ell1.vec_apply, h]

lemma Ell1.norm_vec (γ : Γ) (s : ℝ) : ‖Ell1.vec γ s‖ = |s| := by
  classical
  exact lp.norm_single (E := fun _ : Γ => ℝ) (p := 1) zero_lt_one γ s

/-- The norm splits off a coordinate. -/
lemma Ell1.norm_split (x : Ell1 Γ) (γ : Γ) : ‖x‖ = ‖x - Ell1.vec γ (x γ)‖ + |x γ| := by
  classical
  have := lp.norm_sub_norm_compl_sub_single (p := 1) (by simp) x {γ}
  simp only [ENNReal.toReal_one, Real.rpow_one, Finset.sum_singleton, Real.norm_eq_abs] at this
  change ‖x‖ - ‖x - Ell1.vec γ (x γ)‖ = _ at this
  linarith

/-- If `|Γ| ^ ℵ₀ = |Γ|`, a family of bounded convex bodies with the greedy property gives a
disjoint tiling. -/
lemma Ell1.exists_tiling [Infinite Γ] (hΓ : #Γ ^ ℵ₀ = #Γ) (N : Γ × Ell1 Γ → Set (Ell1 Γ))
    (hbody : ∀ p, IsConvexBody (N p)) (hne : ∀ p, N p ≠ Set.univ) (hmem : ∀ γ x, x ∈ N (γ, x))
    (hdis : ∀ β a γ x, a γ = 0 → γ ≠ β → x γ = 0 → x ∉ N (β, a) →
      Disjoint (N (β, a)) (N (γ, x))) :
    ∃ T : Set (Set (Ell1 Γ)), IsDisjointTiling T ∧ ∀ C ∈ T, ∃ p, C = N p := by
  obtain ⟨I, hcov, hI⟩ := exists_greedy (Ell1.mk_le hΓ) (aleph0_lt_of_power hΓ)
    (fun x : Ell1 Γ => {γ | x γ ≠ 0}) Ell1.countable_support N hmem
    (fun β a γ x h1 h2 h3 h4 => hdis β a γ x (not_not.1 h1) h2 (not_not.1 h3) h4)
  have hd : (N '' I).PairwiseDisjoint id := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
    exact hI p hp q hq fun h => hpq (h ▸ rfl)
  refine ⟨N '' I, ⟨⟨?_, ?_, ?_, ?_⟩, hd⟩, ?_⟩
  · obtain ⟨p, hp, -⟩ := hcov 0
    obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem _).1 (hne p)
    obtain ⟨q, hq, hxq⟩ := hcov x
    exact ⟨N p, ⟨p, hp, rfl⟩, N q, ⟨q, hq, rfl⟩, fun h => hx (h ▸ hxq)⟩
  · rintro _ ⟨p, -, rfl⟩; exact hbody p
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨p, hp, hx⟩ := hcov x
    exact ⟨N p, ⟨p, hp, rfl⟩, hx⟩
  · exact fun C hC C' hC' hne' => (hd hC hC' hne').mono interior_subset interior_subset
  · rintro _ ⟨p, -, rfl⟩; exact ⟨p, rfl⟩

lemma Ell1.ball_disjoint (β : Γ) (a : Ell1 Γ) (γ : Γ) (x : Ell1 Γ) (ha : a γ = 0) (hne : γ ≠ β)
    (hx : x γ = 0) (hxN : x ∉ closedBall (a + Ell1.vec β 1) 1) :
    Disjoint (closedBall (a + Ell1.vec β 1) 1) (closedBall (x + Ell1.vec γ 1) 1) := by
  rw [mem_closedBall, not_le, dist_eq_norm] at hxN
  refine closedBall_disjoint_closedBall ?_
  have h1 := Ell1.norm_split (x + Ell1.vec γ 1 - (a + Ell1.vec β 1)) γ
  have h2 : (x + Ell1.vec γ 1 - (a + Ell1.vec β 1)) γ = 1 := by
    simp [Ell1.vec_self, Ell1.vec_ne hne, ha, hx]
  rw [h2, show x + Ell1.vec γ 1 - (a + Ell1.vec β 1) - Ell1.vec γ 1 =
    x - (a + Ell1.vec β 1) by abel, abs_one] at h1
  rw [dist_comm, dist_eq_norm, h1]
  linarith

/-- **Remark 1, first part (Klee).** If `Γ` is infinite and `|Γ| ^ ℵ₀ = |Γ|`, then `ℓ₁(Γ)` has a
disjoint tiling by closed balls of radius one. -/
theorem ell1_disjointTiling_balls [Infinite Γ] (hΓ : #Γ ^ ℵ₀ = #Γ) :
    ∃ T : Set (Set (Ell1 Γ)), IsDisjointTiling T ∧ ∀ C ∈ T, ∃ a, C = closedBall a 1 := by
  obtain ⟨T, hT, h⟩ := Ell1.exists_tiling hΓ (fun p => closedBall (p.2 + Ell1.vec p.1 1) 1)
    (fun p => ⟨convex_closedBall _ _, isClosed_closedBall, _, interior_mono ball_subset_closedBall
      (by rw [isOpen_ball.interior_eq]; exact mem_ball_self one_pos)⟩)
    (fun p h => by
      have : p.2 + Ell1.vec p.1 1 + Ell1.vec p.1 2 ∈ closedBall (p.2 + Ell1.vec p.1 1) 1 :=
        h ▸ mem_univ _
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Ell1.norm_vec] at this
      norm_num at this)
    (fun γ x => by simp [mem_closedBall, dist_eq_norm, Ell1.norm_vec]) Ell1.ball_disjoint
  exact ⟨T, hT, fun C hC => by obtain ⟨p, rfl⟩ := h C hC; exact ⟨_, rfl⟩⟩

/-- For infinite `Γ` with `|Γ| ^ ℵ₀ = |Γ|` the space `ℓ₁(Γ)` is not weakly compactly generated. -/
theorem ell1_not_isWCG [Infinite Γ] (hΓ : #Γ ^ ℵ₀ = #Γ) : ¬ IsWCG (Ell1 Γ) := fun h => by
  obtain ⟨T, hT, -⟩ := ell1_disjointTiling_balls hΓ
  exact no_disjointTiling h T hT

end Ell1

end DisjointConvexTilings

import Conjectures.GorensteinFourSI.Frame
import Conjectures.SubmaximalMinorsGin.Dimension
import Mathlib.Algebra.MvPolynomial.Supported

/-!
# Spaces that grow slowly under three independent multipliers

A finite-dimensional space of vectors of rational functions whose dimension grows by at most `r`
under multiplication by three independent quadrics has dimension at most `r (r - 1) / 2`. The proof
compares leading monomials and counts lattice points.
-/

namespace GorensteinFourSI

open MvPolynomial Module Submodule

section Count

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Adding two independent shifts to a finite set of lattice points. -/
def grow (a b : G) (E : Finset G) : Finset G := E ∪ E.image (· + a) ∪ E.image (· + b)

theorem mem_grow {a b x : G} {E : Finset G} :
    x ∈ grow a b E ↔ x ∈ E ∨ (∃ y ∈ E, y + a = x) ∨ ∃ y ∈ E, y + b = x := by
  simp only [grow, Finset.mem_union, Finset.mem_image, or_assoc]

/-- A finite set of lattice points that grows by `g` under two independent shifts has at most
`g (g - 1) / 2` elements. -/
theorem two_mul_card_le {a b : G} {φ ψ : G →+ ℤ} (hφa : φ a = 0) (hφb : 0 < φ b) (hψ : 0 < ψ a)
    (E : Finset G) : ∀ g, (grow a b E).card ≤ E.card + g → 2 * E.card ≤ g * (g - 1) := by
  induction hn : E.card using Nat.strong_induction_on generalizing E with
  | _ n ih =>
  subst hn
  intro g hg
  rcases E.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨x₀, hx₀, hmin⟩ := E.exists_min_image φ hne
  set E₁ := E.filter fun x => φ x = φ x₀ with hE₁
  set E₂ := E.filter fun x => ¬ φ x = φ x₀ with hE₂
  have hcard : E₁.card + E₂.card = E.card := Finset.card_filter_add_card_filter_not _
  have hne₁ : E₁.Nonempty := ⟨x₀, Finset.mem_filter.2 ⟨hx₀, rfl⟩⟩
  obtain ⟨x₁, hx₁, hmax⟩ := E₁.exists_max_image ψ hne₁
  have hx₁E := (Finset.mem_filter.1 hx₁).1
  have hx₁φ := (Finset.mem_filter.1 hx₁).2
  have hnew : x₁ + a ∉ E := by
    intro h
    have := hmax _ (Finset.mem_filter.2 ⟨h, by rw [map_add, hφa, add_zero, hx₁φ]⟩)
    rw [map_add] at this
    omega
  -- the first row and the growth of the rest
  have h1 : (grow a b E₂).card + (E₁.card + 1) ≤ (grow a b E).card := by
    rw [← Finset.card_insert_of_notMem (a := x₁ + a) (s := E₁) fun h =>
      hnew (Finset.mem_filter.1 h).1]
    rw [← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card (Finset.union_subset ?_ ?_)
      · intro x hx
        rw [mem_grow] at hx ⊢
        rcases hx with h | ⟨y, h, rfl⟩ | ⟨y, h, rfl⟩
        · exact Or.inl (Finset.mem_filter.1 h).1
        · exact Or.inr (Or.inl ⟨y, (Finset.mem_filter.1 h).1, rfl⟩)
        · exact Or.inr (Or.inr ⟨y, (Finset.mem_filter.1 h).1, rfl⟩)
      · intro x hx
        rw [mem_grow]
        rcases Finset.mem_insert.1 hx with rfl | h
        · exact Or.inr (Or.inl ⟨x₁, hx₁E, rfl⟩)
        · exact Or.inl (Finset.mem_filter.1 h).1
    · rw [Finset.disjoint_left]
      intro x hx hx'
      have h2 : φ x = φ x₀ := by
        rcases Finset.mem_insert.1 hx' with rfl | h
        · rw [map_add, hφa, add_zero, hx₁φ]
        · exact (Finset.mem_filter.1 h).2
      have h3 : ∀ y ∈ E₂, φ x₀ < φ y := fun y hy =>
        lt_of_le_of_ne (hmin y (Finset.mem_filter.1 hy).1) (Ne.symm (Finset.mem_filter.1 hy).2)
      rcases mem_grow.1 hx with h | ⟨y, h, rfl⟩ | ⟨y, h, rfl⟩
      · exact (h3 x h).ne' h2
      · have := h3 y h
        rw [map_add] at h2
        omega
      · have := h3 y h
        rw [map_add] at h2
        omega
  -- the ends of the chains in the second direction
  have h2 : E.card + (E₁.card + 1) ≤ (grow a b E).card := by
    have hend : ∀ x, ∃ t : ℕ, x + (t + 1) • b ∉ E := by
      intro x
      by_contra! h
      refine Set.infinite_of_injective_forall_mem (s := (E : Set G))
        (f := fun t : ℕ => x + (t + 1) • b) (fun t t' h' => ?_) h E.finite_toSet
      have h3 := congrArg φ (add_left_cancel h')
      rw [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at h3
      have h4 := mul_right_cancel₀ hφb.ne' h3
      push_cast at h4
      omega
    let t : G → ℕ := fun x => Nat.find (hend x)
    let f : G → G := fun x => x + (t x + 1) • b
    have hf : ∀ x, f x ∉ E := fun x => Nat.find_spec (hend x)
    have hf' : ∀ x ∈ E₁, ∃ y ∈ E, y + b = f x := by
      intro x hx
      refine ⟨x + t x • b, ?_, by simp only [f]; rw [add_nsmul, one_nsmul, add_assoc]⟩
      rcases h3 : t x with _ | m
      · rw [zero_nsmul, add_zero]
        exact (Finset.mem_filter.1 hx).1
      · exact not_not.1 (Nat.find_min (hend x) (show m < t x by omega))
    have hfφ : ∀ x, φ (f x) = φ x + (t x + 1) * φ b := by
      intro x
      simp only [f]
      rw [map_add, map_nsmul, nsmul_eq_mul]
      push_cast
      rfl
    have hinj : Set.InjOn f E₁ := by
      intro x hx y hy hxy
      have h3 := congrArg φ hxy
      rw [hfφ, hfφ, (Finset.mem_filter.1 hx).2, (Finset.mem_filter.1 hy).2] at h3
      have h4 := mul_right_cancel₀ hφb.ne' (add_left_cancel h3)
      have h5 : t x = t y := by omega
      simp only [f] at hxy
      rw [h5] at hxy
      exact add_right_cancel hxy
    have hx₁f : x₁ + a ∉ E₁.image f := by
      intro h
      obtain ⟨y, hy, h3⟩ := Finset.mem_image.1 h
      have h4 := congrArg φ h3
      rw [hfφ, map_add, hφa, (Finset.mem_filter.1 hy).2, hx₁φ] at h4
      have : 0 < ((t y : ℤ) + 1) * φ b := by positivity
      omega
    rw [← Finset.card_image_of_injOn hinj, ← Finset.card_insert_of_notMem hx₁f,
      ← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card (Finset.union_subset ?_ ?_)
      · exact fun x hx => mem_grow.2 (Or.inl hx)
      · intro x hx
        rw [mem_grow]
        rcases Finset.mem_insert.1 hx with rfl | h
        · exact Or.inr (Or.inl ⟨x₁, hx₁E, rfl⟩)
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
          exact Or.inr (Or.inr (hf' y hy))
    · rw [Finset.disjoint_left]
      intro x hx hx'
      rcases Finset.mem_insert.1 hx' with rfl | h
      · exact hnew hx
      · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 h
        exact hf y hx
  have h3 : 0 < E₁.card := hne₁.card_pos
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 2 := ⟨g - 2, by omega⟩
  have h4 := ih E₂.card (by omega) E₂ rfl (g' + 1) (by omega)
  have h5 : (g' + 2) * (g' + 2 - 1) = (g' + 1) * (g' + 1 - 1) + 2 * (g' + 1) := by
    rw [show g' + 2 - 1 = g' + 1 by omega, show g' + 1 - 1 = g' by omega]
    ring
  omega

end Count

section Leading

variable {K : Type*} [Field K] {τ : Type*}

/-- The leading monomials of a finite-dimensional space of polynomials. -/
theorem exists_leading (ord : MonomialOrder τ) (P : Submodule K (MvPolynomial τ K))
    [FiniteDimensional K P] : ∃ E : Finset (τ →₀ ℕ), E.card = finrank K P ∧
      ∀ d ∈ E, ∃ f ∈ P, f ≠ 0 ∧ ord.degree f = d := by
  classical
  let S : Set (τ →₀ ℕ) := {d | ∃ f ∈ P, f ≠ 0 ∧ ord.degree f = d}
  have hS : S.Finite := by
    by_contra h
    obtain ⟨A, hA, hAc⟩ := Set.Infinite.exists_subset_card_eq h (finrank K P + 1)
    have := SubmaximalMinorsGin.card_le_finrank ord (V := P) A fun a ha => hA ha
    omega
  refine ⟨hS.toFinset, le_antisymm (SubmaximalMinorsGin.card_le_finrank ord _ fun a ha =>
    hS.mem_toFinset.1 ha) ?_, fun d hd => hS.mem_toFinset.1 hd⟩
  let ev : P →ₗ[K] (hS.toFinset → K) :=
    { toFun := fun f d => (f : MvPolynomial τ K).coeff d
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  have hinj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    by_contra h0
    have h1 : (f : MvPolynomial τ K) ≠ 0 := fun h => h0 (Subtype.ext h)
    exact ord.coeff_degree_ne_zero_iff.2 h1
      (congrFun hf ⟨_, hS.mem_toFinset.2 ⟨f, f.2, h1, rfl⟩⟩)
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [finrank_fintype_fun_eq_card, Fintype.card_coe] at this

/-- Spaces of polynomials that grow slowly under three multipliers with independent leading
monomials are small. -/
theorem two_mul_finrank_le_of_leading (ord : MonomialOrder τ) {P Q : Submodule K (MvPolynomial τ K)}
    [FiniteDimensional K P] [FiniteDimensional K Q] {m₀ m₁ m₂ : MvPolynomial τ K} (h₀ : m₀ ≠ 0)
    (h₁ : m₁ ≠ 0) (h₂ : m₂ ≠ 0) (hP : ∀ f ∈ P, m₀ * f ∈ Q ∧ m₁ * f ∈ Q ∧ m₂ * f ∈ Q)
    {φ ψ : (τ →₀ ℤ) →+ ℤ} {d₀ d₁ d₂ : τ →₀ ℤ}
    (hd₀ : (ord.degree m₀).mapRange (Nat.cast : ℕ → ℤ) rfl = d₀)
    (hd₁ : (ord.degree m₁).mapRange (Nat.cast : ℕ → ℤ) rfl = d₁)
    (hd₂ : (ord.degree m₂).mapRange (Nat.cast : ℕ → ℤ) rfl = d₂)
    (hφ₁ : φ d₁ = φ d₀) (hφ₂ : φ d₀ < φ d₂) (hψ : ψ d₀ < ψ d₁) {g : ℕ}
    (hg : finrank K Q ≤ finrank K P + g) : 2 * finrank K P ≤ g * (g - 1) := by
  classical
  obtain ⟨E, hE, hEP⟩ := exists_leading ord P
  let ι : (τ →₀ ℕ) →+ (τ →₀ ℤ) := Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)
  have hι : Function.Injective ι := Finsupp.mapRange_injective _ rfl Nat.cast_injective
  let E' : Finset (τ →₀ ℤ) := E.image fun d => ι d
  have hE' : E'.card = E.card := Finset.card_image_of_injective _ hι
  rw [← hE, ← hE']
  refine two_mul_card_le (a := d₁ - d₀) (b := d₂ - d₀) (φ := φ) (ψ := ψ) (by rw [map_sub]; omega)
    (by rw [map_sub]; omega) (by rw [map_sub]; omega) E' g ?_
  -- the leading monomials of the products
  let N : Finset (τ →₀ ℕ) := E.image (ord.degree m₀ + ·) ∪ E.image (ord.degree m₁ + ·) ∪
    E.image (ord.degree m₂ + ·)
  have hN : N.card ≤ finrank K Q := by
    refine SubmaximalMinorsGin.card_le_finrank ord N fun d hd => ?_
    simp only [N, Finset.mem_union, Finset.mem_image] at hd
    rcases hd with (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩) | ⟨c, hc, rfl⟩ <;>
      obtain ⟨f, hf, hf0, rfl⟩ := hEP c hc
    · exact ⟨_, (hP f hf).1, mul_ne_zero h₀ hf0, ord.degree_mul h₀ hf0⟩
    · exact ⟨_, (hP f hf).2.1, mul_ne_zero h₁ hf0, ord.degree_mul h₁ hf0⟩
    · exact ⟨_, (hP f hf).2.2, mul_ne_zero h₂ hf0, ord.degree_mul h₂ hf0⟩
  have hgrow : (grow (d₁ - d₀) (d₂ - d₀) E').card ≤ N.card := by
    have h3 : Function.Injective fun x : τ →₀ ℤ => x + d₀ := add_left_injective d₀
    rw [← Finset.card_image_of_injective _ h3, ← Finset.card_image_of_injective N hι]
    refine Finset.card_le_card fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    have h4 : ∀ (m : MvPolynomial τ K) (d : τ →₀ ℤ),
        (ord.degree m).mapRange (Nat.cast : ℕ → ℤ) rfl = d → ∀ c,
          ι (ord.degree m + c) = d + ι c := by
      rintro m d rfl c
      rw [map_add]
      rfl
    rw [Finset.mem_image]
    simp only [N, Finset.mem_union, Finset.mem_image]
    rcases mem_grow.1 hy with h | ⟨z, h, rfl⟩ | ⟨z, h, rfl⟩ <;>
      obtain ⟨c, hc, hcz⟩ := Finset.mem_image.1 h
    · exact ⟨_, Or.inl (Or.inl ⟨c, hc, rfl⟩), by rw [h4 _ _ hd₀, ← hcz]; abel⟩
    · exact ⟨_, Or.inl (Or.inr ⟨c, hc, rfl⟩), by rw [h4 _ _ hd₁, ← hcz]; abel⟩
    · exact ⟨_, Or.inr ⟨c, hc, rfl⟩, by rw [h4 _ _ hd₂, ← hcz]; abel⟩
  omega

end Leading

end GorensteinFourSI

import Conjectures.ToleranceOneLeray.Chains
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Abel

/-!
# Joins and the Künneth argument

A point set is divided into a set `S` and its complement. A function of two sets, one in each part,
gives a chain on the union. The homology of the join of two complexes on the two parts vanishes in
a dimension if, in every pair of dimensions with the right sum, one of the two complexes has no
homology. The proof uses homotopies, which exist because the coefficients are a field.
-/

namespace ToleranceOneLeray

open Finset UnexpectedParametersAcyclic

variable {V : Type*} [Fintype V] [DecidableEq V] {k : Type*} [Field k]

/-! ### Homotopies -/

/-- Multiplication by `(-1) ^ #F`. -/
def parity : (Finset V → k) →ₗ[k] (Finset V → k) where
  toFun f F := (-1) ^ #F * f F
  map_add' f g := by funext F; simp [mul_add]
  map_smul' c f := by funext F; simp; ring

/-- The part of a chain on the sets with `s` elements. -/
def part (s : ℕ) : (Finset V → k) →ₗ[k] (Finset V → k) where
  toFun f F := if #F = s then f F else 0
  map_add' f g := by funext F; by_cases h : #F = s <;> simp [h]
  map_smul' c f := by funext F; by_cases h : #F = s <;> simp [h]

omit [Fintype V] [DecidableEq V] in
theorem part_eq_self {A : Set (Finset V)} {s : ℕ} {f : Finset V → k} (hf : IsChainOn A s f) :
    part s f = f := funext fun F => by
  by_cases h : #F = s
  · simp [part, h]
  · simp only [part, LinearMap.coe_mk, AddHom.coe_mk, h, ite_false]
    by_contra h'
    exact h (hf F (Ne.symm h')).2

theorem boundary_part (ε : V → Finset V → k) (s : ℕ) (f : Finset V → k) :
    boundary ε (part (s + 1) f) = part s (boundary ε f) := by
  funext F
  by_cases h : #F = s
  · simp only [part, LinearMap.coe_mk, AddHom.coe_mk, h, ite_true]
    exact boundary_congr fun u hu => by simp [card_insert_of_notMem hu, h]
  · simp only [part, LinearMap.coe_mk, AddHom.coe_mk, h, ite_false]
    exact boundary_eq_zero fun u hu => by simp [card_insert_of_notMem hu, h]

theorem parity_boundary (ε : V → Finset V → k) (f : Finset V → k) :
    boundary ε (parity f) = - parity (boundary ε f) := by
  funext F
  simp only [parity, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply, boundary_apply, mul_sum,
    ← sum_neg_distrib]
  exact sum_congr rfl fun u hu => by rw [card_insert_of_notMem (by simpa using hu)]; ring

/-- For a complex `D` there is an odd map `h` on the chains such that `∂h + h∂` is the identity in
every dimension in which the homology of `D` vanishes. -/
theorem exists_homotopy {ε : V → Finset V → k} (hε : Inc ε) {D : Set (Finset V)} (hD : Down D) :
    ∃ h : (Finset V → k) →ₗ[k] (Finset V → k),
      (∀ f, (∀ F, f F ≠ 0 → F ∈ D) → ∀ F, h f F ≠ 0 → F ∈ D) ∧
      (∀ f, h (parity f) = - parity (h f)) ∧
      ∀ p, ExactAt ε D p → ∀ f, IsChainOn D p f → boundary ε (h f) + h (boundary ε f) = f := by
  classical
  let R : (Finset V → k) →ₗ[k] (Finset V → k) :=
    { toFun := fun f F => if F ∈ D then f F else 0
      map_add' := fun f g => by funext F; by_cases h : F ∈ D <;> simp [h]
      map_smul' := fun c f => by funext F; by_cases h : F ∈ D <;> simp [h] }
  have hR : ∀ f, (∀ F, f F ≠ 0 → F ∈ D) → R f = f := fun f hf => funext fun F => by
    by_cases h : F ∈ D
    · simp [R, h]
    · simp only [R, LinearMap.coe_mk, AddHom.coe_mk, h, ite_false]
      by_contra h'
      exact h (hf F (Ne.symm h'))
  have hRs : ∀ f F, R f F ≠ 0 → F ∈ D := fun f F h => by
    by_contra h'
    simp [R, h'] at h
  have hbs : ∀ f, (∀ F, f F ≠ 0 → F ∈ D) → ∀ F, boundary ε f F ≠ 0 → F ∈ D := fun f hf F h => by
    by_contra h'
    refine h (boundary_eq_zero fun u _ => ?_)
    by_contra h''
    exact h' (hD _ (hf _ h'') _ (subset_insert _ _))
  obtain ⟨g, hg⟩ : ∃ g : (Finset V → k) →ₗ[k] (Finset V → k),
      ∀ f, boundary ε (R (g (boundary ε (R f)))) = boundary ε (R f) := by
    let T := boundary ε ∘ₗ R
    obtain ⟨g, hg⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
    obtain ⟨g', hg'⟩ := g.exists_extend
    refine ⟨g', fun f => ?_⟩
    have h1 : g' (T f) = g (T.rangeRestrict f) := by
      rw [← hg']; rfl
    have h2 := congrArg Subtype.val (LinearMap.congr_fun hg (T.rangeRestrict f))
    exact (congrArg T h1).trans h2
  -- the homogeneous version
  let h : (Finset V → k) →ₗ[k] (Finset V → k) :=
    { toFun := fun f F => if #F = 0 then 0 else R (g (part (#F - 1) f)) F
      map_add' := fun f g => by
        funext F; by_cases h : #F = 0 <;> simp only [h, ite_true, ite_false, map_add, Pi.add_apply,
          add_zero]
      map_smul' := fun c f => by
        funext F; by_cases h : #F = 0 <;> simp only [h, ite_true, ite_false, map_smul, Pi.smul_apply,
          smul_zero, RingHom.id_apply] }
  have hh : ∀ f F, h f F = if #F = 0 then 0 else R (g (part (#F - 1) f)) F := fun _ _ => rfl
  have hs : ∀ f F, h f F ≠ 0 → F ∈ D := fun f F h' => by
    rw [hh] at h'
    by_cases h0 : #F = 0
    · simp [h0] at h'
    · rw [ite_eq_right h0] at h'; exact hRs _ F h'
  have hodd : ∀ f, h (parity f) = - parity (h f) := fun f => funext fun F => by
    rw [Pi.neg_apply, hh]
    simp only [parity, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hh]
    by_cases h0 : #F = 0
    · simp [h0]
    · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have : part n (fun F => (-1) ^ #F * f F) = ((-1 : k) ^ n) • part n f := by
        funext G
        by_cases hG : #G = n <;> simp [part, hG]
      simp only [hn, Nat.succ_eq_add_one, Nat.add_sub_cancel, this, map_smul, Pi.smul_apply,
        smul_eq_mul]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      ring
  have hdhd : ∀ f, (∀ F, f F ≠ 0 → F ∈ D) → boundary ε (h (boundary ε f)) = boundary ε f := by
    intro f hf
    funext F
    have h1 : boundary ε (h (boundary ε f)) F =
        boundary ε (R (g (part #F (boundary ε f)))) F := boundary_congr fun u hu => by
      rw [hh, card_insert_of_notMem hu]; simp
    have h2 : R (part (#F + 1) f) = part (#F + 1) f := hR _ fun G hG => hf G fun h' => hG (by
      simp [part, h'])
    rw [h1, ← boundary_part, ← h2, hg, h2, boundary_part]
    simp [part]
  have hchain : ∀ p f, IsChainOn D p f → IsChainOn D (p + 1) (h f) := fun p f hf F hF => by
    refine ⟨hs f F hF, ?_⟩
    rw [hh] at hF
    by_contra h'
    refine hF ?_
    by_cases h0 : #F = 0
    · simp [h0]
    · have : part (#F - 1) f = 0 := funext fun G => by
        by_cases hG : #G = #F - 1
        · simp only [part, LinearMap.coe_mk, AddHom.coe_mk, hG, ite_true, Pi.zero_apply]
          by_contra h''
          have := (hf G h'').2
          omega
        · simp [part, hG]
      rw [ite_eq_right h0, this, map_zero, map_zero, Pi.zero_apply]
  let π : (Finset V → k) →ₗ[k] (Finset V → k) :=
    LinearMap.id - boundary ε ∘ₗ h - h ∘ₗ boundary ε
  have hπ : ∀ f, π f = f - boundary ε (h f) - h (boundary ε f) := fun _ => rfl
  have hπb : ∀ f, π (boundary ε f) = boundary ε (π f) := fun f => by
    simp only [hπ, map_sub, boundary_boundary hε, map_zero]; abel
  refine ⟨h ∘ₗ (LinearMap.id + π), fun f _ F hF => hs _ F hF, fun f => ?_, fun p hp f hf => ?_⟩
  · have : π (parity f) = parity (π f) := by
      simp only [hπ, map_sub, hodd, parity_boundary, map_neg, neg_neg]
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, this, ← map_add, hodd]
  · have e : boundary ε (h (f + π f)) + h (boundary ε f + π (boundary ε f)) =
        f - π (π f) := by
      rw [hπb, ← map_add]
      have := hπ (f + π f)
      rw [map_add] at this
      have h2 : boundary ε (h (f + π f)) + h (boundary ε (f + π f)) =
          f + π f - (π f + π (π f)) := by rw [this]; abel
      rw [h2]; abel
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply]
    rw [e, sub_eq_self]
    have hc := hchain p f hf
    have h1 : boundary ε (π f) = 0 := by
      rw [hπ]
      simp only [map_sub, boundary_boundary hε, sub_zero]
      rw [hdhd f fun F hF => (hf F hF).1, sub_self]
    have h2 : IsChainOn D p (π f) := by
      rw [hπ, sub_eq_add_neg, sub_eq_add_neg]
      refine (hf.add (isChainOn_boundary D D hc (hbs _ (hs f))).neg).add (IsChainOn.neg ?_)
      rcases p with _ | p
      · have : boundary ε f = 0 := funext fun F => boundary_eq_zero fun u _ => by
          by_contra h'
          exact insert_ne_empty u F (card_eq_zero.mp (hf _ h').2)
        rw [this, map_zero]; exact fun _ h => absurd rfl h
      · exact hchain p _ (isChainOn_boundary D D hf (hbs f fun F hF => (hf F hF).1))
    obtain ⟨g, hg, hgf⟩ := hp _ h2 h1
    rw [hπ (π f), h1, ← hgf, hdhd g fun F hF => (hg F hF).1]; simp

/-! ### Functions of two sets -/

/-- A linear map on the chains, applied to the first variable. -/
def onL (L : (Finset V → k) →ₗ[k] (Finset V → k)) :
    Module.End k (Finset V → Finset V → k) where
  toFun p A G := L (fun A' => p A' G) A
  map_add' p q := by funext A G; exact congrFun (map_add L (fun A' => p A' G) fun A' => q A' G) A
  map_smul' c p := by funext A G; exact congrFun (map_smul L c fun A' => p A' G) A

/-- A linear map on the chains, applied to the second variable. -/
def onR (L : (Finset V → k) →ₗ[k] (Finset V → k)) :
    Module.End k (Finset V → Finset V → k) where
  toFun p A := L (p A)
  map_add' p q := by funext A; exact map_add L _ _
  map_smul' c p := by funext A; exact map_smul L _ _

theorem onL_mul_onR (L M : (Finset V → k) →ₗ[k] (Finset V → k)) :
    onL L * onR M = onR M * onL L := by
  refine LinearMap.ext fun p => funext fun A => funext fun G => ?_
  have h1 := LinearMap.pi_apply_eq_sum_univ (LinearMap.proj A ∘ₗ L)
  have h2 := LinearMap.pi_apply_eq_sum_univ (LinearMap.proj G ∘ₗ M)
  change L (fun A' => M (p A') G) A = M (fun G' => L (fun A' => p A' G') A) G
  refine (h1 _).trans (Eq.trans ?_ (h2 _).symm)
  have h3 : ∀ A', M (p A') G = _ := fun A' => h2 (p A')
  have h4 : ∀ G', L (fun A' => p A' G') A = _ := fun G' => h1 fun A' => p A' G'
  refine (sum_congr rfl fun A' _ => congrArg (· • _) (h3 A')).trans
    (Eq.trans ?_ (sum_congr rfl fun G' _ => congrArg (· • _) (h4 G')).symm)
  simp only [sum_smul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [smul_eq_mul]; ring

/-- The algebra of the total homotopy: `a`, `b` are the boundary map and the homotopy in the first
variable, `c`, `e` those in the second variable, and `σ` is the sign. -/
theorem homotopy_identity {R : Type*} [Ring R] {a b c e σ : R} (r1 : a * c = c * a)
    (r2 : a * e = e * a) (r3 : b * c = c * b) (r4 : b * e = e * b) (r5 : σ * c = c * σ)
    (r6 : σ * e = e * σ) (r7 : σ * a = - (a * σ)) (r8 : σ * b = - (b * σ)) (r9 : σ * σ = 1)
    (r10 : a * a = 0) :
    (a + σ * c) * (b + (1 - a * b - b * a) * σ * e) +
        (b + (1 - a * b - b * a) * σ * e) * (a + σ * c) =
      1 - (1 - a * b - b * a) * (1 - c * e - e * c) ∧
    (1 - a * b - b * a) * (1 - c * e - e * c) = (1 - c * e - e * c) * (1 - a * b - b * a) := by
  obtain ⟨π1, hπ⟩ : ∃ π1, π1 = 1 - a * b - b * a := ⟨_, rfl⟩
  have comm : ∀ x, a * x = x * a → b * x = x * b → x * π1 = π1 * x := fun x h1 h2 => by
    simp only [hπ, mul_sub, sub_mul, mul_one, one_mul]
    rw [← mul_assoc, ← h1, mul_assoc a x b, ← h2, ← mul_assoc x b a, ← h2, mul_assoc b x a, ← h1]
    simp only [mul_assoc]
  have s1 : a * π1 = π1 * a := by
    have h3 : a * (a * b) = 0 := by rw [← mul_assoc, r10, zero_mul]
    simp only [hπ, mul_sub, sub_mul, mul_one, one_mul, h3, mul_assoc, r10, mul_zero, sub_zero]
  have s2 := comm c r1 r3
  have s4 := comm e r2 r4
  have s3 : σ * π1 = π1 * σ := by
    simp only [hπ, mul_sub, sub_mul, mul_one, one_mul]
    rw [← mul_assoc, r7, neg_mul, mul_assoc a σ b, r8, ← mul_assoc σ b a, r8, neg_mul,
      mul_assoc b σ a, r7]
    simp only [mul_neg, neg_neg, mul_assoc]
  rw [← hπ]
  constructor
  · have t1 : a * (π1 * σ * e) + π1 * σ * e * a = 0 := by
      have h1 : a * (π1 * σ * e) = π1 * (a * σ) * e := by
        rw [← mul_assoc, ← mul_assoc, s1]; simp only [mul_assoc]
      have h2 : π1 * σ * e * a = π1 * (σ * a) * e := by
        rw [mul_assoc, ← r2]; simp only [mul_assoc]
      rw [h1, h2, r7]; simp
    have t2 : σ * c * b + b * (σ * c) = 0 := by
      rw [mul_assoc, ← r3, ← mul_assoc, r8]; simp [mul_assoc]
    have t3 : σ * c * (π1 * σ * e) = π1 * (c * e) := by
      calc _ = σ * (c * π1) * σ * e := by simp only [mul_assoc]
        _ = (σ * π1) * (c * σ) * e := by rw [s2]; simp only [mul_assoc]
        _ = π1 * (σ * σ) * c * e := by rw [s3, ← r5]; simp only [mul_assoc]
        _ = _ := by rw [r9]; simp only [mul_one, mul_assoc]
    have t4 : π1 * σ * e * (σ * c) = π1 * (e * c) := by
      calc _ = π1 * σ * (e * σ) * c := by simp only [mul_assoc]
        _ = π1 * (σ * σ) * e * c := by rw [← r6]; simp only [mul_assoc]
        _ = _ := by rw [r9]; simp only [mul_one, mul_assoc]
    calc _ = (a * b + b * a) + (a * (π1 * σ * e) + π1 * σ * e * a) +
          (σ * c * b + b * (σ * c)) + (σ * c * (π1 * σ * e) + π1 * σ * e * (σ * c)) := by
            simp only [add_mul, mul_add]; abel
      _ = (a * b + b * a) + (π1 * (c * e) + π1 * (e * c)) := by rw [t1, t2, t3, t4]; simp
      _ = _ := by
        have : π1 * (1 - c * e - e * c) = π1 - (π1 * (c * e) + π1 * (e * c)) := by
          simp only [mul_sub, mul_one]; abel
        rw [this, hπ]; abel
  · simp only [mul_sub, sub_mul, mul_one, one_mul]
    rw [mul_assoc c e π1, s4, ← mul_assoc c π1 e, s2, mul_assoc e c π1, s2, ← mul_assoc e π1 c, s4]
    simp only [mul_assoc]

/-- The sign that sorts the union of a set `A` and a set `G`. -/
def crossSign (ε : V → Finset V → k) (A G : Finset V) : k := ∏ a ∈ A, ε a G

/-- The chain on the unions given by a function of a subset of `S` and a subset of its
complement. -/
def cross (ε : V → Finset V → k) (S : Finset V) (p : Finset V → Finset V → k) (F : Finset V) : k :=
  crossSign ε (F ∩ S) (F \ S) * p (F ∩ S) (F \ S)

/-- The boundary for functions of two sets. -/
def totalBd (ε : V → Finset V → k) : Module.End k (Finset V → Finset V → k) :=
  onL (boundary ε) + onL parity * onR (boundary ε)

section Order

variable [LinearOrder V]

/-- The signs of the given order. -/
abbrev sg (k : Type*) [Field k] (V : Type*) [o : LinearOrder V] : V → Finset V → k := orderSign k o

omit [Fintype V] in
theorem inc_sg : Inc (sg k V) := inc_orderSign _

omit [Fintype V] in
theorem sg_union {A G : Finset V} (h : Disjoint A G) (v : V) :
    sg k V v (A ∪ G) = sg k V v A * sg k V v G := by
  simp only [sg, orderSign]
  rw [← pow_add, ← card_union_of_disjoint (disjoint_filter_filter h), ← filter_union]

omit [Fintype V] [DecidableEq V] in
theorem sg_sq (v : V) (A : Finset V) : sg k V v A * sg k V v A = 1 := by
  simp only [sg, orderSign]
  rw [← mul_pow]; simp

omit [Fintype V] in
theorem crossSign_insert_left {A G : Finset V} {u : V} (hu : u ∉ A) :
    crossSign (sg k V) (insert u A) G = sg k V u G * crossSign (sg k V) A G := prod_insert hu

omit [Fintype V] in
theorem crossSign_insert_right {A G : Finset V} {t : V} (hA : t ∉ A) (hG : t ∉ G) :
    sg k V t A * crossSign (sg k V) A (insert t G) = (-1) ^ #A * crossSign (sg k V) A G := by
  induction A using Finset.induction_on with
  | empty => simp [crossSign, sg, orderSign]
  | insert a A ha ih =>
    have h1 : t ≠ a := fun e => hA (e ▸ mem_insert_self _ _)
    have ih := ih fun h => hA (mem_insert_of_mem h)
    rw [crossSign_insert_left ha, crossSign_insert_left ha, card_insert_of_notMem ha]
    have h2 : sg k V t (insert a A) * sg k V a (insert t G) = - (sg k V t A * sg k V a G) := by
      rw [insert_eq a A, insert_eq t G, sg_union (disjoint_singleton_left.mpr ha),
        sg_union (disjoint_singleton_left.mpr hG)]
      rcases lt_or_gt_of_ne h1 with h | h
      · have e1 : sg k V t {a} = 1 := by simp [sg, orderSign, filter_singleton, h.not_gt]
        have e2 : sg k V a {t} = -1 := by simp [sg, orderSign, filter_singleton, h]
        rw [e1, e2]; ring
      · have e1 : sg k V t {a} = -1 := by simp [sg, orderSign, filter_singleton, h]
        have e2 : sg k V a {t} = 1 := by simp [sg, orderSign, filter_singleton, h.not_gt]
        rw [e1, e2]; ring
    linear_combination (crossSign (sg k V) A (insert t G)) * h2 - (sg k V a G) * ih

theorem boundary_cross (S : Finset V) {p : Finset V → Finset V → k}
    (hp : ∀ A G, p A G ≠ 0 → A ⊆ S ∧ Disjoint G S) :
    boundary (sg k V) (cross (sg k V) S p) = cross (sg k V) S (totalBd (sg k V) p) := by
  funext F
  set A := F ∩ S with hA
  set G := F \ S with hG
  have hAG : Disjoint A G := disjoint_left.mpr fun x h1 h2 =>
    (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
  have hF : A ∪ G = F := by rw [union_comm, sdiff_union_inter]
  have hr : totalBd (sg k V) p A G = (∑ u ∈ Aᶜ, sg k V u A * p (insert u A) G) +
      (-1) ^ #A * ∑ t ∈ Gᶜ, sg k V t G * p A (insert t G) := rfl
  have h1 : ∑ u ∈ Aᶜ, sg k V u A * p (insert u A) G =
      ∑ u ∈ Fᶜ with u ∈ S, sg k V u A * p (insert u A) G := by
    symm
    refine sum_subset (fun u hu => ?_) fun u hu hu' => ?_
    · simp only [mem_filter, mem_compl, hA, mem_inter] at hu ⊢; tauto
    · by_contra h
      have := (hp _ _ (right_ne_zero_of_mul h)).1 (mem_insert_self _ _)
      simp only [mem_filter, mem_compl, hA, mem_inter] at hu hu'; tauto
  have h2 : ∑ t ∈ Gᶜ, sg k V t G * p A (insert t G) =
      ∑ t ∈ Fᶜ with t ∉ S, sg k V t G * p A (insert t G) := by
    symm
    refine sum_subset (fun u hu => ?_) fun u hu hu' => ?_
    · simp only [mem_filter, mem_compl, hG, mem_sdiff] at hu ⊢; tauto
    · by_contra h
      have := disjoint_left.mp (hp _ _ (right_ne_zero_of_mul h)).2 (mem_insert_self _ _)
      simp only [mem_filter, mem_compl, hG, mem_sdiff] at hu hu'; tauto
  rw [cross, ← hA, ← hG, hr, h1, h2, boundary_apply, ← sum_filter_add_sum_filter_not _ (· ∈ S),
    mul_add, mul_sum, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun u hu => ?_
    obtain ⟨hu1, hu2⟩ := mem_filter.mp hu
    rw [mem_compl] at hu1
    have e1 : insert u F ∩ S = insert u A := by rw [insert_inter_of_mem hu2]
    have e2 : insert u F \ S = G := by rw [insert_sdiff_of_mem _ hu2]
    have hu3 : u ∉ A := fun h => hu1 (mem_inter.mp h).1
    rw [cross, e1, e2, crossSign_insert_left hu3, ← hF, sg_union hAG]
    linear_combination (sg k V u A * crossSign (sg k V) A G * p (insert u A) G) *
      sg_sq (k := k) u G
  · refine sum_congr rfl fun u hu => ?_
    obtain ⟨hu1, hu2⟩ := mem_filter.mp hu
    rw [mem_compl] at hu1
    have e1 : insert u F ∩ S = A := by rw [insert_inter_of_notMem hu2]
    have e2 : insert u F \ S = insert u G := by rw [insert_sdiff_of_notMem _ hu2]
    have hu3 : u ∉ A := fun h => hu1 (mem_inter.mp h).1
    have hu4 : u ∉ G := fun h => hu1 (mem_sdiff.mp h).1
    rw [cross, e1, e2, ← hF, sg_union hAG]
    linear_combination (sg k V u G * p A (insert u G)) * crossSign_insert_right (k := k) hu3 hu4

omit [Fintype V] [DecidableEq V] in
theorem crossSign_ne_zero [DecidableEq V] (A G : Finset V) : crossSign (sg k V) A G ≠ 0 :=
  prod_ne_zero_iff.mpr fun a _ => by simp [sg, orderSign]

end Order

/-- The join of a complex on `S` and a complex on the complement of `S`. -/
def join (S : Finset V) (X Y : Set (Finset V)) : Set (Finset V) := {F | F ∩ S ∈ X ∧ F \ S ∈ Y}

omit [Fintype V] in
theorem down_join {X Y : Set (Finset V)} (hX : Down X) (hY : Down Y) (S : Finset V) :
    Down (join S X Y) := fun _ hF _ hG =>
  ⟨hX _ hF.1 _ (inter_subset_inter_right hG), hY _ hF.2 _ (sdiff_subset_sdiff hG subset_rfl)⟩

/-- The Künneth argument: the homology of the join vanishes for the faces with `s` elements if for
all `p + q = s` the homology of one of the two complexes vanishes. -/
theorem exactAt_join [LinearOrder V] (S : Finset V) {X Y : Set (Finset V)} (hX : Down X)
    (hY : Down Y) (hXS : ∀ F ∈ X, F ⊆ S) (hYS : ∀ F ∈ Y, Disjoint F S) {s : ℕ}
    (h : ∀ p q, p + q = s → ExactAt (sg k V) X p ∨ ExactAt (sg k V) Y q) :
    ExactAt (sg k V) (join S X Y) s := by
  classical
  intro z hz h0
  obtain ⟨h1, h1s, h1o, h1e⟩ := exists_homotopy (inc_sg (k := k)) hX
  obtain ⟨h2, h2s, -, h2e⟩ := exists_homotopy (inc_sg (k := k)) hY
  set D := boundary (sg k V) with hDdef
  -- the function of two variables
  let p : Finset V → Finset V → k := fun A G =>
    if A ⊆ S ∧ Disjoint G S then crossSign (sg k V) A G * z (A ∪ G) else 0
  have hsplit : ∀ A G : Finset V, A ⊆ S → Disjoint G S → (A ∪ G) ∩ S = A ∧ (A ∪ G) \ S = G := by
    intro A G hA hG
    constructor
    · rw [union_inter_distrib_right, inter_eq_left.mpr hA, disjoint_iff_inter_eq_empty.mp hG,
        union_empty]
    · rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr hA, empty_union,
        sdiff_eq_self_of_disjoint hG]
  have hpz : cross (sg k V) S p = z := funext fun F => by
    have h3 : F ∩ S ⊆ S ∧ Disjoint (F \ S) S := ⟨inter_subset_right, sdiff_disjoint⟩
    have h4 : ∀ A G : Finset V, crossSign (sg k V) A G * crossSign (sg k V) A G = 1 := fun A G => by
      rw [crossSign, ← prod_mul_distrib]; exact prod_eq_one fun a _ => sg_sq a G
    simp only [cross, p, h3, and_self, ite_true]
    rw [← mul_assoc, h4, one_mul, union_comm, sdiff_union_inter]
  have hpS : ∀ A G, p A G ≠ 0 → A ∈ X ∧ G ∈ Y ∧ #A + #G = s := fun A G hAG => by
    by_cases h3 : A ⊆ S ∧ Disjoint G S
    · simp only [p, h3, and_self, ite_true] at hAG
      obtain ⟨⟨h4, h5⟩, h6⟩ := hz _ (right_ne_zero_of_mul hAG)
      obtain ⟨e1, e2⟩ := hsplit A G h3.1 h3.2
      rw [e1] at h4; rw [e2] at h5
      exact ⟨h4, h5, by rw [← h6, card_union_of_disjoint (h3.2.symm.mono_left h3.1)]⟩
    · simp [p, h3] at hAG
  have hp' : ∀ A G, p A G ≠ 0 → A ⊆ S ∧ Disjoint G S := fun A G h =>
    ⟨hXS _ (hpS A G h).1, hYS _ (hpS A G h).2.1⟩
  have hdp : totalBd (sg k V) p = 0 := by
    have h3 := boundary_cross S hp'
    rw [hpz, h0] at h3
    funext A G
    by_cases h4 : A ⊆ S ∧ Disjoint G S
    · have h5 := congrFun h3 (A ∪ G)
      obtain ⟨e1, e2⟩ := hsplit A G h4.1 h4.2
      rw [cross, e1, e2, Pi.zero_apply] at h5
      exact (mul_eq_zero.mp h5.symm).resolve_left (crossSign_ne_zero A G)
    · have e : totalBd (sg k V) p A G = D (fun A' => p A' G) A +
          (-1) ^ #A * D (p A) G := rfl
      rw [e, hDdef, boundary_eq_zero fun u _ => ?_, boundary_eq_zero fun u _ => ?_]
      · simp
      · by_contra h5
        have := hp' _ _ h5
        exact h4 ⟨this.1, this.2.mono_left (subset_insert _ _)⟩
      · by_contra h5
        have := hp' _ _ h5
        exact h4 ⟨(subset_insert _ _).trans this.1, this.2⟩
  -- the homotopy
  set a := onL D with ha
  set b := onL h1 with hb
  set c := onR D with hc
  set e := onR h2 with he
  set σ : Module.End k (Finset V → Finset V → k) := onL parity with hσ
  let π1 := 1 - a * b - b * a
  let π2 := 1 - c * e - e * c
  let H := b + π1 * σ * e
  have r1 : a * c = c * a := onL_mul_onR _ _
  have r2 : a * e = e * a := onL_mul_onR _ _
  have r3 : b * c = c * b := onL_mul_onR _ _
  have r4 : b * e = e * b := onL_mul_onR _ _
  have r5 : σ * c = c * σ := onL_mul_onR _ _
  have r6 : σ * e = e * σ := onL_mul_onR _ _
  have r7 : σ * a = - (a * σ) := by
    refine LinearMap.ext fun q => funext fun A => funext fun G => ?_
    have := congrFun (parity_boundary (sg k V) fun A' => q A' G) A
    exact (neg_eq_iff_eq_neg.mpr this).symm
  have r8 : σ * b = - (b * σ) := by
    refine LinearMap.ext fun q => funext fun A => funext fun G => ?_
    have := congrFun (h1o fun A' => q A' G) A
    exact (neg_eq_iff_eq_neg.mpr this).symm
  have r9 : σ * σ = 1 := by
    refine LinearMap.ext fun q => funext fun A => funext fun G => ?_
    change (-1 : k) ^ #A * ((-1) ^ #A * q A G) = q A G
    rw [← mul_assoc, ← mul_pow]; simp
  have r10 : a * a = 0 := by
    refine LinearMap.ext fun q => funext fun A => funext fun G => ?_
    exact congrFun (boundary_boundary (inc_sg (k := k)) fun A' => q A' G) A
  obtain ⟨key, s4⟩ : totalBd (sg k V) * H + H * totalBd (sg k V) = 1 - π1 * π2 ∧
      π1 * π2 = π2 * π1 := homotopy_identity r1 r2 r3 r4 r5 r6 r7 r8 r9 r10
  -- the harmonic part vanishes
  let p1 : Finset V → Finset V → k := fun A G => if ExactAt (sg k V) X #A then p A G else 0
  let p2 : Finset V → Finset V → k := fun A G => if ExactAt (sg k V) X #A then 0 else p A G
  have hp12 : p = p1 + p2 := by
    funext A G
    by_cases h3 : ExactAt (sg k V) X #A <;> simp [p1, p2, h3]
  have hz1 : π1 p1 = 0 := by
    funext A G
    have h3 : π1 p1 A G = ((fun A' => p1 A' G) - D (h1 fun A' => p1 A' G) -
      h1 (D fun A' => p1 A' G)) A := rfl
    rw [h3]
    by_cases h4 : ExactAt (sg k V) X (s - #G)
    · have h5 := h1e _ h4 (fun A' => p1 A' G) fun A' hA' => by
        have : p A' G ≠ 0 := fun h' => hA' (by simp [p1, h'])
        obtain ⟨h6, -, h7⟩ := hpS _ _ this
        exact ⟨h6, by omega⟩
      rw [sub_sub, h5, sub_self]; rfl
    · have h5 : (fun A' => p1 A' G) = 0 := funext fun A' => by
        by_contra h6
        by_cases h7 : ExactAt (sg k V) X #A'
        · have h8 : p A' G ≠ 0 := fun h' => h6 (by simp [p1, h'])
          have := (hpS _ _ h8).2.2
          exact h4 (by convert h7 using 1; omega)
        · exact h6 (by simp [p1, h7])
      rw [h5]; simp
  have hz2 : π2 p2 = 0 := by
    funext A
    have h3 : π2 p2 A = p2 A - D (h2 (p2 A)) - h2 (D (p2 A)) := rfl
    rw [h3]
    by_cases h4 : ExactAt (sg k V) X #A
    · have : p2 A = 0 := funext fun G => by simp [p2, h4]
      rw [this]; simp
    · by_cases h5 : #A ≤ s
      · have h6 := (h #A (s - #A) (by omega)).resolve_left h4
        have h7 := h2e _ h6 (p2 A) fun G hG => by
          have : p A G ≠ 0 := fun h' => hG (by simp [p2, h'])
          obtain ⟨-, h8, h9⟩ := hpS _ _ this
          exact ⟨h8, by omega⟩
        rw [sub_sub, h7, sub_self]; rfl
      · have : p2 A = 0 := funext fun G => by
          by_contra h6
          have h7 : p A G ≠ 0 := fun h' => h6 (by simp [p2, h'])
          have := (hpS _ _ h7).2.2
          omega
        rw [this]; simp
  have hzero : (π1 * π2) p = 0 := by
    rw [hp12, map_add]
    have h3 : (π1 * π2) p2 = 0 := by rw [Module.End.mul_apply, hz2, map_zero]
    have h4 : (π1 * π2) p1 = 0 := by rw [s4, Module.End.mul_apply, hz1, map_zero]
    rw [h3, h4, add_zero]
  have hfin : totalBd (sg k V) (H p) = p := by
    have h3 := LinearMap.congr_fun key p
    rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, hdp, map_zero, add_zero,
      LinearMap.sub_apply, hzero, sub_zero] at h3
    exact h3
  -- the support of the homotopy
  have hbS : ∀ (E : Set (Finset V)), Down E → ∀ f : Finset V → k, (∀ F, f F ≠ 0 → F ∈ E) →
      ∀ F, D f F ≠ 0 → F ∈ E := fun E hE f hf F h => by
    by_contra h'
    refine h (boundary_eq_zero fun u _ => ?_)
    by_contra h''
    exact h' (hE _ (hf _ h'') _ (subset_insert _ _))
  let Sup : (Finset V → Finset V → k) → Prop := fun q => ∀ A G, q A G ≠ 0 → A ∈ X ∧ G ∈ Y
  have hadd : ∀ q r, Sup q → Sup r → Sup (q + r) := fun q r hq hr A G h' => by
    by_cases h3 : q A G = 0
    · exact hr A G fun h4 => h' (by simp [h3, h4])
    · exact hq A G h3
  have hneg : ∀ q, Sup q → Sup (-q) := fun q hq A G h' => hq A G fun h3 => h' (by simp [h3])
  have honL : ∀ L : (Finset V → k) →ₗ[k] (Finset V → k),
      (∀ f, (∀ F, f F ≠ 0 → F ∈ X) → ∀ F, L f F ≠ 0 → F ∈ X) → ∀ q, Sup q → Sup (onL L q) := by
    intro L hL q hq A G h'
    refine ⟨hL _ (fun A' hA' => (hq A' G hA').1) A h', ?_⟩
    by_contra h3
    refine h' ?_
    have : (fun A' => q A' G) = 0 := funext fun A' => by
      by_contra h4
      exact h3 (hq A' G h4).2
    change L (fun A' => q A' G) A = 0
    rw [this, map_zero]; rfl
  have honR : ∀ L : (Finset V → k) →ₗ[k] (Finset V → k),
      (∀ f, (∀ F, f F ≠ 0 → F ∈ Y) → ∀ F, L f F ≠ 0 → F ∈ Y) → ∀ q, Sup q → Sup (onR L q) := by
    intro L hL q hq A G h'
    refine ⟨?_, hL _ (fun G' hG' => (hq A G' hG').2) G h'⟩
    by_contra h3
    refine h' ?_
    have : q A = 0 := funext fun G' => by
      by_contra h4
      exact h3 (hq A G' h4).1
    change L (q A) G = 0
    rw [this, map_zero]; rfl
  have hpSup : Sup p := fun A G h' => ⟨(hpS A G h').1, (hpS A G h').2.1⟩
  have hSa := honL D (hbS X hX)
  have hSb := honL h1 h1s
  have hSσ := honL parity fun f hf F h' => hf F fun h3 => h' (by simp [parity, h3])
  have hSe := honR h2 h2s
  have hSH : Sup (H p) := by
    have h3 := hSσ _ (hSe _ hpSup)
    have h4 : H p = b p + (σ (e p) + -(a (b (σ (e p)))) + -(b (a (σ (e p))))) := by
      change b p + (σ (e p) - a (b (σ (e p))) - b (a (σ (e p)))) = _
      abel
    rw [h4]
    exact hadd _ _ (hSb _ hpSup) (hadd _ _ (hadd _ _ h3 (hneg _ (hSa _ (hSb _ h3))))
      (hneg _ (hSb _ (hSa _ h3))))
  refine ⟨part (s + 1) (cross (sg k V) S (H p)), fun F hF => ?_, ?_⟩
  · by_cases h3 : #F = s + 1
    · simp only [part, LinearMap.coe_mk, AddHom.coe_mk, h3, ite_true] at hF
      exact ⟨hSH _ _ (right_ne_zero_of_mul hF), h3⟩
    · simp [part, h3] at hF
  · rw [boundary_part, boundary_cross S fun A G h' =>
      ⟨hXS _ (hSH A G h').1, hYS _ (hSH A G h').2⟩, hfin, hpz, part_eq_self hz]

end ToleranceOneLeray

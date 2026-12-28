import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Rank
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.ZMod.Basic

/-!
# Covers of families of abelian groups: definitions and embeddings

`Embeds A G` says that the group `G` has a subgroup isomorphic to `A`, and `C n` is the cyclic group
of order `n`. A group `G` contains all abelian groups of order `n` if `ContainsAllAbelian n G` holds.
This file proves embedding lemmas for finite abelian `p`-groups.
-/

namespace AbelianMinimumCovers

universe u v w

/-- `G` has a subgroup isomorphic to `A`. -/
def Embeds (A : Type u) (G : Type v) [Group A] [Group G] : Prop :=
  ∃ f : A →* G, Function.Injective f

/-- The cyclic group of order `n`, written multiplicatively. -/
abbrev C (n : ℕ) : Type := Multiplicative (ZMod n)

/-- `G` has, for each abelian group `A` of order `n`, a subgroup isomorphic to `A`. -/
def ContainsAllAbelian (n : ℕ) (G : Type u) [Group G] : Prop :=
  ∀ (A : Type) [CommGroup A], Nat.card A = n → Embeds A G

/-- The function `f m = ∑ i = 1, …, m, ⌊m / i⌋`. -/
def f (m : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 m, m / i

lemma f_eq_sum_range (m : ℕ) : f m = ∑ i ∈ Finset.range m, m / (i + 1) := by
  rw [f, Finset.sum_bij (fun (i : ℕ) (_ : i ∈ Finset.range m) => i + 1)]
  · intro i hi; simp at hi ⊢; omega
  · intro a _ b _ h; omega
  · intro b hb
    simp at hb
    exact ⟨b - 1, by simp; omega, by omega⟩
  · intro i _; rfl

namespace Embeds

variable {A : Type u} {B : Type v} {G : Type w} [Group A] [Group B] [Group G]

lemma refl (A : Type u) [Group A] : Embeds A A := ⟨MonoidHom.id A, fun _ _ h => h⟩

lemma trans (h : Embeds A B) (h' : Embeds B G) : Embeds A G := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  exact ⟨ψ.comp φ, hψ.comp hφ⟩

lemma of_equiv (e : A ≃* B) : Embeds A B := ⟨e.toMonoidHom, e.injective⟩

lemma of_subsingleton [Subsingleton A] : Embeds A B :=
  ⟨1, fun _ _ _ => Subsingleton.elim _ _⟩

lemma card_le [Finite B] (h : Embeds A B) : Nat.card A ≤ Nat.card B := by
  obtain ⟨φ, hφ⟩ := h
  exact Nat.card_le_card_of_injective φ hφ

lemma prod {A' B' : Type*} [Group A'] [Group B'] (h : Embeds A B) (h' : Embeds A' B') :
    Embeds (A × A') (B × B') := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  exact ⟨φ.prodMap ψ, hφ.prodMap hψ⟩

lemma of_orderOf {g : G} {n : ℕ} (h : orderOf g = n) : Embeds (C n) G := by
  have e := zmodCyclicMulEquiv (G := Subgroup.zpowers g) inferInstance
  rw [Nat.card_zpowers, h] at e
  exact (of_equiv e).trans ⟨(Subgroup.zpowers g).subtype, Subtype.val_injective⟩

lemma exists_orderOf {n : ℕ} (h : Embeds (C n) G) : ∃ g : G, orderOf g = n := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ (Multiplicative.ofAdd 1), ?_⟩
  rw [orderOf_injective φ hφ, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

lemma cyclic {p a b : ℕ} (hp : p.Prime) (hab : a ≤ b) : Embeds (C (p ^ a)) (C (p ^ b)) := by
  apply of_orderOf (g := Multiplicative.ofAdd ((p ^ (b - a) : ℕ) : ZMod (p ^ b)))
  have hpos := pow_pos hp.pos (b - a)
  rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_coe _ (pow_pos hp.pos b).ne',
    Nat.gcd_eq_right (pow_dvd_pow p (Nat.sub_le b a))]
  apply Nat.div_eq_of_eq_mul_left hpos
  rw [← pow_add]; congr 1; omega

/-- A product embeds in another product if each factor embeds in a factor of its own. -/
lemma pi {ι κ : Type*} {X : ι → Type*} {Y : κ → Type*} [∀ i, Group (X i)] [∀ k, Group (Y k)]
    (τ : κ → Option ι) (hτ : ∀ i, ∃ k, τ k = some i)
    (h : ∀ k i, τ k = some i → Embeds (X i) (Y k)) : Embeds (∀ i, X i) (∀ k, Y k) := by
  have h1 : ∀ k, ∃ ψ : (∀ i, X i) →* Y k, ∀ i, τ k = some i → ∀ x, ψ x = 1 → x i = 1 := by
    intro k
    rcases hk : τ k with _ | i
    · exact ⟨1, fun i hi => by simp at hi⟩
    · obtain ⟨φ, hφ⟩ := h k i hk
      refine ⟨φ.comp (Pi.evalMonoidHom X i), fun j hj x hx => ?_⟩
      obtain rfl : i = j := Option.some.inj hj
      exact hφ (by simpa using hx)
  choose ψ hψ using h1
  refine ⟨MonoidHom.mk' (fun x k => ψ k x) (fun x y => by ext k; simp), ?_⟩
  rw [injective_iff_map_eq_one]
  intro x hx
  ext i
  obtain ⟨k, hk⟩ := hτ i
  exact hψ k i hk x (congrFun hx k)

end Embeds

lemma card_pi_C {N : ℕ} (p : ℕ) (l : ℕ → ℕ) :
    Nat.card (∀ i : Fin N, C (p ^ l i)) = p ^ ∑ i ∈ Finset.range N, l i := by
  rw [Nat.card_pi, Finset.prod_congr rfl (fun (i : Fin N) _ =>
    show Nat.card (C (p ^ l i)) = p ^ l i from Nat.card_zmod _),
    Fin.prod_univ_eq_prod_range (fun i => p ^ l i) N, Finset.prod_pow_eq_pow_sum]

/-- The exponents of a finite abelian `p`-group, in decreasing order. -/
theorem exists_exponents {p : ℕ} [hp : Fact p.Prime] (A : Type u) [CommGroup A] [Finite A]
    (hA : IsPGroup p A) : ∃ (n : ℕ) (l : ℕ → ℕ), Antitone l ∧ (∀ i, n ≤ i → l i = 0) ∧
      ∀ N, n ≤ N → Embeds A (∀ i : Fin N, C (p ^ l i)) ∧ Embeds (∀ i : Fin N, C (p ^ l i)) A := by
  obtain ⟨ι, _, c, -, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite A
  have h1 : ∀ i, ∃ a, c i = p ^ a := by
    classical
    intro i
    have h2 : Embeds (C (c i)) A := by
      refine Embeds.trans ⟨MonoidHom.mulSingle (fun i => C (c i)) i, ?_⟩ (Embeds.of_equiv e.symm)
      exact Pi.mulSingle_injective (M := fun i => C (c i)) i
    obtain ⟨g, hg⟩ := h2.exists_orderOf
    obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.1 hA) g
    exact ⟨k, by rw [← hg, hk]⟩
  choose a ha using h1
  let n := Fintype.card ι
  let ε : ι ≃ Fin n := Fintype.equivFin ι
  let b : Fin n → ℕᵒᵈ := fun k => OrderDual.toDual (a (ε.symm k))
  let σ := Tuple.sort b
  have hmono : Monotone (b ∘ σ) := Tuple.monotone_sort b
  let l : ℕ → ℕ := fun i => if h : i < n then a (ε.symm (σ ⟨i, h⟩)) else 0
  have hl : ∀ (i : ℕ) (h : i < n), l i = a (ε.symm (σ ⟨i, h⟩)) := fun i h => dite_eq_left h
  have hl0 : ∀ i, n ≤ i → l i = 0 := fun i h => dite_eq_right (by omega)
  refine ⟨n, l, ?_, hl0, ?_⟩
  · intro i j hij
    by_cases hj : j < n
    · rw [hl i (by omega), hl j hj]
      exact hmono (show (⟨i, by omega⟩ : Fin n) ≤ ⟨j, hj⟩ from hij)
    · rw [hl0 j (by omega)]; exact Nat.zero_le _
  · intro N hN
    constructor
    · refine (Embeds.of_equiv e).trans
        (Embeds.pi (fun k : Fin N => if h : k.1 < n then some (ε.symm (σ ⟨k, h⟩)) else none) ?_ ?_)
      · intro i
        refine ⟨⟨(σ.symm (ε i)).1, by omega⟩, ?_⟩
        simp
      · intro k i hk
        by_cases h : k.1 < n
        · rw [dite_eq_left h] at hk
          obtain rfl := Option.some.inj hk
          rw [ha, hl _ h]
          exact Embeds.refl _
        · rw [dite_eq_right h] at hk; simp at hk
    · -- factors beyond `n` are trivial, so it is enough to use the first `n` factors
      refine Embeds.trans (B := ∀ i : Fin n, C (p ^ l i)) ?_ ((Embeds.pi (X := fun i : Fin n =>
        C (p ^ l i)) (Y := fun i => C (c i)) (fun i => some (σ.symm (ε i))) ?_ ?_).trans
          (Embeds.of_equiv e.symm))
      · refine ⟨MonoidHom.mk' (fun x i => x ⟨i, by omega⟩) (fun x y => rfl), ?_⟩
        rw [injective_iff_map_eq_one]
        intro x hx
        ext i
        by_cases h : i.1 < n
        · exact congrArg _ (congrFun hx ⟨i, h⟩)
        · have : Subsingleton (C (p ^ l i)) := by
            rw [hl0 i (by omega), pow_zero]
            exact inferInstanceAs (Subsingleton (ZMod 1))
          exact congrArg _ (Subsingleton.elim (x i) 1)
      · exact fun k => ⟨ε.symm (σ k), by simp⟩
      · intro i k hk
        obtain rfl := Option.some.inj hk
        rw [ha, hl _ (σ.symm (ε i)).2]
        have hi : ε.symm (σ (σ.symm (ε i))) = i :=
          ε.symm_apply_eq.2 (σ.apply_symm_apply (ε i))
        have key : Embeds (C (p ^ a (ε.symm (σ (σ.symm (ε i)))))) (C (p ^ a i)) := by
          rw [hi]; exact Embeds.refl _
        exact key

/-- An abelian group of order `p ^ m` is given by a decreasing sequence of exponents with sum `m`. -/
theorem exists_exponents_of_card {p m : ℕ} [hp : Fact p.Prime] (A : Type u) [CommGroup A]
    (hA : Nat.card A = p ^ m) : ∃ l : ℕ → ℕ, Antitone l ∧ ∑ i ∈ Finset.range m, l i = m ∧
      Embeds A (∀ i : Fin m, C (p ^ l i)) := by
  have hpos := pow_pos hp.out.pos m
  have : Finite A := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨n, l, hl, hl0, h⟩ := exists_exponents (p := p) A (IsPGroup.of_card hA)
  have hsum : ∀ N, n ≤ N → ∑ i ∈ Finset.range N, l i = m := by
    intro N hN
    obtain ⟨h1, h2⟩ := h N hN
    have : ∀ i : Fin N, NeZero (p ^ l i) := fun i => ⟨(pow_pos hp.out.pos _).ne'⟩
    have h3 := le_antisymm h1.card_le h2.card_le
    rw [card_pi_C, hA] at h3
    exact (Nat.pow_right_injective hp.out.two_le h3).symm
  -- a sum of `m + 1` positive terms is larger than `m`
  have hm : ∀ i, m ≤ i → l i = 0 := by
    intro i hi
    by_contra hne
    have h1 := hsum (max n (m + 1)) (le_max_left _ _)
    have h2 : ∑ i ∈ Finset.range (m + 1), 1 ≤ ∑ i ∈ Finset.range (m + 1), l i :=
      Finset.sum_le_sum fun j hj => by
        have := hl (show j ≤ i by simp at hj; omega)
        omega
    have h3 : ∑ i ∈ Finset.range (m + 1), l i ≤ ∑ i ∈ Finset.range (max n (m + 1)), l i :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_right _ _))
    simp at h2
    omega
  have hs : ∑ i ∈ Finset.range m, l i = m :=
    (Finset.sum_subset (Finset.range_mono (le_max_right n m)) fun i _ hi =>
      hm i (by simpa using hi)).trans (hsum (max n m) (le_max_left _ _))
  refine ⟨l, hl, hs, (h (max n m) (le_max_left _ _)).1.trans ?_⟩
  refine ⟨MonoidHom.mk' (fun x i => x ⟨i, by omega⟩) (fun x y => rfl), ?_⟩
  rw [injective_iff_map_eq_one]
  intro x hx
  ext i
  by_cases h : i.1 < m
  · exact congrArg _ (congrFun hx ⟨i, h⟩)
  · have : Subsingleton (C (p ^ l i)) := by
      rw [hm i (by omega), pow_zero]
      exact inferInstanceAs (Subsingleton (ZMod 1))
    exact congrArg _ (Subsingleton.elim (x i) 1)

/-- A `p`-subgroup embeds in a Sylow `p`-subgroup. -/
lemma embeds_sylow {p : ℕ} [Fact p.Prime] {G : Type v} [Group G] [Finite G] (P : Sylow p G)
    {A : Type u} [Group A] (hA : IsPGroup p A) (h : Embeds A G) : Embeds A P := by
  obtain ⟨φ, hφ⟩ := h
  have h1 : IsPGroup p φ.range := hA.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  obtain ⟨Q, hQ⟩ := h1.exists_le_sylow
  refine Embeds.trans (B := Q) ⟨(Subgroup.inclusion hQ).comp φ.rangeRestrict, ?_⟩
    (Embeds.of_equiv (Q.equiv P))
  exact (Subgroup.inclusion_injective hQ).comp
    ((MonoidHom.rangeRestrict_injective_iff).2 hφ)

end AbelianMinimumCovers

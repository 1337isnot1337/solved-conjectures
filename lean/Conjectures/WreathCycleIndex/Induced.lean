import Conjectures.WreathCycleIndex.Counting
import Conjectures.WreathCycleIndex.CycleType
import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The modified cycle index: formula (2) of Lemma 1

`cycleIndex H` is the cycle index of a permutation group on a finite set and `modifiedCycleIndex G` is
the modified cycle index of an oligomorphic group. The variables `s_k` are indexed by the positive
integers. `numFixed G m` is `M_m(G)`.
-/

open Equiv Function Finset
open scoped Pointwise Classical

noncomputable section

namespace WreathCycleIndex

attribute [local instance] Fintype.ofFinite

/-! ### The numbers `M_m(G)` -/

section NumFixed

variable {X N N' : Type*}

/-- Conjugate permutations of the positions fix equally many orbits. -/
def fixedConj (G : Subgroup (Perm X)) {τ : Perm N} {τ' : Perm N'} (u : N ≃ N')
    (h : ∀ a, u (τ a) = τ' (u a)) :
    {ω : Orb G (N' ↪ X) // pull τ' ω = ω} ≃ {ω : Orb G (N ↪ X) // pull τ ω = ω} :=
  (pullEquiv u).subtypeEquiv fun ω => by
    change _ ↔ pull τ (pull u ω) = pull u ω
    have e : (τ : N ≃ N).trans u = u.trans τ' := Equiv.ext h
    rw [pull_pull, e, ← pull_pull]
    exact (pullEquiv u).injective.eq_iff.symm

variable [Finite N] [Finite N']

/-- `M_τ(G)` depends only on `G` and on the cycle lengths of `τ`. -/
theorem fixedCount_eq (G : Subgroup (Perm X)) {τ : Perm N} {τ' : Perm N'} (h : cyc τ = cyc τ') :
    fixedCount G τ = fixedCount G τ' := by
  obtain ⟨u, hu⟩ := exists_conj h
  exact (Nat.card_congr (fixedConj G u hu)).symm

/-- `M_m(G)`: the number `M_τ(G)` for a permutation `τ` of `|m|` points with `m k` cycles of length `k`
for all `k`. -/
def numFixed (G : Subgroup (Perm X)) (m : ℕ+ →₀ ℕ) : ℕ := fixedCount G (exists_cyc_eq m).choose

theorem fixedCount_eq_numFixed (G : Subgroup (Perm X)) (τ : Perm N) :
    fixedCount G τ = numFixed G (cyc τ) :=
  fixedCount_eq G (exists_cyc_eq _).choose_spec.symm

end NumFixed

/-! ### The cycle index -/

/-- The **cycle index** `Z(H) = 1/|H| * ∑ h, ∏ k, s_k ^ c_k(h)` of a permutation group on a finite set. -/
def cycleIndex {Y : Type*} [Finite Y] (H : Subgroup (Perm Y)) : MvPolynomial ℕ+ ℚ :=
  MvPolynomial.C (1 / (Nat.card H : ℚ)) *
    ∑ h : H, (cyc (h : Perm Y)).prod fun k a => MvPolynomial.X k ^ a

theorem prod_X_pow (m : ℕ+ →₀ ℕ) :
    (m.prod fun k a => (MvPolynomial.X k : MvPolynomial ℕ+ ℚ) ^ a) = MvPolynomial.monomial m 1 := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul]

theorem coeff_cycleIndex {Y : Type*} [Finite Y] (H : Subgroup (Perm Y)) (m : ℕ+ →₀ ℕ) :
    (cycleIndex H).coeff m = Nat.card {h : H // cyc (h : Perm Y) = m} / Nat.card H := by
  rw [cycleIndex, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
  simp_rw [prod_X_pow, MvPolynomial.coeff_monomial]
  rw [sum_boole, one_div, inv_mul_eq_div,
    Nat.card_eq_fintype_card (α := {h : H // cyc (h : Perm Y) = m}), Fintype.card_subtype]

variable {X : Type*}

/-- `G_Δ^Δ`: the permutation group on the finite set `Δ` that is induced by the setwise stabilizer
of `Δ` in `G`. It consists of the permutations of `Δ` that are restrictions of elements of `G`. -/
def induced (G : Subgroup (Perm X)) (Δ : Finset X) : Subgroup (Perm Δ) where
  carrier := {π | ∃ g ∈ G, ∀ x : Δ, g x = π x}
  one_mem' := ⟨1, G.one_mem, fun _ => rfl⟩
  mul_mem' := by
    rintro π π' ⟨g, hg, h⟩ ⟨g', hg', h'⟩
    exact ⟨g * g', G.mul_mem hg hg', fun x => by rw [Perm.mul_apply, h', h]; rfl⟩
  inv_mem' := by
    rintro π ⟨g, hg, h⟩
    refine ⟨g⁻¹, G.inv_mem hg, fun x => ?_⟩
    rw [Perm.inv_eq_iff_eq, h]
    exact congrArg Subtype.val (π.apply_symm_apply x).symm

/-- The **modified cycle index** of `G`: the sum of the cycle indices of the groups `induced G Δ`, where
`Δ` runs over representatives of the orbits of `G` on finite subsets of `X`. It is a formal power series,
and the sum is taken coefficient by coefficient. For an oligomorphic group every coefficient is a finite
sum, see `finite_support_coeff`; by `cycleIndex_induced_smul` the choice of representatives does not
matter. -/
def modifiedCycleIndex (G : Subgroup (Perm X)) : MvPowerSeries ℕ+ ℚ :=
  fun m => ∑ᶠ D : Orb G (Finset X), (cycleIndex (induced G D.out)).coeff m

/-! ### Fixed orbits with a given image -/

section Image

variable {N : Type*} [Finite N] (G : Subgroup (Perm X))

/-- The orbit of the image of an injective map. -/
def imageOrb : Orb G (N ↪ X) → Orb G (Finset X) :=
  Quotient.map (fun u => univ.map u) (by
    rintro _ u ⟨g, rfl⟩
    refine ⟨g, ?_⟩
    ext x
    simp only [Finset.mem_smul_finset, mem_map, mem_univ, true_and, exists_exists_eq_and]
    exact Iff.rfl)

/-- The orbits of injective maps that are fixed by `τ` and have their image in the orbit `D`. -/
abbrev FixedOver (τ : Perm N) (D : Orb G (Finset X)) :=
  {ω : Orb G (N ↪ X) // pull τ ω = ω ∧ imageOrb G ω = D}

/-- A bijection to `Δ` as an injective map to `X`. -/
abbrev incl {Δ : Finset X} (u : N ≃ Δ) : N ↪ X := u.toEmbedding.trans (Embedding.subtype _)

variable {G}

theorem imageOrb_incl {Δ : Finset X} (u : N ≃ Δ) : imageOrb G (orb G (incl u)) = orb G Δ := by
  refine congrArg (orb G) ?_
  ext x
  simp only [mem_map, mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩; exact (u a).2
  · intro hx; exact ⟨u.symm ⟨x, hx⟩, congrArg Subtype.val (u.apply_symm_apply ⟨x, hx⟩)⟩

/-- Every orbit with image in the orbit of `Δ` contains a bijection to `Δ`. -/
theorem exists_incl {Δ : Finset X} {ω : Orb G (N ↪ X)} (h : imageOrb G ω = orb G Δ) :
    ∃ u : N ≃ Δ, orb G (incl u) = ω := by
  induction ω using Quotient.inductionOn with | _ v => ?_
  obtain ⟨g, hg⟩ := orb_eq.1 h
  have hv : ∀ a, (g • v) a ∈ Δ := fun a => by
    rw [← hg]
    exact Finset.smul_mem_smul_finset (mem_map_of_mem v (mem_univ a))
  refine ⟨Equiv.ofBijective (fun a => ⟨(g • v) a, hv a⟩) ⟨fun a b hab =>
    (g • v).injective (congrArg Subtype.val hab), ?_⟩, ?_⟩
  · rintro ⟨x, hx⟩
    rw [← hg] at hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_smul_finset.1 hx
    obtain ⟨a, -, rfl⟩ := mem_map.1 hy
    exact ⟨a, rfl⟩
  · exact (orb_eq.2 ⟨g, rfl⟩).symm

omit [Finite N] in
/-- Two bijections to `Δ` are in the same orbit of `G` exactly if they differ by an element of the
induced group. -/
theorem orb_incl_eq {Δ : Finset X} (u v : N ≃ Δ) :
    orb G (incl u) = orb G (incl v) ↔ u.symm.trans v ∈ induced G Δ := by
  rw [orb_eq]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g, g.2, fun x => ?_⟩
    have := DFunLike.congr_fun hg (u.symm x)
    change (g : Perm X) (u (u.symm x)) = v (u.symm x) at this
    rwa [u.apply_symm_apply] at this
  · rintro ⟨g, hg, h⟩
    refine ⟨⟨g, hg⟩, Embedding.ext fun a => ?_⟩
    change g (u a) = v a
    rw [h]
    change ((v (u.symm (u a)) : Δ) : X) = _
    rw [u.symm_apply_apply]

/-- The pairs of a bijection `u : N ≃ Δ` and an element `h` of the induced group with `τ u = u h`. -/
abbrev Pairs (G : Subgroup (Perm X)) (τ : Perm N) (Δ : Finset X) :=
  {p : (N ≃ Δ) × induced G Δ // ∀ a, p.1 (τ a) = (p.2 : Perm Δ) (p.1 a)}

omit [Finite N] in
theorem pull_incl (τ : Perm N) {Δ : Finset X} (u : N ≃ Δ) :
    pull τ (orb G (incl u)) = orb G (incl (τ.trans u)) := rfl

omit [Finite N] in
theorem fixed_incl_iff (τ : Perm N) {Δ : Finset X} (u : N ≃ Δ) :
    pull τ (orb G (incl u)) = orb G (incl u) ↔ ∃ h : induced G Δ, ∀ a, u (τ a) = (h : Perm Δ) (u a) := by
  rw [pull_incl, eq_comm, orb_incl_eq]
  constructor
  · intro h
    exact ⟨⟨_, h⟩, fun a => by change _ = u (τ (u.symm (u a))); rw [u.symm_apply_apply]⟩
  · rintro ⟨h, hh⟩
    have : u.symm.trans (τ.trans u) = (h : Perm Δ) := Equiv.ext fun x => by
      change u (τ (u.symm x)) = _
      rw [hh, u.apply_symm_apply]
    rw [this]; exact h.2

omit [Finite N] in
theorem Pairs.ext {τ : Perm N} {Δ : Finset X} {p q : Pairs G τ Δ} (h : p.1.1 = q.1.1) : p = q := by
  refine Subtype.ext (Prod.ext h (Subtype.ext (Equiv.ext fun x => ?_)))
  have h1 := p.2 (p.1.1.symm x)
  have h2 := q.2 (p.1.1.symm x)
  rw [← h, ← h1.symm.trans rfl] at h2
  rw [p.1.1.apply_symm_apply] at h2
  exact h2

/-- Every fixed orbit over `Δ` contains exactly `|G_Δ^Δ|` bijections to `Δ`, and each of them belongs to
one pair. -/
theorem card_pairs (τ : Perm N) (Δ : Finset X) :
    Nat.card (Pairs G τ Δ) = Nat.card (FixedOver G τ (orb G Δ)) * Nat.card (induced G Δ) := by
  rw [← Nat.card_prod]
  choose r hr using fun ω : FixedOver G τ (orb G Δ) => exists_incl ω.2.2
  refine (Nat.card_congr (Equiv.ofBijective
    (fun p : FixedOver G τ (orb G Δ) × induced G Δ => ?_) ⟨?_, ?_⟩)).symm
  · have h1 : orb G (incl (r p.1)) = orb G (incl ((r p.1).trans (p.2 : Perm Δ))) := by
      rw [orb_incl_eq]
      convert p.2.2 using 1
      ext x
      simp
    have h2 := (fixed_incl_iff (G := G) τ ((r p.1).trans (p.2 : Perm Δ))).1 (by
      rw [← h1, hr]; exact p.1.2.1)
    exact ⟨((r p.1).trans (p.2 : Perm Δ), h2.choose), h2.choose_spec⟩
  · rintro ⟨ω, h⟩ ⟨ω', h'⟩ e
    have e1 : (r ω).trans (h : Perm Δ) = (r ω').trans (h' : Perm Δ) :=
      congrArg (fun q : Pairs G τ Δ => q.1.1) e
    have e2 : ∀ (ω : FixedOver G τ (orb G Δ)) (h : induced G Δ),
        orb G (incl ((r ω).trans (h : Perm Δ))) = ω.1 := fun ω h => by
      rw [← hr ω, eq_comm, orb_incl_eq]
      convert h.2 using 1
      ext x
      simp
    have e3 : ω = ω' := Subtype.ext (by rw [← e2 ω h, e1, e2])
    subst e3
    refine Prod.ext rfl (Subtype.ext (Equiv.ext fun x => ?_))
    have := DFunLike.congr_fun e1 ((r ω).symm x)
    simpa using this
  · rintro ⟨⟨u, h⟩, hu⟩
    have hf := (fixed_incl_iff (G := G) τ u).2 ⟨h, hu⟩
    let ω : FixedOver G τ (orb G Δ) := ⟨_, hf, imageOrb_incl u⟩
    refine ⟨(ω, ⟨(r ω).symm.trans u, (orb_incl_eq _ _).1 (hr ω)⟩), ?_⟩
    exact Pairs.ext (Equiv.ext fun x => by simp)

/-- The number of fixed orbits over `Δ` is `z_m` times the coefficient of `s^m` in the cycle index of the
induced group, where `m` is the sequence of cycle numbers of `τ`. -/
theorem card_fixedOver (τ : Perm N) (Δ : Finset X) :
    (Nat.card (FixedOver G τ (orb G Δ)) : ℚ) =
      z (cyc τ) * (cycleIndex (induced G Δ)).coeff (cyc τ) := by
  have h : Nat.card (Pairs G τ Δ) =
      Nat.card {h : induced G Δ // cyc (h : Perm Δ) = cyc τ} * z (cyc τ) := by
    have e : Pairs G τ Δ ≃ Σ h : {h : induced G Δ // cyc (h : Perm Δ) = cyc τ},
        {u : N ≃ Δ // ∀ a, u (τ a) = ((h.1 : induced G Δ) : Perm Δ) (u a)} :=
      { toFun := fun p => ⟨⟨p.1.2, (cyc_conj p.1.1 p.2).symm⟩, p.1.1, p.2⟩
        invFun := fun q => ⟨(q.2.1, q.1.1), q.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_sigma, sum_congr rfl fun h _ => card_conjugators h.2.symm,
      sum_const, card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  rw [card_pairs] at h
  have hG : (Nat.card (induced G Δ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [coeff_cycleIndex, mul_div_assoc', eq_div_iff hG, mul_comm (z _ : ℚ)]
  exact_mod_cast h

/-- The cycle index of the induced group depends only on the orbit of `Δ`. -/
theorem cycleIndex_induced_smul (g : G) (Δ : Finset X) :
    cycleIndex (induced G (g • Δ)) = cycleIndex (induced G Δ) := by
  ext m
  obtain ⟨σ, hσ⟩ := exists_cyc_eq m
  rw [← hσ]
  have hz : (z (cyc σ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (z_pos _).ne'
  refine mul_left_cancel₀ hz ?_
  rw [← card_fixedOver, ← card_fixedOver, (orb_eq (x := Δ) (y := g • Δ)).2 ⟨g, rfl⟩]

end Image

/-! ### Formula (2) -/

/-- A finite set is counted by the fibres of a map. -/
theorem card_eq_finsum_fiber {A B : Type*} [Finite A] (f : A → B) :
    (Nat.card A : ℚ) = ∑ᶠ b, (Nat.card {a // f a = b} : ℚ) := by
  rw [finsum_eq_sum_of_support_subset (s := univ.image f)]
  · rw [Nat.card_eq_fintype_card, ← card_univ, card_eq_sum_card_image f univ, Nat.cast_sum]
    exact sum_congr rfl fun b _ => by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  · intro b hb
    have h1 : Nat.card {a // f a = b} ≠ 0 := by simpa using hb
    obtain ⟨a, ha⟩ := (Nat.card_ne_zero.1 h1).1
    simpa using ⟨a, ha⟩

theorem coeff_induced_out (G : Subgroup (Perm X)) (m : ℕ+ →₀ ℕ) (D : Orb G (Finset X)) :
    (cycleIndex (induced G D.out)).coeff m =
      Nat.card (FixedOver G (exists_cyc_eq m).choose D) / z m := by
  have hz : (z m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (z_pos _).ne'
  have h := card_fixedOver (G := G) (exists_cyc_eq m).choose D.out
  rw [(exists_cyc_eq m).choose_spec, show orb G D.out = D from Quotient.out_eq D] at h
  rw [h, mul_div_cancel_left₀ _ hz]

/-- For an oligomorphic group, every coefficient of the modified cycle index is a finite sum. -/
theorem finite_support_coeff {G : Subgroup (Perm X)} (h : IsOligomorphic G) (m : ℕ+ →₀ ℕ) :
    (support fun D : Orb G (Finset X) => (cycleIndex (induced G D.out)).coeff m).Finite := by
  have := h.finite_embedding (Fin (size m))
  refine (Set.finite_range (imageOrb G (N := Fin (size m)))).subset fun D hD => ?_
  rw [mem_support, coeff_induced_out] at hD
  have h1 : Nat.card (FixedOver G (exists_cyc_eq m).choose D) ≠ 0 := by
    intro h0; rw [h0] at hD; simp at hD
  obtain ⟨ω⟩ := (Nat.card_ne_zero.1 h1).1
  exact ⟨ω.1, ω.2.2⟩

/-- **Lemma 1, formula (2).** For an oligomorphic group `G` the coefficient of `s^m` in the modified cycle
index is `M_m(G) / z_m`. -/
theorem coeff_modifiedCycleIndex {G : Subgroup (Perm X)} (h : IsOligomorphic G) (m : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff m (modifiedCycleIndex G) = (numFixed G m : ℚ) / z m := by
  have := h.finite_embedding (Fin (size m))
  change ∑ᶠ D : Orb G (Finset X), (cycleIndex (induced G D.out)).coeff m = _
  simp_rw [coeff_induced_out, div_eq_mul_inv]
  rw [← finsum_mul, numFixed, fixedCount,
    card_eq_finsum_fiber fun ω : {ω : Orb G (Fin (size m) ↪ X) //
      pull (exists_cyc_eq m).choose ω = ω} => imageOrb G ω.1]
  congr 1
  refine finsum_congr fun D => ?_
  rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ fun ω => imageOrb G ω = D)]

end WreathCycleIndex

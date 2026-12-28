import Conjectures.WreathCycleIndex.Induced
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
# The cycle index of a finite group: formula (3) of Lemma 1

For a permutation group `G` on a finite set, the coefficients of the expansion of the cycle index around
`s_1 = s_2 = ⋯ = 1` are the numbers `M_m(G) / z_m`. The proof counts the pairs of an element `g` of `G`
and an injective map `u` with `τ u = u g`, once by the orbit of `u` and once by the set of cycles of `g`
that the image of `u` covers.
-/

open Equiv Function Finset
open scoped Pointwise Classical

noncomputable section

namespace WreathCycleIndex

attribute [local instance] Fintype.ofFinite

variable {X : Type*} [Finite X] {N : Type*} [Finite N]

/-- The injective maps `u` with `τ u = u g`. -/
abbrev EqMaps (τ : Perm N) (g : Perm X) := {u : N ↪ X // ∀ a, u (τ a) = g (u a)}

/-! ### Counting by orbits -/

/-- A twisted form of the orbit-counting lemma. Let `T` commute with the action of a finite group `G`. The
number of orbits that `T` maps to themselves is the average over `g` of the number of points `u` with
`T u = g • u`. -/
theorem sum_card_twisted {G U : Type*} [Group G] [Finite G] [MulAction G U] [Finite U] (T : U → U)
    (hT : ∀ (g : G) u, T (g • u) = g • T u) :
    ∑ g : G, Nat.card {u : U // T u = g • u} =
      Nat.card G * Nat.card {ω : Orb G U // ∃ u, orb G u = ω ∧ orb G (T u) = ω} := by
  rw [← Nat.card_sigma, mul_comm]
  let f : (Σ g : G, {u : U // T u = g • u}) →
      {ω : Orb G U // ∃ u, orb G u = ω ∧ orb G (T u) = ω} :=
    fun p => ⟨orb G p.2.1, p.2.1, rfl, (orb_eq.2 ⟨p.1, p.2.2.symm⟩).symm⟩
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  refine (sum_congr rfl fun ω _ => ?_).trans
    (by rw [sum_const, card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card])
  obtain ⟨_, u₀, rfl, hω⟩ := ω
  obtain ⟨g₀, hg₀⟩ := orb_eq.1 hω.symm
  have hk : ∀ u, ∃ k : G, orb G u = orb G u₀ → k • u₀ = u := fun u => by
    by_cases h : orb G u = orb G u₀
    · obtain ⟨k, hk⟩ := orb_eq.1 h.symm; exact ⟨k, fun _ => hk⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose k hk using hk
  rw [← Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G u₀)]
  have horb : ∀ {u}, orb G u = orb G u₀ → u ∈ MulAction.orbit G u₀ := fun h => ⟨k _, hk _ h⟩
  have horb' : ∀ u : MulAction.orbit G u₀, orb G (u : U) = orb G u₀ := fun u => by
    obtain ⟨g, hg⟩ := u.2; exact (orb_eq.2 ⟨g, hg⟩).symm
  refine Nat.card_congr (Equiv.symm
    { toFun := fun q => ⟨⟨k q.1 * g₀ * q.2 * (k q.1)⁻¹, q.1, ?_⟩, Subtype.ext (horb' q.1)⟩
      invFun := fun p => (⟨p.1.2.1, horb (congrArg Subtype.val p.2)⟩,
        ⟨g₀⁻¹ * (k p.1.2.1)⁻¹ * p.1.1 * k p.1.2.1, ?_⟩)
      left_inv := ?_
      right_inv := ?_ })
  · have h1 := hk q.1 (horb' q.1)
    calc T q.1 = k q.1 • T u₀ := by rw [← hT, h1]
      _ = (k q.1 * g₀) • (q.2 : G) • u₀ := by rw [q.2.2, mul_smul, hg₀]
      _ = (k q.1 * g₀ * q.2 * (k q.1)⁻¹) • k q.1 • u₀ := by
        rw [smul_smul, smul_smul, inv_mul_cancel_right]
      _ = _ := by rw [h1]
  · obtain ⟨⟨g, u, hu⟩, hp⟩ := p
    have h1 := hk u (congrArg Subtype.val hp)
    change (g₀⁻¹ * (k u)⁻¹ * g * k u) • u₀ = u₀
    rw [mul_smul, h1, mul_smul, ← hu, ← h1, hT, mul_smul, h1, inv_smul_smul, ← hg₀, inv_smul_smul]
  · rintro ⟨⟨u, hu⟩, s⟩
    refine Prod.ext rfl (Subtype.ext ?_)
    change g₀⁻¹ * (k u)⁻¹ * (k u * g₀ * s * (k u)⁻¹) * k u = s
    group
  · rintro ⟨⟨g, u, hu⟩, hp⟩
    refine Subtype.ext (Sigma.subtype_ext ?_ rfl)
    change k u * g₀ * (g₀⁻¹ * (k u)⁻¹ * g * k u) * (k u)⁻¹ = g
    group

/-- `M_τ(G)` is the average over `g ∈ G` of the number of injective maps `u` with `τ u = u g`. -/
theorem sum_card_eqMaps (G : Subgroup (Perm X)) (τ : Perm N) :
    ∑ g : G, Nat.card (EqMaps τ (g : Perm X)) = Nat.card G * fixedCount G τ := by
  have : Finite (N ↪ X) := Finite.of_injective _ DFunLike.coe_injective
  have h := sum_card_twisted (G := G) (U := N ↪ X) (fun u => τ.toEmbedding.trans u) fun _ _ => rfl
  have h1 : fixedCount G τ = Nat.card {ω : Orb G (N ↪ X) //
      ∃ u, orb G u = ω ∧ orb G (τ.toEmbedding.trans u) = ω} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun ω => ?_)
    constructor
    · intro hω
      induction ω using Quotient.inductionOn with | _ u => ?_
      exact ⟨u, rfl, hω⟩
    · rintro ⟨u, rfl, hu⟩; exact hu
  rw [h1, ← h]
  exact sum_congr (Finset.ext fun _ => by simp) fun g _ =>
    Nat.card_congr (Equiv.subtypeEquivRight fun u =>
    ⟨fun h => Embedding.ext h, fun h a => DFunLike.congr_fun h a⟩)

/-! ### Counting by sets of cycles -/

/-- The cycle numbers of a set of cycles of `g`. -/
def cycOf (g : Perm X) (S : Finset (Cyc g)) : ℕ+ →₀ ℕ := ∑ c ∈ S, Finsupp.single (cycLen g c) 1

/-- The points on the cycles in `S`. -/
abbrev Covered (g : Perm X) (S : Finset (Cyc g)) := {x : X // (Quotient.mk _ x : Cyc g) ∈ S}

omit [Finite X] in
theorem mk_apply (g : Perm X) (x : X) : (Quotient.mk _ (g x) : Cyc g) = Quotient.mk _ x :=
  Quotient.sound (Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl _ _))

/-- The restriction of `g` to the points on the cycles in `S`. -/
def restrict (g : Perm X) (S : Finset (Cyc g)) : Perm (Covered g S) :=
  g.subtypeEquiv fun x => by rw [mk_apply]

/-- An equivariant injective map covers the cycles in the range of `cycMap`; their cycle numbers are
those of `τ`. -/
theorem cycOf_range (τ : Perm N) (g : Perm X) (u : N ↪ X) (hu : ∀ a, u (τ a) = g (u a)) :
    cycOf g (univ.map (cycMap u hu)) = cyc τ := by
  rw [cycOf, sum_map, cyc]
  exact sum_congr rfl fun c _ => by rw [cycLen_cycMap]

theorem cyc_restrict (g : Perm X) (S : Finset (Cyc g)) : cyc (restrict g S) = cycOf g S := by
  let u : Covered g S ↪ X := Embedding.subtype _
  have hu : ∀ a, u (restrict g S a) = g (u a) := fun _ => rfl
  rw [← cycOf_range (restrict g S) g u hu]
  congr 1
  ext c
  induction c using Quotient.inductionOn with | _ x => ?_
  rw [mem_map]
  constructor
  · rintro ⟨c, -, hc⟩
    induction c using Quotient.inductionOn with | _ y => ?_
    rw [← hc]; exact y.2
  · intro hx; exact ⟨Quotient.mk _ ⟨x, hx⟩, mem_univ _, rfl⟩

/-- The equivariant injective maps that cover the cycles in `S` are the bijections to the points on these
cycles that conjugate `τ` to the restriction of `g`. -/
def coverEquiv (τ : Perm N) (g : Perm X) (S : Finset (Cyc g)) :
    {u : EqMaps τ g // univ.map (cycMap u.1 u.2) = S} ≃
      {u : N ≃ Covered g S // ∀ a, u (τ a) = restrict g S (u a)} where
  toFun u := ⟨Equiv.ofBijective (fun a => ⟨u.1.1 a,
      (Finset.ext_iff.1 u.2 _).1 (mem_map.2 ⟨Quotient.mk _ a, mem_univ _, rfl⟩)⟩)
    ⟨fun a b h => u.1.1.injective (congrArg Subtype.val h), by
      rintro ⟨x, hx⟩
      obtain ⟨c, -, hc⟩ := mem_map.1 ((Finset.ext_iff.1 u.2 _).2 hx)
      induction c using Quotient.inductionOn with | _ a => ?_
      obtain ⟨n, hn⟩ : g.SameCycle (u.1.1 a) x := Quotient.exact hc
      exact ⟨(τ ^ n) a, Subtype.ext ((sameCycle_map u.1.1 u.1.2 a n).trans hn)⟩⟩,
    fun a => Subtype.ext (u.1.2 a)⟩
  invFun u := ⟨⟨u.1.toEmbedding.trans (Embedding.subtype _), fun a =>
      congrArg Subtype.val (u.2 a)⟩, by
    ext c
    induction c using Quotient.inductionOn with | _ x => ?_
    rw [mem_map]
    constructor
    · rintro ⟨c, -, hc⟩
      induction c using Quotient.inductionOn with | _ a => ?_
      rw [← hc]; exact (u.1 a).2
    · intro hx
      exact ⟨Quotient.mk _ (u.1.symm ⟨x, hx⟩), mem_univ _,
        congrArg (fun y : Covered g S => (Quotient.mk _ (y : X) : Cyc g))
          (u.1.apply_symm_apply ⟨x, hx⟩)⟩⟩
  left_inv _ := rfl
  right_inv u := Subtype.ext (Equiv.ext fun _ => rfl)

/-- The number of injective maps `u` with `τ u = u g` is `z_m` times the number of sets of cycles of `g`
with the cycle numbers `m` of `τ`. -/
theorem card_eqMaps (τ : Perm N) (g : Perm X) :
    Nat.card (EqMaps τ g) = #{S : Finset (Cyc g) | cycOf g S = cyc τ} * z (cyc τ) := by
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv fun u : EqMaps τ g => univ.map (cycMap u.1 u.2)),
    Nat.card_sigma, ← sum_const_nat (m := z (cyc τ)) (f := fun _ => z (cyc τ)) fun _ _ => rfl,
    sum_filter]
  refine sum_congr rfl fun S _ => ?_
  rw [Nat.card_congr (coverEquiv τ g S)]
  split_ifs with h
  · exact card_conjugators (by rw [cyc_restrict, h])
  · rw [Nat.card_eq_zero]
    refine Or.inl ⟨fun u => h ?_⟩
    rw [← cyc_restrict]; exact (cyc_conj u.1 u.2).symm

/-! ### The expansion around `s_1 = s_2 = ⋯ = 1` -/

/-- The substitution `s_k ↦ s_k + 1`. -/
def shiftUp : MvPolynomial ℕ+ ℚ →ₐ[ℚ] MvPolynomial ℕ+ ℚ :=
  MvPolynomial.aeval fun k => MvPolynomial.X k + 1

/-- The substitution `s_k ↦ s_k - 1`. -/
def shiftDown : MvPolynomial ℕ+ ℚ →ₐ[ℚ] MvPolynomial ℕ+ ℚ :=
  MvPolynomial.aeval fun k => MvPolynomial.X k - 1

theorem shiftDown_shiftUp (p : MvPolynomial ℕ+ ℚ) : shiftDown (shiftUp p) = p := by
  have : shiftDown.comp shiftUp = AlgHom.id ℚ (MvPolynomial ℕ+ ℚ) :=
    MvPolynomial.algHom_ext fun k => by simp [shiftDown, shiftUp]
  exact DFunLike.congr_fun this p

theorem prod_cyc (g : Perm X) :
    ((cyc g).prod fun k a => (MvPolynomial.X k : MvPolynomial ℕ+ ℚ) ^ a) =
      ∏ c : Cyc g, MvPolynomial.X (cycLen g c) := by
  rw [prod_X_pow, cyc, MvPolynomial.monomial_sum_one]
  rfl

theorem shiftUp_prod (g : Perm X) :
    shiftUp ((cyc g).prod fun k a => MvPolynomial.X k ^ a) =
      ∑ S : Finset (Cyc g), MvPolynomial.monomial (cycOf g S) 1 := by
  rw [prod_cyc, map_prod]
  simp only [shiftUp, MvPolynomial.aeval_X]
  rw [prod_add_one, powerset_univ]
  refine sum_congr rfl fun S _ => ?_
  rw [cycOf, MvPolynomial.monomial_sum_one]
  rfl

/-- For a finite group, `Z(G)` with `s_k + 1` in place of `s_k` has the coefficients `M_m(G) / z_m`. -/
theorem coeff_shiftUp (G : Subgroup (Perm X)) (m : ℕ+ →₀ ℕ) :
    (shiftUp (cycleIndex G)).coeff m = (numFixed G m : ℚ) / z m := by
  have hτ := (exists_cyc_eq m).choose_spec
  set τ := (exists_cyc_eq m).choose with hdef
  have hz : (z m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (z_pos _).ne'
  have hG : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h := sum_card_eqMaps G τ
  simp_rw [card_eqMaps, hτ] at h
  rw [← sum_mul] at h
  have h' : (∑ g : G, (#{S : Finset (Cyc (g : Perm X)) | cycOf (g : Perm X) S = m} : ℚ)) * z m =
      Nat.card G * numFixed G m := by exact_mod_cast h
  rw [cycleIndex, map_mul, map_sum, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
    MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
  simp_rw [shiftUp_prod, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, sum_boole]
  rw [one_div, inv_mul_eq_div, div_eq_div_iff hG hz, h', mul_comm]

/-- For a permutation group on a finite set, the modified cycle index is the cycle index with `s_k + 1` in
place of `s_k`. -/
theorem modifiedCycleIndex_eq (G : Subgroup (Perm X)) :
    modifiedCycleIndex G = (shiftUp (cycleIndex G) : MvPowerSeries ℕ+ ℚ) := by
  ext m
  rw [coeff_modifiedCycleIndex (isOligomorphic_of_finite G), MvPolynomial.coeff_coe, coeff_shiftUp]

/-- There is no injective map from a set with more than `|X|` elements. -/
theorem numFixed_eq_zero (G : Subgroup (Perm X)) {m : ℕ+ →₀ ℕ} (h : Nat.card X < size m) :
    numFixed G m = 0 := by
  rw [numFixed, fixedCount, Nat.card_eq_zero]
  refine Or.inl ⟨fun ω => ?_⟩
  obtain ⟨ω, -⟩ := ω
  induction ω using Quotient.inductionOn with | _ u => ?_
  have := Nat.card_le_card_of_injective u u.injective
  rw [Nat.card_fin] at this
  omega

theorem finite_size_le (n : ℕ) : {m : ℕ+ →₀ ℕ | size m ≤ n}.Finite := by
  have : ∀ m : ℕ+ →₀ ℕ, size m ≤ n → ∃ σ : Perm (Fin (size m)), cyc σ = m := fun m _ =>
    exists_cyc_eq m
  refine (Set.finite_iUnion fun k : Fin (n + 1) =>
    Set.finite_range fun σ : Perm (Fin k) => cyc σ).subset fun m hm => ?_
  exact Set.mem_iUnion.2 ⟨⟨size m, Nat.lt_succ_of_le hm⟩, exists_cyc_eq m⟩

/-- **Lemma 1, first formula in (3).** For a permutation group on a finite set `X`,
`Z(G) = ∑_{|m| ≤ |X|} M_m(G) * ∏ k, (s_k - 1) ^ m_k / (k ^ m_k * m_k!)`. The sum is finite by
`finite_size_le`. -/
theorem cycleIndex_expansion (G : Subgroup (Perm X)) :
    cycleIndex G = ∑ᶠ m ∈ {m : ℕ+ →₀ ℕ | size m ≤ Nat.card X},
      MvPolynomial.C ((numFixed G m : ℚ) / z m) *
        m.prod fun k a => (MvPolynomial.X k - 1) ^ a := by
  have h0 : ∀ m, m ∈ (shiftUp (cycleIndex G)).support → size m ≤ Nat.card X := fun m hm => by
    by_contra h
    rw [MvPolynomial.mem_support_iff, coeff_shiftUp, numFixed_eq_zero G (not_le.1 h)] at hm
    simp at hm
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_size_le _)]
  conv_lhs => rw [← shiftDown_shiftUp (cycleIndex G), (shiftUp (cycleIndex G)).as_sum, map_sum]
  refine (sum_subset (fun m hm => (Set.Finite.mem_toFinset _).2 (h0 m hm)) fun m _ hm => ?_).trans
    (sum_congr rfl fun m _ => ?_)
  · rw [MvPolynomial.notMem_support_iff.1 hm, MvPolynomial.monomial_zero, map_zero]
  · rw [shiftDown, MvPolynomial.aeval_monomial, coeff_shiftUp]
    rfl

instance : LeftCommutative fun (k : ℕ+) (p : MvPolynomial ℕ+ ℚ) => MvPolynomial.pderiv k p :=
  ⟨fun i j p => MvPolynomial.pderiv_comm i j p⟩

/-- The iterated partial derivative `∏ k, (∂/∂s_k) ^ m_k`. The order of the derivatives does not matter. -/
def mixedDeriv (m : ℕ+ →₀ ℕ) (p : MvPolynomial ℕ+ ℚ) : MvPolynomial ℕ+ ℚ :=
  (Finsupp.toMultiset m).foldr (fun k p => MvPolynomial.pderiv k p) p

theorem shiftUp_pderiv (k : ℕ+) (p : MvPolynomial ℕ+ ℚ) :
    shiftUp (MvPolynomial.pderiv k p) = MvPolynomial.pderiv k (shiftUp p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [shiftUp]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hp, map_mul, MvPolynomial.pderiv_mul]
    have h1 : shiftUp (MvPolynomial.X i) = MvPolynomial.X i + 1 := MvPolynomial.aeval_X _ _
    rw [h1, map_add, MvPolynomial.pderiv_one, add_zero, MvPolynomial.pderiv_X]
    congr 2
    by_cases h : k = i
    · subst h; simp
    · simp [h]

/-- `∏ k, m_k!`. -/
def factorials (m : ℕ+ →₀ ℕ) : ℕ := m.prod fun _ a => a.factorial

theorem factorials_add_single (m : ℕ+ →₀ ℕ) (k : ℕ+) :
    factorials (m + Finsupp.single k 1) = factorials m * (m k + 1) := by
  have h : ∀ m : ℕ+ →₀ ℕ, factorials m = (m k).factorial * factorials (m.erase k) := fun m =>
    (Finsupp.mul_prod_erase' m k _ fun _ => rfl).symm
  rw [h m, h (m + _), Finsupp.erase_add, Finsupp.erase_single, add_zero, Finsupp.add_apply,
    Finsupp.single_eq_same, Nat.factorial_succ]
  ring

theorem coeff_zero_foldr (s : Multiset ℕ+) (p : MvPolynomial ℕ+ ℚ) :
    (s.foldr (fun k p => MvPolynomial.pderiv k p) p).coeff 0 =
      factorials (Multiset.toFinsupp s) * p.coeff (Multiset.toFinsupp s) := by
  induction s using Multiset.induction_on generalizing p with
  | empty => simp [factorials]
  | cons k s ih =>
    have h1 : (k ::ₘ s).foldr (fun k p => MvPolynomial.pderiv k p) p =
        s.foldr (fun k p => MvPolynomial.pderiv k p) (MvPolynomial.pderiv k p) := by
      rw [← Multiset.singleton_add, add_comm, Multiset.foldr_add, Multiset.foldr_singleton]
    rw [h1, ih, ← Multiset.singleton_add, add_comm, map_add, Multiset.toFinsupp_singleton,
      factorials_add_single, MvPolynomial.coeff_pderiv]
    push_cast
    ring

theorem shiftUp_mixedDeriv (m : ℕ+ →₀ ℕ) (p : MvPolynomial ℕ+ ℚ) :
    shiftUp (mixedDeriv m p) = mixedDeriv m (shiftUp p) := by
  rw [mixedDeriv, mixedDeriv]
  induction Finsupp.toMultiset m using Multiset.induction_on with
  | empty => rfl
  | cons k s ih => rw [Multiset.foldr_cons, Multiset.foldr_cons, shiftUp_pderiv, ih]

theorem eval_one_eq (p : MvPolynomial ℕ+ ℚ) :
    MvPolynomial.eval (fun _ => 1) p = (shiftUp p).coeff 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [shiftUp]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← MvPolynomial.constantCoeff_eq, ← MvPolynomial.constantCoeff_eq,
      ← MvPolynomial.constantCoeff_eq, map_add]
  | mul_X p i hp =>
    have h1 : shiftUp (MvPolynomial.X i) = MvPolynomial.X i + 1 := MvPolynomial.aeval_X _ _
    rw [map_mul, map_mul, h1, hp, ← MvPolynomial.constantCoeff_eq, ← MvPolynomial.constantCoeff_eq,
      map_mul]
    simp

/-- **Lemma 1, second formula in (3).** For a permutation group on a finite set, `M_m(G)` is the value of
`∏ k, k ^ m_k * (∂/∂s_k) ^ m_k` applied to `Z(G)` at `s_1 = s_2 = ⋯ = 1`. -/
theorem numFixed_eq_deriv (G : Subgroup (Perm X)) (m : ℕ+ →₀ ℕ) :
    (numFixed G m : ℚ) = MvPolynomial.eval (fun _ => 1)
      (MvPolynomial.C (m.prod fun k a => ((k : ℕ) : ℚ) ^ a) * mixedDeriv m (cycleIndex G)) := by
  have hz : (z m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (z_pos _).ne'
  have hzm : (z m : ℚ) = (m.prod fun k a => ((k : ℕ) : ℚ) ^ a) * factorials m := by
    rw [z, factorials, Finsupp.prod, Finsupp.prod, Finsupp.prod, prod_mul_distrib]
    push_cast
    rfl
  rw [map_mul, MvPolynomial.eval_C, eval_one_eq, shiftUp_mixedDeriv, mixedDeriv, coeff_zero_foldr,
    Finsupp.toMultiset_toFinsupp, coeff_shiftUp, ← mul_assoc, ← hzm, mul_div_cancel₀ _ hz]

/-- The numbers `M_m(G)` determine the cycle index. -/
theorem cycleIndex_eq_of_numFixed {Y : Type*} [Finite Y] {G : Subgroup (Perm X)}
    {H : Subgroup (Perm Y)} (h : ∀ m, numFixed G m = numFixed H m) : cycleIndex G = cycleIndex H := by
  rw [← shiftDown_shiftUp (cycleIndex G), ← shiftDown_shiftUp (cycleIndex H)]
  exact congrArg _ (MvPolynomial.ext _ _ fun m => by rw [coeff_shiftUp, coeff_shiftUp, h])

/-- The cycle index determines the numbers `M_m(G)`. -/
theorem numFixed_eq_of_cycleIndex {Y : Type*} [Finite Y] {G : Subgroup (Perm X)}
    {H : Subgroup (Perm Y)} (h : cycleIndex G = cycleIndex H) (m : ℕ+ →₀ ℕ) :
    numFixed G m = numFixed H m := by
  have h1 := numFixed_eq_deriv G m
  rw [h, ← numFixed_eq_deriv H m] at h1
  exact_mod_cast h1

end WreathCycleIndex

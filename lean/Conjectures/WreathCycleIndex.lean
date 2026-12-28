import Conjectures.WreathCycleIndex.SpecialCases
import Conjectures.WreathCycleIndex.Parker

/-!
# Orbits on tuples and the cycle index of a generalised wreath product

Let `I` be a finite partially ordered set and let `G i` be a permutation group on a nonempty set `X i` for
every `i ∈ I`. The generalised wreath product `genWreath G` is a permutation group on `∏ i, X i`. This
development counts its orbits on tuples and calculates its cycle index.

* `card_orbits_tuples`, `card_orbits_distinct` (Theorem 1): the number of orbits on tuples, and on tuples
  of distinct points, is a sum over order-preserving maps from `I` to the partitions of the set of
  positions. The sets `X i` can be infinite and the numbers are cardinals.
* `card_fixed_orbits` (Theorem 2): the number of these orbits that are fixed by a permutation of the
  positions.
* `coeff_modifiedCycleIndex`, `cycleIndex_expansion`, `numFixed_eq_deriv` (Lemma 1): the numbers in
  Theorem 2 are, up to the factors `z_m`, the coefficients of the modified cycle index of an oligomorphic
  group, and of the expansion of the cycle index of a finite group around `s_1 = s_2 = ⋯ = 1`.
* `cycleIndex_genWreath_congr`, `modifiedCycleIndex_genWreath_congr` (Corollary, in this file): the cycle
  index of a generalised wreath product is determined by `I` and the cycle indices of the factors.
* `card_orbits_of_transitive`, `card_orbits_pairs`: the two cases that were known before.
* `parker_genWreath`: the formula for the Parker vector, and `parker_eq_card_cycles`: Parker's lemma.
-/

open Equiv Function Finset

noncomputable section

namespace WreathCycleIndex

attribute [local instance] Fintype.ofFinite

/-- The numbers `M_m(G)` determine the modified cycle index of an oligomorphic group, and conversely. -/
theorem modifiedCycleIndex_eq_iff {X Y : Type*} {G : Subgroup (Perm X)} {H : Subgroup (Perm Y)}
    (hG : IsOligomorphic G) (hH : IsOligomorphic H) :
    modifiedCycleIndex G = modifiedCycleIndex H ↔ ∀ m, numFixed G m = numFixed H m := by
  constructor
  · intro h m
    have hz : (z m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (z_pos _).ne'
    have h1 := coeff_modifiedCycleIndex hG m
    rw [h, coeff_modifiedCycleIndex hH m] at h1
    exact_mod_cast ((div_left_inj' hz).1 h1).symm
  · intro h
    ext m
    rw [coeff_modifiedCycleIndex hG, coeff_modifiedCycleIndex hH, h]

/-- The product in Theorem 2 is well defined: blocks `B` and `B'` on the same cycle of `τ` give induced
permutations with the same cycle numbers. -/
theorem cyc_inducedPerm_eq {I N : Type*} [PartialOrder I] [Finite N] {τ : Perm N} {φ : I →o Setoid N}
    (h : Invariant τ φ) (i : I) {B B' : Quotient (above φ i)}
    (hB : (blockPerm h i).SameCycle B B') : cyc (inducedPerm h i B) = cyc (inducedPerm h i B') := by
  obtain ⟨n, -, hn⟩ := hB.exists_pow_eq'
  have hr : cycSize (blockPerm h i) B = cycSize (blockPerm h i) B' :=
    congrArg PNat.val (congrArg (cycLen (blockPerm h i)) (Quotient.sound hB))
  refine cyc_conj (shift (up_quotPerm h i) n hn) fun x => Subtype.ext ?_
  change (quotPerm τ (φ i) (h i) ^ n) ((quotPerm τ (φ i) (h i) ^ cycSize (blockPerm h i) B) x) =
    (quotPerm τ (φ i) (h i) ^ cycSize (blockPerm h i) B') ((quotPerm τ (φ i) (h i) ^ n) x)
  rw [← hr, ← Perm.mul_apply, ← Perm.mul_apply, ← pow_add, ← pow_add, add_comm]

variable {I : Type*} [PartialOrder I] [Finite I] {X Y : I → Type*} [∀ i, Nonempty (X i)]
  [∀ i, Nonempty (Y i)]

/-- **Theorem 2** in terms of cycle numbers. Every number `M_m(W)` is a finite sum of products of numbers
`M_{m'}(G i)`, and the sequences `m'` depend only on `m` and the partially ordered set. -/
theorem numFixed_genWreath {G : ∀ i, Subgroup (Perm (X i))} (h : ∀ i, IsOligomorphic (G i))
    {N : Type*} [Finite N] (τ : Perm N) :
    numFixed (genWreath G) (cyc τ) =
      ∑ φ : InvariantMaps I τ, ∏ i, ∏ O : Cyc (blockPerm φ.2.1 i),
        numFixed (G i) (cyc (inducedPerm φ.2.1 i O.out)) := by
  rw [← fixedCount_eq_numFixed, fixedCount_genWreath h τ (fun _ _ O => O.out)
    fun _ _ O => Quotient.out_eq O]
  simp_rw [fixedCount_eq_numFixed]

/-- Every coefficient of the modified cycle index of a generalised wreath product of oligomorphic groups,
calculated from coefficients of the modified cycle indices of the factors. -/
theorem coeff_modifiedCycleIndex_genWreath {G : ∀ i, Subgroup (Perm (X i))}
    (h : ∀ i, IsOligomorphic (G i)) {N : Type*} [Finite N] (τ : Perm N) :
    (z (cyc τ) : ℚ) * MvPowerSeries.coeff (cyc τ) (modifiedCycleIndex (genWreath G)) =
      ∑ φ : InvariantMaps I τ, ∏ i, ∏ O : Cyc (blockPerm φ.2.1 i),
        (z (cyc (inducedPerm φ.2.1 i O.out)) : ℚ) *
          MvPowerSeries.coeff (cyc (inducedPerm φ.2.1 i O.out)) (modifiedCycleIndex (G i)) := by
  have hz : ∀ m, (z m : ℚ) ≠ 0 := fun m => Nat.cast_ne_zero.2 (z_pos _).ne'
  rw [coeff_modifiedCycleIndex (isOligomorphic_genWreath h), mul_div_cancel₀ _ (hz _),
    numFixed_genWreath h]
  push_cast
  refine sum_congr rfl fun φ _ => prod_congr rfl fun i _ => prod_congr rfl fun O _ => ?_
  rw [coeff_modifiedCycleIndex (h i), mul_div_cancel₀ _ (hz _)]

/-- The numbers `M_m(G i)` determine the numbers `M_m(W)`. -/
theorem numFixed_genWreath_congr {G : ∀ i, Subgroup (Perm (X i))} {H : ∀ i, Subgroup (Perm (Y i))}
    (hG : ∀ i, IsOligomorphic (G i)) (hH : ∀ i, IsOligomorphic (H i))
    (h : ∀ i m, numFixed (G i) m = numFixed (H i) m) (m : ℕ+ →₀ ℕ) :
    numFixed (genWreath G) m = numFixed (genWreath H) m := by
  obtain ⟨τ, hτ⟩ := exists_cyc_eq m
  rw [← hτ, numFixed_genWreath hG, numFixed_genWreath hH]
  simp_rw [h]

/-- **Corollary**, oligomorphic groups. The modified cycle index of a generalised wreath product is
determined by the partially ordered set and the modified cycle indices of the factors. -/
theorem modifiedCycleIndex_genWreath_congr {G : ∀ i, Subgroup (Perm (X i))}
    {H : ∀ i, Subgroup (Perm (Y i))} (hG : ∀ i, IsOligomorphic (G i))
    (hH : ∀ i, IsOligomorphic (H i))
    (h : ∀ i, modifiedCycleIndex (G i) = modifiedCycleIndex (H i)) :
    modifiedCycleIndex (genWreath G) = modifiedCycleIndex (genWreath H) :=
  (modifiedCycleIndex_eq_iff (isOligomorphic_genWreath hG) (isOligomorphic_genWreath hH)).2
    (numFixed_genWreath_congr hG hH fun i => (modifiedCycleIndex_eq_iff (hG i) (hH i)).1 (h i))

/-- **Corollary**, finite groups. The cycle index of a generalised wreath product of permutation groups on
finite sets is determined by the partially ordered set and the cycle indices of the factors. -/
theorem cycleIndex_genWreath_congr [∀ i, Finite (X i)] [∀ i, Finite (Y i)]
    {G : ∀ i, Subgroup (Perm (X i))} {H : ∀ i, Subgroup (Perm (Y i))}
    (h : ∀ i, cycleIndex (G i) = cycleIndex (H i)) :
    cycleIndex (genWreath G) = cycleIndex (genWreath H) :=
  cycleIndex_eq_of_numFixed (numFixed_genWreath_congr (fun i => isOligomorphic_of_finite (G i))
    (fun i => isOligomorphic_of_finite (H i)) fun i => numFixed_eq_of_cycleIndex (h i))

section Two

/-- If no two elements of `I` are comparable, the generalised wreath product is the direct product of the
groups `G i` acting coordinatewise. -/
theorem mem_genWreath_of_antichain {I : Type*} [PartialOrder I] [Finite I] {X : I → Type*}
    [∀ i, Nonempty (X i)] {G : ∀ i, Subgroup (Perm (X i))} (h : ∀ i j : I, ¬ i < j)
    (σ : Perm (∀ i, X i)) :
    σ ∈ genWreath G ↔ ∃ g : ∀ i, G i, ∀ x i, σ x i = (g i : Perm (X i)) (x i) := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun i => f i fun j => absurd j.2 (h i j), fun x i => ?_⟩
    rw [hf, Family.act]
    congr 3
    funext j
    exact absurd j.2 (h i j)
  · rintro ⟨g, hg⟩
    exact ⟨fun i _ => g i, fun x => funext fun i => hg x i⟩

/-- Over the chain `0 < 1` the generalised wreath product is the wreath product in its imprimitive action:
the coordinate `1` is moved by one element of `G 1`, and the coordinate `0` by an element of `G 0` that
depends on the coordinate `1` in an arbitrary way. -/
theorem mem_genWreath_fin_two {X : Fin 2 → Type*} [∀ i, Nonempty (X i)]
    {G : ∀ i, Subgroup (Perm (X i))} (σ : Perm (∀ i, X i)) :
    σ ∈ genWreath G ↔ ∃ (h : G 1) (f : X 1 → G 0), ∀ x,
      σ x 1 = (h : Perm (X 1)) (x 1) ∧ σ x 0 = (f (x 1) : Perm (X 0)) (x 0) := by
  have h1 : ∀ j : Set.Ioi (1 : Fin 2), False := fun ⟨j, hj⟩ => by
    have := Set.mem_Ioi.1 hj
    omega
  have h0 : ∀ j : Set.Ioi (0 : Fin 2), (1 : Fin 2) = j := fun ⟨j, hj⟩ => by
    have := Set.mem_Ioi.1 hj
    change 1 = j
    omega
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f 1 fun j => (h1 j).elim, fun y => f 0 fun j => h0 j ▸ y, fun x => ⟨?_, ?_⟩⟩
    · rw [hf, Family.act]
      congr 3
      funext j
      exact (h1 j).elim
    · rw [hf, Family.act]
      congr 3
      funext j
      have key : ∀ (l : Fin 2) (e : 1 = l), x l = e ▸ x 1 := by rintro _ rfl; rfl
      exact key j (h0 j)
  · rintro ⟨h, f, hf⟩
    refine ⟨Fin.cons (fun z => f (z ⟨1, by simp⟩)) (Fin.cons (fun _ => h) fun i => i.elim0),
      fun x => funext fun i => ?_⟩
    fin_cases i
    · exact (hf x).2
    · exact (hf x).1

end Two

section ParkerLemma

variable {X : Type*} (G : Subgroup (Perm X)) (k : ℕ)

/-- The cycle of `g` through `x`, as the set of the pairs `(y, g y)` for the points `y` of the cycle.
This also distinguishes the cycles of length 1. -/
def cycleAt (g : Perm X) (x : X) : Set (X × X) := {p | g.SameCycle x p.1 ∧ p.2 = g p.1}

/-- The `k`-cycles that occur in elements of `G`. -/
abbrev GroupCycles := {c : Set (X × X) // ∃ g ∈ G, ∃ x, cycSize g x = k ∧ c = cycleAt g x}

/-- Two cycles are equivalent if conjugation by an element of `G` takes one to the other. -/
def cycleSetoid : Setoid (GroupCycles G k) where
  r c c' := ∃ h ∈ G, ∀ x y, (h x, h y) ∈ c'.1 ↔ (x, y) ∈ c.1
  iseqv := ⟨fun _ => ⟨1, G.one_mem, fun _ _ => Iff.rfl⟩, fun {c c'} ⟨h, hG, H⟩ =>
    ⟨h⁻¹, G.inv_mem hG, fun x y => by rw [← H]; simp⟩, fun {_ _ _} ⟨h, hG, H⟩ ⟨h', hG', H'⟩ =>
    ⟨h' * h, G.mul_mem hG' hG, fun x y => by rw [← H, ← H']; rfl⟩⟩

variable {G k} [NeZero k]

theorem cycleAt_eq {u : ZMod k ↪ X} {g : Perm X} (hu : ∀ a, u (rot k a) = g (u a)) :
    cycleAt g (u 0) = {p | ∃ a, p = (u a, u (rot k a))} := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨n, hn⟩, hy⟩
    refine ⟨(rot k ^ n) 0, ?_⟩
    rw [hu, sameCycle_map u hu, hn]
    exact Prod.ext rfl hy
  · rintro ⟨a, ha⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ha
    exact ⟨(sameCycle_iff u hu 0 a).2 (sameCycle_rot 0 a), hu a⟩

variable [Finite X]

/-- Every `k`-cycle of `g` is parametrized by an equivariant injective map. -/
theorem exists_eqMap {g : Perm X} {x : X} (hx : cycSize g x = k) :
    ∃ u : ZMod k ↪ X, (∀ a, u (rot k a) = g (u a)) ∧ u 0 = x := by
  have hb : Bijective (fun u : EqMaps (rot k) g =>
      (⟨u.1 0, (cycSize_map u.1 u.2 0).trans (cycSize_rot 0)⟩ : {x // cycSize g x = k})) := by
    have : Finite (ZMod k ↪ X) := Finite.of_injective _ DFunLike.coe_injective
    refine (Nat.bijective_iff_injective_and_card _).2 ⟨?_, card_eqMaps_rot g⟩
    rintro ⟨u, hu⟩ ⟨v, hv⟩ h
    have h0 : u 0 = v 0 := congrArg Subtype.val h
    refine Subtype.ext (Embedding.ext fun a => ?_)
    obtain ⟨n, rfl⟩ := sameCycle_rot 0 a
    rw [sameCycle_map u hu, sameCycle_map v hv, h0]
  obtain ⟨u, hu⟩ := hb.2 ⟨x, hx⟩
  exact ⟨u.1, u.2, congrArg Subtype.val hu⟩

/-- **Parker's lemma.** The number of orbits of `G`, acting by conjugation, on the `k`-cycles of its
elements is the average number of points on `k`-cycles. So `parker G k` is the `k`-th entry of the Parker
vector in its usual definition. -/
theorem parker_eq_card_cycles (G : Subgroup (Perm X)) :
    parker G k = Nat.card (Quotient (cycleSetoid G k)) := by
  rw [parker_eq_fixedCount, fixedCount]
  congr 1
  have hex : ∀ ω : {ω : Orb G (ZMod k ↪ X) // pull (rot k) ω = ω},
      ∃ (u : ZMod k ↪ X) (g : G), orb G u = ω.1 ∧ ∀ a, u (rot k a) = (g : Perm X) (u a) := by
    rintro ⟨ω, h⟩
    induction ω using Quotient.inductionOn with | _ u => ?_
    obtain ⟨g, hg⟩ := orb_eq.1 h.symm
    exact ⟨u, g, rfl, fun a => (DFunLike.congr_fun hg a).symm⟩
  choose u g hu hg using hex
  let F : {ω : Orb G (ZMod k ↪ X) // pull (rot k) ω = ω} → Quotient (cycleSetoid G k) := fun ω =>
    Quotient.mk _ ⟨cycleAt (g ω : Perm X) (u ω 0), g ω, (g ω).2, u ω 0,
      (cycSize_map (u ω) (hg ω) 0).trans (cycSize_rot 0), rfl⟩
  refine Nat.card_congr (Equiv.ofBijective F ⟨fun ω ω' h => ?_, fun c => ?_⟩)
  · obtain ⟨h, hG, H⟩ := Quotient.exact h
    have H1 : ∀ x y, (h x, h y) ∈ cycleAt (g ω' : Perm X) (u ω' 0) ↔
      (x, y) ∈ cycleAt (g ω : Perm X) (u ω 0) := H
    rw [cycleAt_eq (hg ω), cycleAt_eq (hg ω')] at H1
    have H2 : ∀ a, ∃ b, h (u ω a) = u ω' b ∧ h (u ω (rot k a)) = u ω' (rot k b) := fun a => by
      obtain ⟨b, hb⟩ := (H1 _ _).2 ⟨a, rfl⟩
      exact ⟨b, Prod.ext_iff.1 hb⟩
    obtain ⟨b, hb, -⟩ := H2 0
    obtain ⟨n, -, hn⟩ := (sameCycle_rot (0 : ZMod k) b).exists_pow_eq'
    have H3 : ∀ m : ℕ, h (u ω ((rot k ^ m) 0)) = u ω' ((rot k ^ m) b) := by
      intro m
      induction m with
      | zero => exact hb
      | succ m ih =>
        obtain ⟨b', h1, h2⟩ := H2 ((rot k ^ m) 0)
        have h3 := (u ω').injective (ih.symm.trans h1)
        rw [pow_succ', Perm.mul_apply, h2, ← h3, Perm.mul_apply]
    have H4 : ∀ (m : ℕ) a, u ω' ((rot k ^ m) a) = ((g ω' : Perm X) ^ m) (u ω' a) := fun m a =>
      sameCycle_map (u ω') (hg ω') a m
    apply Subtype.ext
    rw [← hu ω, ← hu ω']
    refine orb_eq.2 ⟨(g ω' ^ n)⁻¹ * ⟨h, hG⟩, Embedding.ext fun a => ?_⟩
    obtain ⟨m, -, rfl⟩ := (sameCycle_rot (0 : ZMod k) a).exists_pow_eq'
    change ((g ω' : Perm X) ^ n)⁻¹ (h (u ω ((rot k ^ m) 0))) = _
    rw [H3, Perm.inv_eq_iff_eq, ← H4, ← hn, ← Perm.mul_apply, ← Perm.mul_apply, ← pow_add,
      ← pow_add, add_comm]
  · induction c using Quotient.inductionOn with | _ c => ?_
    obtain ⟨c, γ, hγ, x, hx, rfl⟩ := c
    obtain ⟨v, hv, rfl⟩ := exists_eqMap hx
    let ω : {ω : Orb G (ZMod k ↪ X) // pull (rot k) ω = ω} :=
      ⟨orb G v, (orb_eq.2 ⟨⟨γ, hγ⟩, Embedding.ext fun a => (hv a).symm⟩).symm⟩
    refine ⟨ω, Quotient.sound ?_⟩
    obtain ⟨h, hh⟩ := orb_eq.1 (hu ω)
    have hh' : ∀ a, (h : Perm X) (u ω a) = v a := fun a => DFunLike.congr_fun hh a
    refine ⟨h, h.2, fun x y => ?_⟩
    change _ ∈ cycleAt γ (v 0) ↔ _ ∈ cycleAt (g ω : Perm X) (u ω 0)
    rw [cycleAt_eq hv, cycleAt_eq (hg ω)]
    refine exists_congr fun a => ?_
    rw [← hh', ← hh', Prod.ext_iff, Prod.ext_iff]
    exact and_congr (h : Perm X).injective.eq_iff (h : Perm X).injective.eq_iff

end ParkerLemma

end WreathCycleIndex

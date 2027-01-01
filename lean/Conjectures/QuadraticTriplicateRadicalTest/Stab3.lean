import Conjectures.QuadraticTriplicateRadicalTest.Stab2

/-!
# The stability lemma

Conclusion of the stability lemma of `results/quadratic-triplicate-functions/RADICALS.md`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace QuadraticTriplicateRadicalTest

open Finset Conjectures.QuadraticTriplicate

section stab3

variable {X Y : Type*} [AddCommGroup X] [Module (ZMod 2) X] [Fintype X] [DecidableEq X]
  [AddCommGroup Y] [Module (ZMod 2) Y] [DecidableEq Y]

lemma pow_quarter {i j d : ℕ} (hj : 2 * 2 ^ j = 2 ^ d) (hij : 2 ^ i < 2 ^ j) :
    4 * 2 ^ i ≤ 2 ^ d ∧ (4 * 2 ^ i ≠ 2 ^ d → 8 * 2 ^ i ≤ 2 ^ d) := by
  have hj' : j + 1 = d := by
    have : 2 ^ (j + 1) = 2 ^ d := by rw [pow_succ, mul_comm]; exact hj
    exact Nat.pow_right_injective (le_refl 2) this
  have hi : i < j := (Nat.pow_lt_pow_iff_right (by norm_num)).1 hij
  subst hj'
  constructor
  · calc 4 * 2 ^ i = 2 ^ (i + 2) := by rw [pow_add]; ring
      _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · intro hne
    have : i + 3 ≤ j + 1 := by
      by_contra hc
      apply hne
      rw [show j + 1 = i + 2 by omega, pow_add]; ring
    calc 8 * 2 ^ i = 2 ^ (i + 3) := by rw [pow_add]; ring
      _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) this

/-- The conclusion of the stability lemma. -/
def StabConcl (ψ : X →+ Y) (K : X → Y) : Prop :=
  ∃ (ε : ZMod 2) (μ : X →+ ZMod 2),
    (∀ z, K z = (ε + μ z) • ψ z) ∨
    ∃ (α β : X →+ ZMod 2) (a b : ZMod 2) (p : X),
      (∃ z₁ z₂, α z₁ = 1 ∧ β z₁ = 0 ∧ α z₂ = 0 ∧ β z₂ = 1) ∧ ¬ (a = 0 ∧ b = 0) ∧
      α p = a ∧ β p = b ∧ ∀ z, K z = (ε + μ z) • ψ z + if α z = a ∧ β z = b then ψ p else 0

variable (ψ : X →+ Y) (hψ : Function.Injective ψ)
include hψ

/-- A degree-two map vanishing on a subgroup of index two. -/
lemma core {d : ℕ} (hX : Fintype.card X = 2 ^ d) {K1 : X → Y} (hK1 : IsQuad K1)
    {H : Finset X} (hH : IsSub H) (hHc : 2 * H.card = 2 ^ d)
    (hvan : ∀ t ∈ H, K1 t = 0) (hE : 4 * (exc ψ K1).card < 2 ^ d) :
    ∃ h' : X →+ ZMod 2, (∀ z, K1 z = h' z • ψ z) ∨
      ∃ (α β : X →+ ZMod 2) (a b : ZMod 2) (p : X),
        (∃ z₁ z₂, α z₁ = 1 ∧ β z₁ = 0 ∧ α z₂ = 0 ∧ β z₂ = 1) ∧ ¬ (a = 0 ∧ b = 0) ∧
        α p = a ∧ β p = b ∧ ∀ z, K1 z = h' z • ψ z + if α z = a ∧ β z = b then ψ p else 0 := by
  classical
  have hHc' : 2 * H.card = Fintype.card X := by rw [hX]; exact hHc
  obtain ⟨h, hh⟩ := hH.exists_hom_of_index_two hHc'
  obtain ⟨z0, hz0⟩ := exists_notMem_of_card hHc'
  set c := K1 z0 with hc
  set N := hK1.P z0 with hN
  have hcos : ∀ t ∈ H, K1 (z0 + t) = c + N t := by
    intro t ht; rw [hK1.map_add, hvan t ht, add_zero]; rfl
  have hh1 : ∀ z, z ∉ H → h z = 1 := fun z hz => zmod2_ne_zero fun h0 => hz ((hh z).1 h0)
  have hsplit : ∀ z, z ∉ H → z0 + z ∈ H ∧ z = z0 + (z0 + z) := fun z hz =>
    ⟨hH.add_mem_of_two hHc' hz0 hz, by rw [← add_assoc, a2, zero_add]⟩
  set S0 := H.filter fun t => c + N t = 0 with hS0
  set S1 := H.filter fun t => c + N t = ψ (z0 + t) with hS1
  set D0 := H.filter fun t => N t = 0 with hD0
  set D1 := H.filter fun t => N t + ψ t = 0 with hD1
  have hD0s : IsSub D0 := by
    refine ⟨mem_filter.2 ⟨hH.1, map_zero N⟩, fun a ha b hb => ?_⟩
    rw [mem_filter] at ha hb ⊢
    exact ⟨hH.2 _ ha.1 _ hb.1, by rw [map_add, ha.2, hb.2, add_zero]⟩
  have hD1s : IsSub D1 := by
    refine ⟨mem_filter.2 ⟨hH.1, by simp⟩, fun a ha b hb => ?_⟩
    rw [mem_filter] at ha hb ⊢
    refine ⟨hH.2 _ ha.1 _ hb.1, ?_⟩
    rw [map_add, map_add, add_add_add_comm, ha.2, hb.2, add_zero]
  -- counting the coset
  have hcount : H.card ≤ S0.card + S1.card + (exc ψ K1).card := by
    have h1 : H.filter (fun t => ¬ z0 + t ∈ exc ψ K1) ⊆ S0 ∪ S1 := by
      intro t ht
      rw [mem_filter] at ht
      obtain ⟨a, ha⟩ := notMem_exc.1 ht.2
      rw [hcos t ht.1] at ha
      rcases zmod2_cases a with rfl | rfl
      · apply mem_union_left; rw [mem_filter]; exact ⟨ht.1, by simpa using ha⟩
      · apply mem_union_right; rw [mem_filter]; exact ⟨ht.1, by simpa using ha⟩
    have h2 : (H.filter fun t => z0 + t ∈ exc ψ K1).card ≤ (exc ψ K1).card := by
      refine card_le_card_of_injOn (z0 + ·) ?_ ?_
      · intro t ht
        simp only [mem_coe, mem_filter] at ht
        exact ht.2
      · intro a _ b _ hab
        exact add_left_cancel hab
    have h3 := card_filter_add_card_filter_not (s := H) (fun t => z0 + t ∈ exc ψ K1)
    have h4 := card_le_card h1
    have h5 := card_union_le S0 S1
    omega
  -- cosets of the kernels
  have hS0D0 : ∀ t0 ∈ S0, S0.card = D0.card := by
    intro t0 ht0
    rw [mem_filter] at ht0
    have e0 : c = N t0 := eq_iff_add_eq_zero.2 ht0.2
    apply card_nbij' (· + t0) (· + t0)
    · intro t ht
      simp only [mem_coe, hS0, hD0, hS1, hD1, mem_filter] at ht ⊢
      refine ⟨hH.2 _ ht.1 _ ht0.1, ?_⟩
      rw [map_add, ← eq_iff_add_eq_zero.2 ht.2, ← e0, a2]
    · intro s hs
      simp only [mem_coe, hS0, hD0, hS1, hD1, mem_filter] at hs ⊢
      refine ⟨hH.2 _ hs.1 _ ht0.1, ?_⟩
      rw [map_add, hs.2, zero_add, e0, a2]
    · intro t _; simp [add_assoc, a2]
    · intro s _; simp [add_assoc, a2]
  have hS1D1 : ∀ t1 ∈ S1, S1.card = D1.card := by
    intro t1 ht1
    rw [mem_filter] at ht1
    apply card_nbij' (· + t1) (· + t1)
    · intro t ht
      simp only [mem_coe, hS0, hD0, hS1, hD1, mem_filter] at ht ⊢
      refine ⟨hH.2 _ ht.1 _ ht1.1, ?_⟩
      have e1 := ht.2
      have e2 := ht1.2
      rw [eq_iff_add_eq_zero, map_add] at e1 e2
      rw [map_add, map_add]
      calc N t + N t1 + (ψ t + ψ t1)
          = (c + N t + (ψ z0 + ψ t)) + (c + N t1 + (ψ z0 + ψ t1)) := by c2
        _ = 0 := by rw [e1, e2, add_zero]
    · intro s hs
      simp only [mem_coe, hS0, hD0, hS1, hD1, mem_filter] at hs ⊢
      refine ⟨hH.2 _ hs.1 _ ht1.1, ?_⟩
      have e1 := hs.2
      have e2 := ht1.2
      rw [eq_iff_add_eq_zero] at e2 ⊢
      rw [map_add] at e2
      rw [map_add, map_add, map_add]
      calc c + (N s + N t1) + (ψ z0 + (ψ s + ψ t1))
          = (N s + ψ s) + (c + N t1 + (ψ z0 + ψ t1)) := by c2
        _ = 0 := by rw [e1, e2, add_zero]
    · intro t _; simp [add_assoc, a2]
    · intro s _; simp [add_assoc, a2]
  obtain ⟨jH, -, hjH⟩ := hH.exists_pow hX
  have hjd : 2 * 2 ^ jH = 2 ^ d := by rw [← hjH]; exact hHc
  -- the two degenerate cases
  by_cases hA : S0.card = H.card
  · have hS0H : S0 = H := eq_of_subset_of_card_le (filter_subset _ _) hA.ge
    refine ⟨0, Or.inl fun z => ?_⟩
    rw [AddMonoidHom.zero_apply, zero_smul]
    by_cases hz : z ∈ H
    · exact hvan z hz
    · obtain ⟨h1, h2⟩ := hsplit z hz
      rw [h2, hcos _ h1]
      have : z0 + z ∈ S0 := by rw [hS0H]; exact h1
      exact (mem_filter.1 this).2
  by_cases hB : S1.card = H.card
  · have hS1H : S1 = H := eq_of_subset_of_card_le (filter_subset _ _) hB.ge
    refine ⟨h, Or.inl fun z => ?_⟩
    by_cases hz : z ∈ H
    · rw [hvan z hz, (hh z).2 hz, zero_smul]
    · obtain ⟨h1, h2⟩ := hsplit z hz
      rw [hh1 z hz, one_smul]
      conv_lhs => rw [h2]
      rw [hcos _ h1]
      have : z0 + z ∈ S1 := by rw [hS1H]; exact h1
      rw [(mem_filter.1 this).2, ← h2]
  -- sizes of the two cosets
  have hq : ∀ (S D : Finset X), S ⊆ H → IsSub D → (∀ t ∈ S, S.card = D.card) →
      S.card ≠ H.card → 4 * S.card ≤ 2 ^ d ∧ (4 * S.card ≠ 2 ^ d → 8 * S.card ≤ 2 ^ d) := by
    intro S D hSH hD hSD hne
    rcases S.eq_empty_or_nonempty with h0 | ⟨t, ht⟩
    · rw [h0, card_empty]; simp
    · rw [hSD t ht] at hne ⊢
      obtain ⟨i, -, hi⟩ := hD.exists_pow hX
      have hlt : D.card < H.card := by
        rw [← hSD t ht]; exact lt_of_le_of_ne (card_le_card hSH) (by rwa [hSD t ht])
      rw [hi, hjH] at hlt
      rw [hi]
      exact pow_quarter hjd hlt
  have q0 := hq S0 D0 (filter_subset _ _) hD0s hS0D0 hA
  have q1 := hq S1 D1 (filter_subset _ _) hD1s hS1D1 hB
  have hpos : 0 < 2 ^ d := by positivity
  have hHd : 4 * H.card = 2 * 2 ^ d := by omega
  rcases Classical.em (4 * S0.card = 2 ^ d) with e0 | e0
  · -- the coset `S0` is a quarter
    obtain ⟨t0, ht0⟩ : S0.Nonempty := card_pos.1 (by omega)
    obtain ⟨t1, ht1⟩ : S1.Nonempty := card_pos.1 (by omega)
    have hD : 2 * D0.card = H.card := by rw [← hS0D0 t0 ht0]; omega
    rw [mem_filter] at ht0 ht1
    obtain ⟨β, b, p, hind, hp1, hpb, hK⟩ :=
      build_A ψ hψ hH hHc' hh hz0 N c K1 hvan hcos hD ht0.1 ht0.2 ht1.1 ht1.2
    refine ⟨0, Or.inr ⟨h, β, 1, b, p, hind, by simp, hp1, hpb, fun z => ?_⟩⟩
    rw [hK z, AddMonoidHom.zero_apply, zero_smul, zero_add]
  · have e1 : 4 * S1.card = 2 ^ d := by
      by_contra e1
      have := q0.2 e0
      have := q1.2 e1
      omega
    obtain ⟨t0, ht0⟩ : S0.Nonempty := card_pos.1 (by omega)
    obtain ⟨t1, ht1⟩ : S1.Nonempty := card_pos.1 (by omega)
    have hD : 2 * D1.card = H.card := by rw [← hS1D1 t1 ht1]; omega
    rw [mem_filter] at ht0 ht1
    set K2 : X → Y := fun z => K1 z + h z • ψ z with hK2
    have hvan2 : ∀ t ∈ H, K2 t = 0 := by
      intro t ht; simp only [hK2]; rw [hvan t ht, (hh t).2 ht, zero_smul, add_zero]
    have hcos2 : ∀ t ∈ H, K2 (z0 + t) = (c + ψ z0) + (N + ψ) t := by
      intro t ht
      have hzt : z0 + t ∉ H := by rw [add_comm]; exact hH.add_notMem ht hz0
      simp only [hK2]
      rw [hcos t ht, hh1 _ hzt, one_smul, AddMonoidHom.add_apply, map_add]; c2
    have hD' : 2 * (H.filter fun t => (N + ψ) t = 0).card = H.card := hD
    obtain ⟨β, b, p, hind, hp1, hpb, hK⟩ :=
      build_A ψ hψ hH hHc' hh hz0 (N + ψ) (c + ψ z0) K2 hvan2 hcos2 hD' ht1.1
        (by rw [AddMonoidHom.add_apply, ← add_assoc, add_right_comm c, ht1.2, map_add, add_assoc,
          a2])
        ht0.1 (by rw [AddMonoidHom.add_apply, ← add_assoc, add_right_comm c, ht0.2, zero_add,
          map_add])
    refine ⟨h, Or.inr ⟨h, β, 1, b, p, hind, by simp, hp1, hpb, fun z => ?_⟩⟩
    have e : K1 z = K2 z + h z • ψ z := by simp only [hK2]; rw [add_assoc, a2, add_zero]
    rw [e, hK z, add_comm]

/-- On a subgroup of index two free of exceptions, `K` is `(ε + μ) ψ`. -/
lemma scalar_on {d : ℕ} (hd : 4 ≤ d) (hX : Fintype.card X = 2 ^ d) {K : X → Y} (hK : IsQuad K)
    (hK0 : K 0 = 0) {H : Finset X} (hH : IsSub H) (hHc : 2 * H.card = 2 ^ d)
    (hHE : ∀ z ∈ H, z ∉ exc ψ K) :
    ∃ (ε : ZMod 2) (μ : X →+ ZMod 2), ∀ t ∈ H, K t = (ε + μ t) • ψ t := by
  classical
  have hHc' : 2 * H.card = Fintype.card X := by rw [hX]; exact hHc
  let S := hH.toSubmodule
  have : Fintype S := Fintype.ofFinite _
  have hd1 : 2 ^ d = 2 * 2 ^ (d - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hcS : Fintype.card S = 2 ^ (d - 1) := by
    have : Fintype.card S = H.card := by
      rw [← Nat.card_eq_fintype_card]
      change Nat.card (↑H : Set X) = H.card
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
    omega
  let ψS : S →+ Y := ψ.comp S.subtype.toAddMonoidHom
  have hψS : Function.Injective ψS := fun a b hab => Subtype.ext (hψ hab)
  let KS : S → Y := fun t => K t
  have hKS : IsQuad KS := fun a b c => hK a b c
  have hKS0 : KS 0 = 0 := hK0
  have hexc : exc ψS KS = ∅ := by
    ext t
    simp only [notMem_empty, iff_false]
    have := hHE t t.2
    simp only [exc, mem_filter, mem_univ, true_and, not_and, not_not] at this ⊢
    exact this
  have h8 : 8 ≤ 2 ^ (d - 1) := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨ε, μS, hμS⟩ := assemble ψS hψS hKS hKS0 hcS
    (by rw [hexc, card_empty]; omega)
    (fun y hy hyE => nice_of_big ψS hψS hKS hKS0 hcS hy hyE (by
      have : G ψS KS y = univ := by
        ext z; simp [G, hexc]
      rw [this, card_univ, hcS]; omega))
  obtain ⟨z0, hz0⟩ := exists_notMem_of_card hHc'
  let f : X → ZMod 2 := fun z => if hz : z ∈ H then μS ⟨z, hz⟩ else 0
  have hf : ∀ a ∈ H, ∀ b ∈ H, f (a + b) = f a + f b := by
    intro a ha b hb
    simp only [f, ha, hb, hH.2 _ ha _ hb, dite_true]
    rw [← map_add]; rfl
  obtain ⟨μ, hμ⟩ := hH.ext_index_two hHc' hz0 f hf
  refine ⟨ε, μ, fun t ht => ?_⟩
  have := hμS ⟨t, ht⟩
  rw [hμ t ht]
  simp only [f, ht, dite_true]
  exact this

/-- The stability lemma when some subgroup of index two avoids the exceptions. -/
lemma stab_hyper {d : ℕ} (hd : 4 ≤ d) (hX : Fintype.card X = 2 ^ d) {K : X → Y}
    (hK : IsQuad K) (hK0 : K 0 = 0) (hE : 4 * (exc ψ K).card < 2 ^ d) {H : Finset X}
    (hH : IsSub H) (hHc : 2 * H.card = 2 ^ d) (hHE : ∀ z ∈ H, z ∉ exc ψ K) :
    StabConcl ψ K := by
  obtain ⟨ε, μ, hεμ⟩ := scalar_on ψ hψ hd hX hK hK0 hH hHc hHE
  set K1 : X → Y := fun z => K z + (ε + μ z) • ψ z with hK1d
  have hK1 : IsQuad K1 := hK.add (isQuad_scal ψ ε μ)
  have hvan : ∀ t ∈ H, K1 t = 0 := by
    intro t ht; simp only [hK1d]; rw [hεμ t ht, a2]
  have hE1 : exc ψ K1 = exc ψ K := exc_add_scal ψ K ε μ
  obtain ⟨h', hcase⟩ := core ψ hψ hX hK1 hH hHc hvan (by rw [hE1]; exact hE)
  have e : ∀ z, K z = K1 z + (ε + μ z) • ψ z := by
    intro z; simp only [hK1d]; rw [add_assoc, a2, add_zero]
  refine ⟨ε, μ + h', ?_⟩
  rcases hcase with h1 | ⟨α, β, a, b, p, hind, hab, hpa, hpb, h1⟩
  · left; intro z
    rw [e z, h1 z, AddMonoidHom.add_apply]; c2
  · right
    refine ⟨α, β, a, b, p, hind, hab, hpa, hpb, fun z => ?_⟩
    rw [e z, h1 z, AddMonoidHom.add_apply]; c2

omit hψ in
/-- **Stability lemma** (RADICALS.md). Let `X` be a binary space of dimension `d ≥ 4`,
`ψ : X → Y` injective and additive (the inclusion of `X` as a subspace `U ⊆ W`), and `K : X → Y`
of degree at most two with `K 0 = 0`. If `K z ∉ {0, ψ z}` for fewer than `2 ^ (d - 2)` inputs,
then `K z = ℓ(z) ψ(z) + 1_A(z) ψ(p)` with `ℓ = ε + μ` affine, where either the correction is
absent, or `A = {α = a, β = b}` for two independent functionals `α, β`, so that `A` is an affine
subspace of codimension two; `A` misses zero and contains `p`. -/
theorem stability {d : ℕ} (hd : 4 ≤ d) (hX : Fintype.card X = 2 ^ d) (ψ : X →+ Y)
    (hψ : Function.Injective ψ) (K : X → Y) (hK : ∀ a b c, polar K (a + b) c = polar K a c + polar K b c)
    (hK0 : K 0 = 0) (hE : 4 * (univ.filter fun z => K z ≠ 0 ∧ K z ≠ ψ z).card < 2 ^ d) :
    ∃ (ε : ZMod 2) (μ : X →+ ZMod 2),
      (∀ z, K z = (ε + μ z) • ψ z) ∨
      ∃ (α β : X →+ ZMod 2) (a b : ZMod 2) (p : X),
        (∃ z₁ z₂, α z₁ = 1 ∧ β z₁ = 0 ∧ α z₂ = 0 ∧ β z₂ = 1) ∧ ¬ (a = 0 ∧ b = 0) ∧
        α p = a ∧ β p = b ∧
        ∀ z, K z = (ε + μ z) • ψ z + if α z = a ∧ β z = b then ψ p else 0 := by
  change StabConcl ψ K
  by_cases hhyp : ∃ H : Finset X, IsSub H ∧ 2 * H.card = 2 ^ d ∧ ∀ z ∈ H, z ∉ exc ψ K
  · obtain ⟨H, hH, hHc, hHE⟩ := hhyp
    exact stab_hyper ψ hψ hd hX hK hK0 hE hH hHc hHE
  · have hnice : ∀ y, y ≠ 0 → y ∉ exc ψ K → Nice ψ K y := fun y hy hyE =>
      (nice_or_hyperplane ψ hψ hK hK0 (by omega) hX hy hyE hE).resolve_right hhyp
    have h4 : 4 ∣ 2 ^ d := by
      have : 2 ^ 2 ∣ 2 ^ d := Nat.pow_dvd_pow 2 (by omega)
      simpa using this
    obtain ⟨ε, μ, h⟩ := assemble ψ hψ hK hK0 hX (by obtain ⟨k, hk⟩ := h4; unfold exc; omega)
      hnice
    exact ⟨ε, μ, Or.inl h⟩

end stab3

end QuadraticTriplicateRadicalTest

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Module.ZMod
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ReduceModChar
import Mathlib.Algebra.Field.ZMod

/-! # Carlet's Open problem 1: linear structures of the differential support of APN maps

For a map `F : 𝔽₂ⁿ → 𝔽₂ⁿ` the Boolean function `γ_F` on `𝔽₂ⁿ × 𝔽₂ⁿ` is `1` at `(a, b)` exactly
when `a ≠ 0` and `b = F (x + a) + F x` for some `x`. A linear structure of a Boolean function
`f` is a nonzero shift `t` such that `f (z + t) + f z` is constant.

Main results (see `results/carlet-apn-linear-structures/PROOF.md`, Section 1):

* `CarletAPNLinearStructures.sidon_pairSums_no_period`: in any vector space over `ZMod 2`,
  the set of pair sums of a Sidon set whose size is a positive multiple of eight has no
  nonzero translation period.
* `CarletAPNLinearStructures.carlet_open_problem_1` (Theorem 1): for an APN map `F` on
  `Fin n → ZMod 2`, `γ_F` has a linear structure iff `n = 2`, and then it has exactly one.
-/

set_option linter.unusedSectionVars false

namespace CarletAPNLinearStructures

open Finset

/-- Normalizes an equation in a vector space over `ZMod 2` (all coefficients mod 2). -/
macro "char2" : tactic =>
  `(tactic| (module_nf <;>
    simp only [← Nat.cast_smul_eq_nsmul (ZMod 2), ← Int.cast_smul_eq_zsmul (ZMod 2)] <;>
    reduce_mod_char <;> simp))

section Sidon

variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [DecidableEq W]

theorem eq_of_add_eq_zero {x y : W} (h : x + y = 0) : x = y := by
  have : x = -y := eq_neg_of_add_eq_zero_left h
  rw [this, ZModModule.neg_eq_self]

theorem nsmul_of_even {k : ℕ} (hk : Even k) (v : W) : k • v = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_eq_zero_iff_even.mpr hk, zero_smul]

theorem nsmul_of_odd {k : ℕ} (hk : Odd k) (v : W) : k • v = v := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_eq_one_iff_odd.mpr hk, one_smul]

/-- A finite set `S` is a Sidon set if the sum of two distinct elements determines the
unordered pair. -/
def IsSidon (S : Finset W) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S, x ≠ y → z ≠ w → x + y = z + w →
    (x = z ∧ y = w) ∨ (x = w ∧ y = z)

/-- The set `D = {x + y : x, y ∈ S, x ≠ y}` of sums of two distinct elements. -/
def pairSums (S : Finset W) : Finset W :=
  S.offDiag.image (fun p => p.1 + p.2)

/-- `t` is a translation period of `D`, i.e. `D + t = D`. -/
def IsPeriod (D : Finset W) (t : W) : Prop :=
  ∀ z, z ∈ D ↔ z + t ∈ D

theorem mem_pairSums {S : Finset W} {d : W} :
    d ∈ pairSums S ↔ ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x + y = d := by
  unfold pairSums
  rw [mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_offDiag] at hp
    exact ⟨p.1, hp.1, p.2, hp.2.1, hp.2.2, rfl⟩
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨(x, y), mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩

theorem zero_notMem_pairSums (S : Finset W) : (0 : W) ∉ pairSums S := by
  rw [mem_pairSums]
  rintro ⟨x, -, y, -, hxy, h⟩
  exact hxy (eq_of_add_eq_zero h)

theorem fiber_eq {S : Finset W} (hS : IsSidon S) {p : W × W} (hp : p ∈ S.offDiag) :
    S.offDiag.filter (fun q => q.1 + q.2 = p.1 + p.2) = {p, p.swap} := by
  rw [mem_offDiag] at hp
  ext q
  simp only [mem_filter, mem_offDiag, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨hq1, hq2, hq⟩, hsum⟩
    rcases hS q.1 hq1 q.2 hq2 p.1 hp.1 p.2 hp.2.1 hq hp.2.2 hsum with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact Prod.ext h1 h2
    · right; exact Prod.ext h1 h2
  · rintro (rfl | rfl)
    · exact ⟨hp, rfl⟩
    · exact ⟨⟨hp.2.1, hp.1, Ne.symm hp.2.2⟩, add_comm _ _⟩

theorem ne_swap {S : Finset W} {p : W × W} (hp : p ∈ S.offDiag) : p ≠ p.swap := by
  intro h
  exact (mem_offDiag.mp hp).2.2 (congrArg Prod.fst h)

/-- `|D| = K(K-1)/2` for a Sidon set of size `K`. -/
theorem two_mul_card_pairSums {S : Finset W} (hS : IsSidon S) :
    2 * (pairSums S).card = S.card * (S.card - 1) := by
  have h := Finset.card_eq_sum_card_image (fun p : W × W => p.1 + p.2) S.offDiag
  have hfib : ∀ d ∈ pairSums S,
      (S.offDiag.filter (fun q : W × W => q.1 + q.2 = d)).card = 2 := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hd
    rw [fiber_eq hS hp, card_pair (ne_swap hp)]
  change S.offDiag.card = ∑ d ∈ pairSums S, _ at h
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul, offDiag_card] at h
  rw [Nat.mul_sub_one, h, mul_comm]

theorem sum_pairSums {S : Finset W} (hS : IsSidon S) :
    ∑ d ∈ pairSums S, d = ∑ p ∈ S.offDiag, p.1 := by
  unfold pairSums
  refine Finset.sum_image' (f := fun d : W => d) (fun p : W × W => p.1) ?_
  intro p hp
  rw [fiber_eq hS hp, sum_pair (ne_swap hp)]
  rfl

theorem sum_offDiag_fst (S : Finset W) :
    ∑ p ∈ S.offDiag, p.1 = (S.card - 1) • ∑ x ∈ S, x := by
  rw [Finset.sum_finset_product S.offDiag S (fun x => S.erase x)]
  · rw [smul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [sum_const, card_erase_of_mem hx]
  · intro p
    simp only [mem_offDiag, mem_erase]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, Ne.symm h3, h2⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3, Ne.symm h2⟩

/-- If `D + t = D` with `t ≠ 0`, then `D` splits into pairs `{d, d + t}`, so
`|D| = 2m` and `∑ D = m • t`. -/
theorem sum_of_period {D : Finset W} {t : W} (ht : t ≠ 0) (hper : IsPeriod D t) :
    ∃ m : ℕ, D.card = 2 * m ∧ ∑ d ∈ D, d = m • t := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) ht
  have hz : ∀ a : ZMod 2, a ≠ 0 → a + 1 = 0 := by decide
  have hinj : Function.Injective (fun z : W => z + t) := add_left_injective t
  have hD1 : D.filter (fun z => ¬ φ z = 0) = (D.filter (fun z => φ z = 0)).image (· + t) := by
    ext z
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hzD, hφz⟩
      refine ⟨z + t, ⟨(hper z).mp hzD, ?_⟩, ?_⟩
      · rw [map_add, hφ]; exact hz _ hφz
      · rw [add_assoc, ZModModule.add_self, add_zero]
    · rintro ⟨a, ⟨ha, hφa⟩, rfl⟩
      refine ⟨(hper a).mp ha, ?_⟩
      rw [map_add, hφa, hφ]; decide
  refine ⟨(D.filter (fun z => φ z = 0)).card, ?_, ?_⟩
  · rw [← card_filter_add_card_filter_not (s := D) (fun z => φ z = 0), hD1,
      card_image_of_injective _ hinj]
    ring
  · rw [← sum_filter_add_sum_filter_not D (fun z => φ z = 0), hD1,
      sum_image (fun x _ y _ h => hinj h), sum_add_distrib, sum_const, ← add_assoc,
      ZModModule.add_self, zero_add]

/-- The triple count through one vertex: a nonzero period equals the sum of the Sidon set
(valid for every Sidon set of even positive size). -/
theorem period_eq_sum {S : Finset W} (hS : IsSidon S) (hK : Even S.card) (hne : S.Nonempty)
    {t : W} (ht : t ≠ 0) (hper : IsPeriod (pairSums S) t) : t = ∑ x ∈ S, x := by
  classical
  have htD : t ∉ pairSums S := by
    intro h; apply zero_notMem_pairSums S; rw [hper 0, zero_add]; exact h
  have hnot : ∀ u ∈ S, ∀ v ∈ S, u + v ≠ t := by
    intro u hu v hv huv
    by_cases h : u = v
    · rw [h, ZModModule.add_self] at huv; exact ht huv.symm
    · exact htD (mem_pairSums.mpr ⟨u, hu, v, hv, h, huv⟩)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨R, hR⟩ : ∃ R : W → W → Prop, ∀ y y', R y y' ↔ x + y + y' + t ∈ S :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have hP : ∀ y ∈ S.erase x, ((S.erase x).filter (R y)).card = 2 ∧
      ∑ y' ∈ (S.erase x).filter (R y), y' = x + y + t := by
    intro y hy
    have hyS : y ∈ S := mem_of_mem_erase hy
    have hyx : y ≠ x := ne_of_mem_erase hy
    have h1 : x + y + t ∈ pairSums S :=
      (hper _).mp (mem_pairSums.mpr ⟨x, hx, y, hyS, hyx.symm, rfl⟩)
    obtain ⟨z, hz, w, hw, hzw, hsum⟩ := mem_pairSums.mp h1
    have hzx : z ≠ x := by
      intro h; rw [h] at hsum
      exact hnot y hyS w hw (by linear_combination (norm := char2) hsum)
    have hwx : w ≠ x := by
      intro h; rw [h] at hsum
      exact hnot y hyS z hz (by linear_combination (norm := char2) hsum)
    have hfil : (S.erase x).filter (R y) = {z, w} := by
      ext y'
      simp only [mem_filter, mem_insert, mem_singleton, hR, mem_erase]
      constructor
      · rintro ⟨⟨hy'x, hy'S⟩, hR'⟩
        have hne' : y' ≠ x + y + y' + t := by
          intro h
          have h0 : x + y + t = 0 := by linear_combination (norm := char2) h
          exact zero_notMem_pairSums S (h0 ▸ h1)
        rcases hS y' hy'S _ hR' z hz w hw hne' hzw
            (by linear_combination (norm := char2) hsum) with ⟨h, -⟩ | ⟨h, -⟩
        · left; exact h
        · right; exact h
      · rintro (h | h) <;> rw [h]
        · refine ⟨⟨hzx, hz⟩, ?_⟩
          have : x + y + z + t = w := by linear_combination (norm := char2) hsum
          rw [this]; exact hw
        · refine ⟨⟨hwx, hw⟩, ?_⟩
          have : x + y + w + t = z := by linear_combination (norm := char2) hsum
          rw [this]; exact hz
    rw [hfil, card_pair hzw, sum_pair hzw, hsum]
    exact ⟨rfl, rfl⟩
  have hsym : ∀ y y', R y y' ↔ R y' y := by
    intro y y'
    rw [hR, hR, show x + y + y' + t = x + y' + y + t by abel]
  have hLHS : ∑ y ∈ S.erase x, ∑ y' ∈ (S.erase x).filter (R y), y' = 0 := by
    calc ∑ y ∈ S.erase x, ∑ y' ∈ (S.erase x).filter (R y), y'
        = ∑ y ∈ S.erase x, ∑ y' ∈ S.erase x, if R y y' then y' else 0 := by
          refine sum_congr rfl fun y _ => ?_
          rw [sum_filter]
      _ = ∑ y' ∈ S.erase x, ∑ y ∈ S.erase x, if R y y' then y' else 0 := sum_comm
      _ = ∑ y' ∈ S.erase x, ((S.erase x).filter (R y')).card • y' := by
          refine sum_congr rfl fun y' _ => ?_
          rw [sum_ite, sum_const_zero, add_zero, sum_const,
            filter_congr (fun y _ => hsym y y')]
      _ = 0 := by
          refine sum_eq_zero fun y' hy' => ?_
          rw [(hP y' hy').1, two_nsmul, ZModModule.add_self]
  have hodd : Odd (S.card - 1) := by
    obtain ⟨r, hr⟩ := hK
    have : 0 < S.card := card_pos.mpr ⟨x, hx⟩
    exact ⟨r - 1, by omega⟩
  have hRHS : ∑ y ∈ S.erase x, ∑ y' ∈ (S.erase x).filter (R y), y' = t + ∑ y ∈ S, y := by
    rw [sum_congr rfl fun y hy => (hP y hy).2, sum_add_distrib, sum_add_distrib, sum_const,
      sum_const, card_erase_of_mem hx, nsmul_of_odd hodd, nsmul_of_odd hodd,
      ← add_sum_erase S (fun y => y) hx]
    abel
  rw [hLHS] at hRHS
  exact eq_of_add_eq_zero hRHS.symm

/-- Summing all pair sums: if `8 ∣ |S|` and `D` has a nonzero period, then `∑ S = 0`. -/
theorem sum_eq_zero_of_period {S : Finset W} (hS : IsSidon S) (hK : 8 ∣ S.card)
    (hne : S.Nonempty) {t : W} (ht : t ≠ 0) (hper : IsPeriod (pairSums S) t) :
    ∑ x ∈ S, x = 0 := by
  obtain ⟨m, hm, hsum⟩ := sum_of_period ht hper
  have hc := two_mul_card_pairSums hS
  rw [sum_pairSums hS, sum_offDiag_fst] at hsum
  obtain ⟨j, hj⟩ := hK
  have hpos : 0 < S.card := card_pos.mpr hne
  have hmeven : Even m := by
    refine ⟨j * (8 * j - 1), ?_⟩
    rw [hm, hj] at hc
    have h4 : 4 * m = 4 * (j * (8 * j - 1) + j * (8 * j - 1)) := by linarith
    omega
  have hodd : Odd (S.card - 1) := ⟨4 * j - 1, by omega⟩
  rw [nsmul_of_even hmeven, nsmul_of_odd hodd] at hsum
  exact hsum

/-- **Key lemma.** In any vector space over `ZMod 2`, if `S` is a Sidon set whose size is a
positive multiple of eight, then its set of pair sums has no nonzero translation period. -/
theorem sidon_pairSums_no_period {S : Finset W} (hS : IsSidon S) (hK : 8 ∣ S.card)
    (hne : S.Nonempty) {t : W} (ht : t ≠ 0) : ¬ IsPeriod (pairSums S) t := by
  intro hper
  have hev : Even S.card := by
    obtain ⟨j, hj⟩ := hK; exact ⟨4 * j, by omega⟩
  exact ht ((period_eq_sum hS hev hne ht hper).trans (sum_eq_zero_of_period hS hK hne ht hper))

theorem period_of_card_one {D : Finset W} (hD : D.card = 1) {t : W} (hper : IsPeriod D t) :
    t = 0 := by
  obtain ⟨d, hd⟩ := card_eq_one.mp hD
  have h := (hper d).mp (hd ▸ mem_singleton_self d)
  rw [hd, mem_singleton] at h
  exact add_left_cancel (h.trans (add_zero d).symm)

/-- Four points of a Sidon set: complementary pairs. -/
theorem decomp_four {S : Finset W} (h4 : S.card = 4) {x y : W} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x ≠ y) : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ u ≠ x ∧ v ≠ x ∧
      ∑ z ∈ S, z = x + y + (u + v) := by
  have hy' : y ∈ S.erase x := mem_erase.mpr ⟨hxy.symm, hy⟩
  have hc : ((S.erase x).erase y).card = 2 := by
    rw [card_erase_of_mem hy', card_erase_of_mem hx, h4]
  obtain ⟨u, v, huv, hT⟩ := card_eq_two.mp hc
  have hu : u ∈ (S.erase x).erase y := hT ▸ mem_insert_self u {v}
  have hv : v ∈ (S.erase x).erase y := hT ▸ mem_insert_of_mem (mem_singleton_self v)
  refine ⟨u, mem_of_mem_erase (mem_of_mem_erase hu), v, mem_of_mem_erase (mem_of_mem_erase hv),
    huv, ne_of_mem_erase (mem_of_mem_erase hu), ne_of_mem_erase (mem_of_mem_erase hv), ?_⟩
  rw [← add_sum_erase S (fun z => z) hx, ← add_sum_erase (S.erase x) (fun z => z) hy', hT,
    sum_pair huv, add_assoc]

/-- For a Sidon set of size four, its vector sum is a nonzero period of the pair sums. -/
theorem card_four_period {S : Finset W} (hS : IsSidon S) (h4 : S.card = 4) :
    (∑ x ∈ S, x) ≠ 0 ∧ IsPeriod (pairSums S) (∑ x ∈ S, x) := by
  have hfwd : ∀ z ∈ pairSums S, z + ∑ x ∈ S, x ∈ pairSums S := by
    intro z hz
    obtain ⟨x, hx, y, hy, hxy, rfl⟩ := mem_pairSums.mp hz
    obtain ⟨u, hu, v, hv, huv, -, -, hs⟩ := decomp_four h4 hx hy hxy
    rw [hs, ← add_assoc, ZModModule.add_self, zero_add]
    exact mem_pairSums.mpr ⟨u, hu, v, hv, huv, rfl⟩
  refine ⟨?_, fun z => ⟨hfwd z, fun h => ?_⟩⟩
  · have hne : S.Nonempty := by rw [← card_pos, h4]; norm_num
    obtain ⟨x, hx⟩ := hne
    have hc : (S.erase x).card = 3 := by rw [card_erase_of_mem hx, h4]
    obtain ⟨y, hy⟩ : (S.erase x).Nonempty := by rw [← card_pos, hc]; norm_num
    obtain ⟨u, hu, v, hv, huv, hux, hvx, hs⟩ :=
      decomp_four h4 hx (mem_of_mem_erase hy) (ne_of_mem_erase hy).symm
    intro h0
    rw [h0] at hs
    rcases hS x hx y (mem_of_mem_erase hy) u hu v hv (ne_of_mem_erase hy).symm huv
        (by linear_combination (norm := char2) hs) with ⟨h, -⟩ | ⟨h, -⟩
    · exact hux h.symm
    · exact hvx h.symm
  · have := hfwd _ h
    rwa [add_assoc, ZModModule.add_self, add_zero] at this

end Sidon

section APN

/-- The vector space `𝔽₂ⁿ`. -/
abbrev V (n : ℕ) := Fin n → ZMod 2

/-- `F` is almost perfect nonlinear: for `a ≠ 0` each equation `F (x + a) + F x = b` has at
most two solutions. -/
def IsAPN {n : ℕ} (F : V n → V n) : Prop :=
  ∀ a : V n, a ≠ 0 → ∀ b : V n, (univ.filter (fun x => F (x + a) + F x = b)).card ≤ 2

/-- Carlet's Boolean function `γ_F(a, b)`: `1` iff `a ≠ 0` and `b = F (x + a) + F x` for
some `x`. -/
def gamma {n : ℕ} (F : V n → V n) (z : V n × V n) : ZMod 2 :=
  if z.1 ≠ 0 ∧ ∃ x, F (x + z.1) + F x = z.2 then 1 else 0

/-- A linear structure of a Boolean function `f`: a nonzero shift `t` whose derivative
`z ↦ f (z + t) + f z` is constant (`0` or `1`). -/
def IsLinearStructure {W : Type*} [Add W] [Zero W] (f : W → ZMod 2) (t : W) : Prop :=
  t ≠ 0 ∧ ∃ c : ZMod 2, ∀ z, f (z + t) + f z = c

/-- The graph `{(x, F x)}` of `F`. -/
def graph {n : ℕ} (F : V n → V n) : Finset (V n × V n) :=
  univ.image (fun x => (x, F x))

theorem card_graph {n : ℕ} (F : V n → V n) : (graph F).card = 2 ^ n := by
  unfold graph
  rw [card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1), card_univ]
  simp

theorem graph_nonempty {n : ℕ} (F : V n → V n) : (graph F).Nonempty :=
  univ_nonempty.image _

/-- The graph of an APN map is a Sidon set. -/
theorem graph_isSidon {n : ℕ} {F : V n → V n} (hF : IsAPN F) : IsSidon (graph F) := by
  intro p hp q hq r hr u hu hpq hru hsum
  obtain ⟨a, -, rfl⟩ := mem_image.mp hp
  obtain ⟨b, -, rfl⟩ := mem_image.mp hq
  obtain ⟨c, -, rfl⟩ := mem_image.mp hr
  obtain ⟨d, -, rfl⟩ := mem_image.mp hu
  simp only [Prod.mk_add_mk, Prod.mk.injEq] at hsum
  obtain ⟨h1, h2⟩ := hsum
  have hab : a ≠ b := fun h => hpq (by rw [h])
  have he : a + b ≠ 0 := fun h => hab (eq_of_add_eq_zero h)
  have hsol := hF (a + b) he (F a + F b)
  have ha : a ∈ univ.filter (fun x => F (x + (a + b)) + F x = F a + F b) := by
    rw [mem_filter, show a + (a + b) = b by linear_combination (norm := char2)]
    exact ⟨mem_univ _, add_comm _ _⟩
  have hb : b ∈ univ.filter (fun x => F (x + (a + b)) + F x = F a + F b) := by
    rw [mem_filter, show b + (a + b) = a by linear_combination (norm := char2)]
    exact ⟨mem_univ _, rfl⟩
  have hc : c ∈ univ.filter (fun x => F (x + (a + b)) + F x = F a + F b) := by
    rw [mem_filter, show c + (a + b) = d by linear_combination (norm := char2) h1, h2]
    exact ⟨mem_univ _, add_comm _ _⟩
  by_cases hca : c = a
  · left
    have hdb : d = b := by linear_combination (norm := char2) h1 + hca
    rw [hca, hdb]; exact ⟨rfl, rfl⟩
  by_cases hcb : c = b
  · right
    have hda : d = a := by linear_combination (norm := char2) h1 + hcb
    rw [hcb, hda]; exact ⟨rfl, rfl⟩
  exfalso
  have h3 : ({c, a, b} : Finset (V n)).card = 3 := card_eq_three.mpr ⟨c, a, b, hca, hcb, hab, rfl⟩
  have hle := card_le_card (s := ({c, a, b} : Finset (V n)))
    (t := univ.filter (fun x => F (x + (a + b)) + F x = F a + F b)) (by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with h | h | h <;> rw [h] <;> assumption)
  omega

/-- `γ_F` is the indicator of the pair-sum set of the graph (no APN hypothesis needed). -/
theorem mem_pairSums_graph {n : ℕ} (F : V n → V n) (z : V n × V n) :
    z ∈ pairSums (graph F) ↔ z.1 ≠ 0 ∧ ∃ x, F (x + z.1) + F x = z.2 := by
  rw [mem_pairSums]
  constructor
  · rintro ⟨p, hp, q, hq, hpq, rfl⟩
    obtain ⟨a, -, rfl⟩ := mem_image.mp hp
    obtain ⟨b, -, rfl⟩ := mem_image.mp hq
    have hab : a ≠ b := fun h => hpq (by rw [h])
    refine ⟨fun h => hab (eq_of_add_eq_zero h), b, ?_⟩
    simp only [Prod.mk_add_mk]
    rw [show b + (a + b) = a by linear_combination (norm := char2)]
  · rintro ⟨hz, x, hx⟩
    refine ⟨(x + z.1, F (x + z.1)), mem_image_of_mem _ (mem_univ _), (x, F x),
      mem_image_of_mem _ (mem_univ _), ?_, ?_⟩
    · intro h
      apply hz
      have := congrArg Prod.fst h
      simpa using this
    · refine Prod.ext ?_ ?_
      · show x + z.1 + x = z.1
        linear_combination (norm := char2)
      · exact hx

theorem gamma_eq {n : ℕ} (F : V n → V n) (z : V n × V n) :
    gamma F z = if z ∈ pairSums (graph F) then 1 else 0 := by
  unfold gamma
  by_cases h : z ∈ pairSums (graph F)
  · rw [ite_eq_left h, ite_eq_left ((mem_pairSums_graph F z).mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((mem_pairSums_graph F z).mpr h'))]

/-- No shift complements `γ_F` (for any map `F`). -/
theorem not_complement {n : ℕ} (F : V n → V n) (t : V n × V n) :
    ¬ ∀ z, gamma F (z + t) + gamma F z = 1 := by
  intro h
  have hg0 : ∀ v : V n, gamma F (0, v) = 0 := by
    intro v; unfold gamma; simp
  have h0 := h 0
  rw [zero_add, show gamma F 0 = 0 from hg0 0, add_zero] at h0
  have ht : t.1 ≠ 0 ∧ ∃ x, F (x + t.1) + F x = t.2 := by
    unfold gamma at h0
    by_contra hc
    rw [ite_eq_right hc] at h0
    exact absurd h0 (by decide)
  have hsurj : Function.Surjective (fun x => F (x + t.1) + F x) := by
    intro v
    have hv := h (0, v + t.2)
    rw [hg0, add_zero] at hv
    unfold gamma at hv
    by_contra hc
    rw [ite_eq_right] at hv
    · exact absurd hv (by decide)
    rintro ⟨-, x, hx⟩
    apply hc
    refine ⟨x, ?_⟩
    simp only [Prod.fst_add, Prod.snd_add, zero_add] at hx
    show F (x + t.1) + F x = v
    rw [hx]
    linear_combination (norm := char2)
  have hinj := Finite.injective_iff_surjective.mpr hsurj
  apply ht.1
  apply @hinj t.1 0
  show F (t.1 + t.1) + F t.1 = F (0 + t.1) + F 0
  rw [ZModModule.add_self, zero_add, add_comm]

/-- Linear structures of `γ_F` are exactly the nonzero translation periods of the pair-sum
set of the graph. -/
theorem isLinearStructure_gamma_iff {n : ℕ} (F : V n → V n) (t : V n × V n) :
    IsLinearStructure (gamma F) t ↔ t ≠ 0 ∧ IsPeriod (pairSums (graph F)) t := by
  constructor
  · rintro ⟨ht, c, hc⟩
    refine ⟨ht, ?_⟩
    have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases h01 c with rfl | rfl
    · intro z
      have := hc z
      rw [gamma_eq, gamma_eq] at this
      by_cases h1 : z ∈ pairSums (graph F) <;> by_cases h2 : z + t ∈ pairSums (graph F) <;>
        simp only [h1, h2, ite_true, ite_false] at this <;> tauto
    · exact absurd hc (not_complement F t)
  · rintro ⟨ht, hper⟩
    refine ⟨ht, 0, fun z => ?_⟩
    rw [gamma_eq, gamma_eq]
    by_cases h1 : z ∈ pairSums (graph F)
    · rw [ite_eq_left h1, ite_eq_left ((hper z).mp h1)]; decide
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 ((hper z).mpr h))]; decide

/-- For `n ≥ 3`, `γ_F` of an APN map has no linear structure. -/
theorem no_linearStructure_of_three_le {n : ℕ} (hn : 3 ≤ n) {F : V n → V n} (hF : IsAPN F)
    (t : V n × V n) : ¬ IsLinearStructure (gamma F) t := by
  rw [isLinearStructure_gamma_iff]
  rintro ⟨ht, hper⟩
  refine sidon_pairSums_no_period (graph_isSidon hF) ?_ (graph_nonempty F) ht hper
  rw [card_graph]
  exact (pow_dvd_pow 2 hn : 2 ^ 3 ∣ 2 ^ n)

/-- For `n ≠ 2`, `γ_F` of an APN map has no linear structure. -/
theorem no_linearStructure_of_ne_two {n : ℕ} (hn : n ≠ 2) {F : V n → V n} (hF : IsAPN F)
    (t : V n × V n) : ¬ IsLinearStructure (gamma F) t := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ 3 ≤ n) with h | h | h
  · subst h
    rw [isLinearStructure_gamma_iff]
    rintro ⟨ht, -⟩
    exact ht (Subsingleton.elim _ _)
  · subst h
    rw [isLinearStructure_gamma_iff]
    rintro ⟨ht, hper⟩
    have hc := two_mul_card_pairSums (graph_isSidon hF)
    rw [card_graph] at hc
    exact ht (period_of_card_one (by omega) hper)
  · exact no_linearStructure_of_three_le h hF t

/-- For `n = 2`, `γ_F` of an APN map has exactly one linear structure. -/
theorem existsUnique_linearStructure_two {F : V 2 → V 2} (hF : IsAPN F) :
    ∃! t, IsLinearStructure (gamma F) t := by
  have hS := graph_isSidon hF
  have h4 : (graph F).card = 4 := by rw [card_graph]; norm_num
  obtain ⟨hne, hper⟩ := card_four_period hS h4
  refine ⟨∑ x ∈ graph F, x, (isLinearStructure_gamma_iff F _).mpr ⟨hne, hper⟩, ?_⟩
  intro t htl
  obtain ⟨ht, hpert⟩ := (isLinearStructure_gamma_iff F t).mp htl
  exact period_eq_sum hS (by rw [h4]; decide) (graph_nonempty F) ht hpert

/-- **Theorem 1 (Carlet's Open problem 1).** For an APN map `F : 𝔽₂ⁿ → 𝔽₂ⁿ`, the Boolean
function `γ_F` has a linear structure if and only if `n = 2`, and in that case it has exactly
one. -/
theorem carlet_open_problem_1 {n : ℕ} (F : V n → V n) (hF : IsAPN F) :
    ((∃ t, IsLinearStructure (gamma F) t) ↔ n = 2) ∧
      (n = 2 → ∃! t, IsLinearStructure (gamma F) t) := by
  have h2 : n = 2 → ∃! t, IsLinearStructure (gamma F) t := by
    intro h; subst h; exact existsUnique_linearStructure_two hF
  refine ⟨⟨fun ⟨t, ht⟩ => ?_, fun h => (h2 h).exists⟩, h2⟩
  by_contra hn
  exact no_linearStructure_of_ne_two hn hF t ht

end APN

end CarletAPNLinearStructures

#print axioms CarletAPNLinearStructures.sidon_pairSums_no_period
#print axioms CarletAPNLinearStructures.carlet_open_problem_1

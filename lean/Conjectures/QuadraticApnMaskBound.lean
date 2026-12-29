import Conjectures.QuadraticApnMaskBound.Kernel
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Non-bent components of quadratic APN maps (partial formalization)

Source: `results/quadratic-apn-mask-bound/PROOF.md` and `MATRICES.md`.

For a quadratic APN map `F : V → Y` between binary spaces of dimension `2m`, `N_F` is the set of
nonzero masks `b ∈ Y^∨` with `b ∘ F` not bent.  The written theorem is `|N_F| ≥ 2^(-21) m 2^m`
for `m ≥ 2`; it is recorded here as the proposition `MainTheoremStatement`, and the Section 5
variant `|N_F| ≥ c' 2^m m / log(2m)` as `ElementaryVariantStatement`.  Neither is proved in this
module.

Proved here (Section 1 of `PROOF.md` apart from the reduction to (2), without hypotheses):

* `nonBent_eq`: `N_F = E ∖ {0}`, via the Walsh square formula `walsh_sq` and `isBent_iff`;
* `existsUnique_rad`, `rad_disjoint`, `sum_rad_card`: equation (1);
* `degLE_maskSet_indicator`: `1_E` has degree at most `m` (Pfaffian argument), and with the
  minimum weight bound `min_weight`, `card_maskSet_ge`: `|E| ≥ 2^m`;
* `rad_card_add_two_le`: `2^{d_b} + 2 ≤ |E|` for every nonzero mask in `E` (so `d_b ≤ m + log C`);
* `card_S_bound`: the set `S` of masks with `2^{d_b} ≥ M/(4C)` satisfies `|S| ≥ M/(2C)`;
* `card_nonBent_ge`: the unconditional bound `|N_F| ≥ 2^m - 1`.

Proved from `MATRICES.md` (in `QuadraticApnMaskBound.Kernel`): equation (1),
`finrank_ker_add_le` and its APN form `card_rad_add_mul_le`
(`|K_{b+c}| |K_b| |K_c| ≤ |V|` for distinct nonzero masks).

Not formalized: the reduction to (2) in Section 1, Section 2 (the additive energy estimate (3)), Section 3 (which uses the
Balog–Szemerédi–Gowers theorem of Reiher–Schoen and the theorem of Gowers–Green–Manners–Tao),
Section 4 (explicit constant, using Lampert's theorem), the matrix lemma of `MATRICES.md`
(Sections 1–4 apart from equation (1)) and the two facts of its Section 5.
-/

set_option linter.unusedSectionVars false

namespace QuadraticApnMaskBound

open Finset Classical

/-- In a binary group, `a + b = c + d` implies `a + c = b + d`. -/
lemma add_swap_char2 {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] {a b c d : G}
    (h : a + b = c + d) : a + c = b + d := by
  calc a + c = (a + b) + (b + c) := by
        rw [show (a + b) + (b + c) = a + (b + b) + c by abel, ZModModule.add_self, add_zero]
    _ = (c + d) + (b + c) := by rw [h]
    _ = b + d := by
        rw [show (c + d) + (b + c) = (c + c) + b + d by abel, ZModModule.add_self, zero_add]

/-- `0 ∈ E` as soon as `V` has a nonzero vector. -/
lemma zero_mem_maskSet {V Y : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup Y]
    [Module (ZMod 2) Y] [Fintype V] [Fintype Y] {F : V → Y} (h : 2 ≤ Fintype.card V) :
    (0 : Module.Dual (ZMod 2) Y) ∈ maskSet F := by
  simp only [maskSet, mem_filter, mem_univ, true_and]
  intro h0
  have hall : ∀ x : V, x ∈ rad F (0 : Module.Dual (ZMod 2) Y) :=
    fun x => mem_rad.2 fun z => by simp [form]
  have : (univ : Finset V) = {0} := by
    ext x; simp only [mem_univ, true_iff]; rw [← h0]; exact hall x
  have h1 := congrArg Finset.card this
  rw [card_univ, card_singleton] at h1
  omega

section Section1

variable {V Y : Type} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup Y] [Module (ZMod 2) Y]
  [Fintype V] [Fintype Y] {F : V → Y} (hq : IsQuadratic F) (hapn : IsAPN F)
include hq hapn

/-- Disjoint radicals: `|K_b| |K_{b'}| ≤ |V|` for distinct nonzero masks. -/
lemma card_rad_mul_le (hVY : Fintype.card V = Fintype.card Y) {b b' : Module.Dual (ZMod 2) Y}
    (hb : b ≠ 0) (hb' : b' ≠ 0) (hne : b ≠ b') :
    (rad F b).card * (rad F b').card ≤ Fintype.card V := by
  rw [← Finset.card_product, ← card_univ]
  refine Finset.card_le_card_of_injOn (fun p => p.1 + p.2) (fun _ _ => mem_univ _) ?_
  rintro ⟨x, y⟩ hp ⟨x', y'⟩ hq'
  simp only [coe_product, Set.mem_prod, mem_coe] at hp hq'
  intro h
  simp only at h
  have h1 := add_swap_char2 h
  have hx : x + x' ∈ rad F b := add_mem_rad hq hp.1 hq'.1
  have hy : y + y' ∈ rad F b' := add_mem_rad hq hp.2 hq'.2
  rw [h1] at hx
  have h0 := rad_disjoint hq hapn hVY hb hb' hne hx hy
  have e1 : x = x' := by
    have := add_swap_char2 (show x + x' = 0 + 0 by rw [h1, h0, add_zero])
    simpa using this
  have e2 : y = y' := by
    have := add_swap_char2 (show y + y' = 0 + 0 by rw [h0, add_zero])
    simpa using this
  rw [e1, e2]

/-- Section 1: every nonzero mask of `E` has `2^{d_b} + 2 ≤ |E|`; in particular
`d_b ≤ m + log₂ C`. -/
theorem rad_card_add_two_le {m : ℕ} (hm : 2 ≤ m) (hV : Module.finrank (ZMod 2) V = 2 * m)
    (hY : Module.finrank (ZMod 2) Y = 2 * m) {b : Module.Dual (ZMod 2) Y}
    (hb : b ∈ (maskSet F).erase 0) : (rad F b).card + 2 ≤ (maskSet F).card := by
  have hcardV : Fintype.card V = 2 ^ (2 * m) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hV]
  have hcardY : Fintype.card Y = 2 ^ (2 * m) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hY]
  have hVY : Fintype.card V = Fintype.card Y := by rw [hcardV, hcardY]
  have hE := card_maskSet_ge hq (by omega) hV hY
  have hm4 : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hb0 : b ≠ 0 := (mem_erase.1 hb).1
  have hbE : b ∈ maskSet F := (mem_erase.1 hb).2
  have hsum := sum_rad_card hq hapn hVY
  rw [← Finset.add_sum_erase _ _ hb] at hsum
  set T := ((maskSet F).erase 0).erase b with hT
  set k := (rad F b).card with hk
  set N := Fintype.card V with hN
  have hk1 : 1 ≤ k := Finset.card_pos.2 ⟨0, zero_mem_rad hq b⟩
  have hkN : k ≤ N := Finset.card_le_univ _
  -- each other mask contributes `|K_{b'}| - 1 ≥ 1` and `k * |K_{b'}| ≤ N`
  have hterm : ∀ b' ∈ T, 1 ≤ (rad F b').card - 1 ∧ k * ((rad F b').card - 1) ≤ N - k := by
    intro b' hb'
    simp only [hT, mem_erase, maskSet, mem_filter, mem_univ, true_and] at hb'
    obtain ⟨hne, hb'0, hrad⟩ := hb'
    have h2 : 2 ≤ (rad F b').card := by
      obtain ⟨x, hx, hx0⟩ : ∃ x ∈ rad F b', x ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hrad (Finset.eq_singleton_iff_unique_mem.2 ⟨zero_mem_rad hq b', hcon⟩)
      have : ({0, x} : Finset V) ⊆ rad F b' := by
        intro y hy
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact zero_mem_rad hq b'
        · exact hx
      have h3 := Finset.card_le_card this
      rwa [Finset.card_pair (Ne.symm hx0)] at h3
    have hmul := card_rad_mul_le hq hapn hVY hb0 hb'0 (Ne.symm hne)
    refine ⟨by omega, ?_⟩
    rw [Nat.mul_sub, mul_one]
    exact Nat.sub_le_sub_right hmul k
  have hsumT : ∑ b' ∈ T, ((rad F b').card - 1) = N - k := by omega
  have hTcard : (maskSet F).card = T.card + 2 := by
    have h1 := Finset.card_erase_of_mem hb
    have h2 := Finset.card_erase_of_mem (zero_mem_maskSet (F := F) (by
      rw [← hN, hcardV]
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)))
    have hpos : 1 ≤ ((maskSet F).erase 0).card := Finset.card_pos.2 ⟨b, hb⟩
    rw [hT, h1]
    omega
  by_cases hkN' : k = N
  · -- then `T` is empty, so `|E| = 2`, contradicting `|E| ≥ 4`
    have hT0 : T = ∅ := by
      by_contra hne
      obtain ⟨b', hb'⟩ := Finset.nonempty_iff_ne_empty.2 hne
      have := Finset.single_le_sum (f := fun b' => (rad F b').card - 1)
        (fun _ _ => Nat.zero_le _) hb'
      have h1 := (hterm b' hb').1
      omega
    rw [hT0, card_empty] at hTcard
    omega
  · have hlt : 0 < N - k := by omega
    have hmul : k * (N - k) ≤ T.card * (N - k) := by
      calc k * (N - k) = k * ∑ b' ∈ T, ((rad F b').card - 1) := by rw [hsumT]
        _ = ∑ b' ∈ T, k * ((rad F b').card - 1) := by rw [Finset.mul_sum]
        _ ≤ ∑ _b' ∈ T, (N - k) := Finset.sum_le_sum fun b' hb' => (hterm b' hb').2
        _ = T.card * (N - k) := by rw [Finset.sum_const, smul_eq_mul]
    have := Nat.le_of_mul_le_mul_right hmul hlt
    omega

/-- Section 1: the masks `S = {b ∈ E ∖ 0 : 2^{d_b} ≥ M/(4C)}` (with `M = 2^m`, `C = |E|/M`,
i.e. `4 |E| 2^{d_b} ≥ M^2`) satisfy `|S| ≥ M/(2C)`, i.e. `2 |S| |E| ≥ M^2`. -/
theorem card_S_bound {m : ℕ} (hm : 2 ≤ m) (hV : Module.finrank (ZMod 2) V = 2 * m)
    (hY : Module.finrank (ZMod 2) Y = 2 * m) :
    (2 ^ m) ^ 2 ≤ 2 * (((maskSet F).erase 0).filter
      fun b => (2 ^ m) ^ 2 ≤ 4 * (maskSet F).card * (rad F b).card).card * (maskSet F).card := by
  have hcardV : Fintype.card V = 2 ^ (2 * m) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hV]
  have hcardY : Fintype.card Y = 2 ^ (2 * m) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hY]
  have hVY : Fintype.card V = Fintype.card Y := by rw [hcardV, hcardY]
  have hNM : Fintype.card V = (2 ^ m) ^ 2 := by rw [hcardV, ← pow_mul, mul_comm]
  have hm4 : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  set E := maskSet F with hEdef
  set M := 2 ^ m with hM
  set P := fun b : Module.Dual (ZMod 2) Y => M ^ 2 ≤ 4 * E.card * (rad F b).card with hP
  set S := (E.erase 0).filter P with hS
  have hsum := sum_rad_card hq hapn hVY
  rw [← hEdef, ← Finset.sum_filter_add_sum_filter_not (E.erase 0) P, ← hS] at hsum
  have hEpos : 0 < E.card := lt_of_lt_of_le (by positivity) (card_maskSet_ge hq (by omega) hV hY)
  -- the masks outside `S` contribute at most `M^2 / 4`
  have hnot : 4 * ∑ b ∈ (E.erase 0).filter (fun b => ¬ P b), ((rad F b).card - 1) ≤ M ^ 2 := by
    have h1 : ∀ b ∈ (E.erase 0).filter (fun b => ¬ P b),
        4 * E.card * ((rad F b).card - 1) ≤ M ^ 2 := by
      intro b hb
      simp only [hP, mem_filter, not_le] at hb
      have := hb.2
      calc 4 * E.card * ((rad F b).card - 1) ≤ 4 * E.card * (rad F b).card :=
            Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ ≤ M ^ 2 := this.le
    have h2 : E.card * (4 * ∑ b ∈ (E.erase 0).filter (fun b => ¬ P b), ((rad F b).card - 1))
        ≤ E.card * M ^ 2 := by
      calc E.card * (4 * ∑ b ∈ (E.erase 0).filter (fun b => ¬ P b), ((rad F b).card - 1))
          = ∑ b ∈ (E.erase 0).filter (fun b => ¬ P b), 4 * E.card * ((rad F b).card - 1) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
        _ ≤ ∑ _b ∈ (E.erase 0).filter (fun b => ¬ P b), M ^ 2 := Finset.sum_le_sum h1
        _ = ((E.erase 0).filter (fun b => ¬ P b)).card * M ^ 2 := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ E.card * M ^ 2 := by
            refine Nat.mul_le_mul_right _ ?_
            exact (Finset.card_le_card (Finset.filter_subset _ _)).trans
              (Finset.card_le_card (Finset.erase_subset _ _))
    exact Nat.le_of_mul_le_mul_left h2 hEpos
  -- the masks in `S` contribute at most `|S| |E|`
  have hin : ∑ b ∈ S, ((rad F b).card - 1) ≤ S.card * E.card := by
    calc ∑ b ∈ S, ((rad F b).card - 1) ≤ ∑ _b ∈ S, E.card := by
          refine Finset.sum_le_sum fun b hb => ?_
          have := rad_card_add_two_le hq hapn hm hV hY (Finset.mem_of_mem_filter b hb)
          rw [← hEdef] at this
          omega
      _ = S.card * E.card := by rw [Finset.sum_const, smul_eq_mul]
  have hM2 : 16 ≤ M ^ 2 := by nlinarith
  rw [hNM] at hsum
  rw [mul_assoc]
  have key : ∀ Q s1 s2 X : ℕ, 16 ≤ Q → 4 * s2 ≤ Q → s1 + s2 = Q - 1 → s1 ≤ X → Q ≤ 2 * X := by
    intros; omega
  exact key _ _ _ _ hM2 hnot hsum hin

omit hapn in
/-- The unconditional bound `|N_F| ≥ 2^m - 1` that follows from Section 1 (the degree bound);
it holds for every quadratic map, APN or not. -/
theorem card_nonBent_ge {m : ℕ} (hm : 1 ≤ m) (hV : Module.finrank (ZMod 2) V = 2 * m)
    (hY : Module.finrank (ZMod 2) Y = 2 * m) : 2 ^ m - 1 ≤ (nonBent m F).card := by
  have hcardV : Fintype.card V = 2 ^ (2 * m) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hV]
  rw [nonBent_eq hq m hcardV]
  have := card_maskSet_ge hq hm hV hY
  have h := Finset.pred_card_le_card_erase (s := maskSet F) (a := 0)
  omega

end Section1

/-- The theorem of `PROOF.md`: with `c = 2^(-21)`, for every `m ≥ 2` and every quadratic APN map
`F : V → Y` between binary spaces of dimension `2m`, `|N_F| ≥ c · m · 2^m`.  Not proved here. -/
def MainTheoremStatement : Prop :=
  ∀ (m : ℕ), 2 ≤ m →
    ∀ (V Y : Type) [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
      [AddCommGroup Y] [Module (ZMod 2) Y] [Fintype Y],
      Module.finrank (ZMod 2) V = 2 * m → Module.finrank (ZMod 2) Y = 2 * m →
      ∀ F : V → Y, IsQuadratic F → IsAPN F →
        (2 : ℝ) ^ (-21 : ℤ) * m * 2 ^ m ≤ (nonBent m F).card

/-- The weaker bound of `MATRICES.md`, Section 5: some absolute `c' > 0` gives
`|N_F| ≥ c' · 2^m · m / log(2m)` for every `m ≥ 2`.  Not proved here. -/
def ElementaryVariantStatement : Prop :=
  ∃ c' : ℝ, 0 < c' ∧ ∀ (m : ℕ), 2 ≤ m →
    ∀ (V Y : Type) [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
      [AddCommGroup Y] [Module (ZMod 2) Y] [Fintype Y],
      Module.finrank (ZMod 2) V = 2 * m → Module.finrank (ZMod 2) Y = 2 * m →
      ∀ F : V → Y, IsQuadratic F → IsAPN F →
        c' * 2 ^ m * m / Real.logb 2 (2 * m) ≤ (nonBent m F).card

end QuadraticApnMaskBound


import Conjectures.CarletAPNLinearStructures

/-! # Theorems 2 and 3 for Carlet's differential-support problem

This file continues `Conjectures.CarletAPNLinearStructures` and formalizes Theorems 2 and 3 of
`results/carlet-apn-linear-structures/PROOF.md`, with their equality cases.

**Theorem 3.** For a map `F` on `𝔽₂ⁿ` and a shift `t` of `𝔽₂ⁿ × 𝔽₂ⁿ` write
`L(t) = #{z : γ_F (z + t) ≠ γ_F z}` (`changeCount F t`).

* `theorem3`: if `n ≥ 3`, `F` is APN and `t ≠ 0`, then `L(t) ≥ 4·2ⁿ`. The proof combines
  `theorem3_odd` (odd `n`), `theorem3_even_of_sum_eq_zero` (even `n`, `∑ₓ F x = 0`),
  `theorem3_vertical` and `theorem3_nonvertical` (even `n ≥ 4`, nonzero graph sum; the latter
  uses Walsh transforms).
* `theorem3_vertical_six`: for even `n` with `∑ₓ F x = 0`, vertical shifts change `≥ 6·2ⁿ`.
* `theorem3_cube_sharp`: the cube map of `𝔽₈` is APN, every nonzero shift changes at least
  `32 = 4·8` entries, and every nonzero vertical shift changes exactly `32`.

**Theorem 2.** `theorem2`: for `n = 2m ≥ 4` and `F` APN, the nonzero masks with non-bent
components lie in no affine hyperplane, number at least `2^m - 1 + m`, so at most
`2ⁿ - 2^m - m` nonzero masks give bent components, and no affine hyperplane consists of bent
masks. `theorem2_cube_sharp`: the cube map of `𝔽₁₆` attains the bound (ten bent masks).
-/

set_option linter.unusedSectionVars false

namespace CarletAPNLinearStructures

open Finset

section SidonBounds

variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [DecidableEq W]

/-- In a Sidon set, `a + b + v` (with `a ≠ b` and `v` in the set) lies in the set exactly
when `v ∈ {a, b}`. -/
theorem sidon_add_add_mem {S : Finset W} (hS : IsSidon S) {a b v : W} (ha : a ∈ S)
    (hb : b ∈ S) (hab : a ≠ b) (hv : v ∈ S) : a + b + v ∈ S ↔ v = a ∨ v = b := by
  constructor
  · intro h
    have hne : v ≠ a + b + v := by
      intro h'
      apply hab
      apply eq_of_add_eq_zero
      linear_combination (norm := char2) h'
    rcases hS v hv (a + b + v) h a ha b hb hne hab
        (by linear_combination (norm := char2)) with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h1
    · exact Or.inr h1
  · rintro (h | h)
    · rw [h, show a + b + a = b by linear_combination (norm := char2)]; exact hb
    · rw [h, show a + b + b = a by linear_combination (norm := char2)]; exact ha

/-- Uncovered neighbours of `x` for the shift `t`: the `y ≠ x` with `x + y + t ∉ D`. -/
def unc (S : Finset W) (t x : W) : Finset W :=
  (S.erase x).filter (fun y => x + y + t ∉ pairSums S)

/-- Exceptional covered neighbours: `x + y + t ∈ D` and `y + t ∈ S`. -/
def exc (S : Finset W) (t x : W) : Finset W :=
  (S.erase x).filter (fun y => x + y + t ∈ pairSums S ∧ y + t ∈ S)

/-- Generic covered neighbours: `x + y + t ∈ D` and `y + t ∉ S`. -/
def gen (S : Finset W) (t x : W) : Finset W :=
  (S.erase x).filter (fun y => x + y + t ∈ pairSums S ∧ y + t ∉ S)

/-- The triple of `y` through `x`: the `u ≠ x` with `u = y` or `x + y + u + t ∈ S`. -/
def tri (S : Finset W) (t x y : W) : Finset W :=
  (S.erase x).filter (fun u => u = y ∨ x + y + u + t ∈ S)

theorem tri_eq_of_quad {S : Finset W} (hS : IsSidon S) {t x y z w : W}
    (hy : y ∈ S.erase x) (hz : z ∈ S.erase x) (hw : w ∈ S.erase x) (hzw : z ≠ w)
    (hsum : x + y + z + w = t) : tri S t x y = {y, z, w} := by
  ext u
  simp only [tri, mem_filter, mem_insert, mem_singleton]
  have key : x + y + u + t = z + w + u := by
    rw [← hsum]; linear_combination (norm := char2)
  rw [key]
  constructor
  · rintro ⟨hu, h | h⟩
    · exact Or.inl h
    · exact Or.inr ((sidon_add_add_mem hS (mem_of_mem_erase hz) (mem_of_mem_erase hw) hzw
        (mem_of_mem_erase hu)).mp h)
  · rintro (h | h | h)
    · exact ⟨h ▸ hy, Or.inl h⟩
    · refine ⟨h ▸ hz, Or.inr ?_⟩
      exact (sidon_add_add_mem hS (mem_of_mem_erase hz) (mem_of_mem_erase hw) hzw
        (h ▸ mem_of_mem_erase hz)).mpr (Or.inl h)
    · refine ⟨h ▸ hw, Or.inr ?_⟩
      exact (sidon_add_add_mem hS (mem_of_mem_erase hz) (mem_of_mem_erase hw) hzw
        (h ▸ mem_of_mem_erase hw)).mpr (Or.inr h)

theorem mem_gen_of_quad {S : Finset W} (hS : IsSidon S) {t x y z w : W} (hx : x ∈ S)
    (hy : y ∈ S.erase x) (hz : z ∈ S.erase x) (hw : w ∈ S.erase x) (hzw : z ≠ w)
    (hsum : x + y + z + w = t) : y ∈ gen S t x := by
  simp only [gen, mem_filter]
  refine ⟨hy, ?_, ?_⟩
  · rw [mem_pairSums]
    exact ⟨z, mem_of_mem_erase hz, w, mem_of_mem_erase hw, hzw, by
      rw [← hsum]; linear_combination (norm := char2)⟩
  · rw [show y + t = x + z + w by rw [← hsum]; linear_combination (norm := char2)]
    rw [sidon_add_add_mem hS hx (mem_of_mem_erase hz) (ne_of_mem_erase hz).symm
      (mem_of_mem_erase hw)]
    rintro (h | h)
    · exact ne_of_mem_erase hw h
    · exact hzw h.symm

theorem quad_of_mem_gen {S : Finset W} {t x y : W} (hxt : x + t ∉ S) (hy : y ∈ gen S t x) :
    ∃ z w, z ∈ S.erase x ∧ w ∈ S.erase x ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w ∧ x + y + z + w = t := by
  simp only [gen, mem_filter] at hy
  obtain ⟨hyA, hcov, hyt⟩ := hy
  obtain ⟨z, hz, w, hw, hzw, hs⟩ := mem_pairSums.mp hcov
  have hzx : z ≠ x := by
    rintro rfl
    apply hyt
    rw [show y + t = w by linear_combination (norm := char2) hs]; exact hw
  have hwx : w ≠ x := by
    rintro rfl
    apply hyt
    rw [show y + t = z by linear_combination (norm := char2) hs]; exact hz
  have hyz : y ≠ z := by
    rintro rfl
    apply hxt
    rw [show x + t = w by linear_combination (norm := char2) hs]; exact hw
  have hyw : y ≠ w := by
    rintro rfl
    apply hxt
    rw [show x + t = z by linear_combination (norm := char2) hs]; exact hz
  exact ⟨z, w, mem_erase.mpr ⟨hzx, hz⟩, mem_erase.mpr ⟨hwx, hw⟩, hyz, hyw, hzw,
    by linear_combination (norm := char2) hs⟩

/-- The generic covered neighbours of a vertex split into triples, each with pair-sum total
`t`. -/
theorem gen_triples {S : Finset W} (hS : IsSidon S) {t x : W} (hx : x ∈ S) (hxt : x + t ∉ S) :
    ∃ k : ℕ, (gen S t x).card = 3 * k ∧ ∑ y ∈ gen S t x, (x + y) = k • t := by
  set G := gen S t x
  have hfib : ∀ b ∈ G.image (tri S t x),
      G.filter (fun u => tri S t x u = b) = b ∧ b.card = 3 ∧ ∑ u ∈ b, (x + u) = t := by
    intro b hb
    obtain ⟨y, hyG, rfl⟩ := mem_image.mp hb
    obtain ⟨z, w, hz, hw, hyz, hyw, hzw, hsum⟩ := quad_of_mem_gen hxt hyG
    have hyA : y ∈ S.erase x := (mem_filter.mp hyG).1
    have htri := tri_eq_of_quad hS hyA hz hw hzw hsum
    refine ⟨?_, ?_, ?_⟩
    · ext u
      simp only [mem_filter]
      constructor
      · rintro ⟨huG, hu⟩
        rw [← hu]
        exact mem_filter.mpr ⟨(mem_filter.mp huG).1, Or.inl rfl⟩
      · intro hu
        rw [htri] at hu ⊢
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact ⟨hyG, htri⟩
        · refine ⟨mem_gen_of_quad hS hx hz hyA hw hyw
            (by linear_combination (norm := char2) hsum), ?_⟩
          rw [tri_eq_of_quad hS hz hyA hw hyw (by linear_combination (norm := char2) hsum)]
          ext v; simp only [mem_insert, mem_singleton]; tauto
        · refine ⟨mem_gen_of_quad hS hx hw hyA hz hyz
            (by linear_combination (norm := char2) hsum), ?_⟩
          rw [tri_eq_of_quad hS hw hyA hz hyz (by linear_combination (norm := char2) hsum)]
          ext v; simp only [mem_insert, mem_singleton]; tauto
    · rw [htri]; exact card_eq_three.mpr ⟨y, z, w, hyz, hyw, hzw, rfl⟩
    · rw [htri, sum_insert (by simp only [mem_insert, mem_singleton]; tauto),
        sum_insert (by simp only [mem_singleton]; exact hzw), sum_singleton, ← hsum]
      linear_combination (norm := char2)
  have hmaps : ∀ y ∈ G, tri S t x y ∈ G.image (tri S t x) := fun y hy => mem_image_of_mem _ hy
  refine ⟨(G.image (tri S t x)).card, ?_, ?_⟩
  · rw [card_eq_sum_card_fiberwise hmaps]
    rw [sum_congr rfl fun b hb => by rw [(hfib b hb).1, (hfib b hb).2.1]]
    rw [sum_const, smul_eq_mul, mul_comm]
  · rw [← sum_fiberwise_of_maps_to hmaps]
    rw [sum_congr rfl fun b hb => by rw [(hfib b hb).1, (hfib b hb).2.2]]
    rw [sum_const]

/-- The pair sums at a vertex add up to the vector sum of an even Sidon set. -/
theorem sum_erase_add {S : Finset W} (hev : Even S.card) {x : W} (hx : x ∈ S) :
    ∑ y ∈ S.erase x, (x + y) = ∑ y ∈ S, y := by
  have hodd : Odd (S.erase x).card := by
    rw [card_erase_of_mem hx]
    obtain ⟨r, hr⟩ := hev
    have : 0 < S.card := card_pos.mpr ⟨x, hx⟩
    exact ⟨r - 1, by omega⟩
  rw [sum_add_distrib, sum_const, nsmul_of_odd hodd, add_sum_erase S (fun y => y) hx]

/-- **Vertex identity** (equations (2), (3) of the written proof). -/
theorem vertex {S : Finset W} (hS : IsSidon S) (hev : Even S.card) {t x : W} (hx : x ∈ S)
    (hxt : x + t ∉ S) :
    ∃ k : ℕ, (unc S t x).card + (exc S t x).card + 3 * k + 1 = S.card ∧
      ∑ y ∈ unc S t x, (x + y) + ∑ y ∈ exc S t x, (x + y) + k • t = ∑ y ∈ S, y := by
  obtain ⟨k, hk, hks⟩ := gen_triples hS hx hxt
  refine ⟨k, ?_, ?_⟩
  · have h1 := card_filter_add_card_filter_not (s := S.erase x)
      (fun y => x + y + t ∈ pairSums S)
    have h2 := card_filter_add_card_filter_not
      (s := (S.erase x).filter (fun y => x + y + t ∈ pairSums S)) (fun y => y + t ∈ S)
    rw [filter_filter, filter_filter] at h2
    rw [card_erase_of_mem hx] at h1
    have hpos : 0 < S.card := card_pos.mpr ⟨x, hx⟩
    unfold unc exc
    unfold gen at hk
    omega
  · rw [← hks, ← sum_erase_add hev hx]
    rw [← sum_filter_add_sum_filter_not (S.erase x) (fun y => x + y + t ∈ pairSums S),
      ← sum_filter_add_sum_filter_not ((S.erase x).filter (fun y => x + y + t ∈ pairSums S))
        (fun y => y + t ∈ S), filter_filter, filter_filter]
    unfold unc exc gen
    abel

theorem add_notMem_of_notMem_pairSums {S : Finset W} {t x : W} (ht : t ≠ 0)
    (htD : t ∉ pairSums S) (hx : x ∈ S) : x + t ∉ S := by
  intro h
  apply htD
  rw [mem_pairSums]
  refine ⟨x, hx, x + t, h, ?_, by linear_combination (norm := char2)⟩
  intro h'
  apply ht
  linear_combination (norm := char2) h'

theorem exc_eq_empty {S : Finset W} {t x : W} (ht : t ≠ 0) (htD : t ∉ pairSums S) :
    exc S t x = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro y hy
  simp only [exc, mem_filter] at hy
  exact add_notMem_of_notMem_pairSums ht htD (mem_of_mem_erase hy.1) hy.2.2

theorem add_notMem_of_ne {S : Finset W} (hS : IsSidon S) {p q x : W} (hp : p ∈ S)
    (hq : q ∈ S) (hpq : p ≠ q) (hx : x ∈ S) (hxp : x ≠ p) (hxq : x ≠ q) :
    x + (p + q) ∉ S := by
  rw [show x + (p + q) = p + q + x by abel, sidon_add_add_mem hS hp hq hpq hx]
  tauto

theorem exc_eq_pair {S : Finset W} (hS : IsSidon S) {p q x : W} (hp : p ∈ S)
    (hq : q ∈ S) (hpq : p ≠ q) (hx : x ∈ S) (hxp : x ≠ p) (hxq : x ≠ q) :
    exc S (p + q) x = {p, q} := by
  ext y
  simp only [exc, mem_filter, mem_erase, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨-, hy⟩, -, h⟩
    rw [show y + (p + q) = p + q + y by abel, sidon_add_add_mem hS hp hq hpq hy] at h
    exact h
  · rintro (rfl | rfl)
    · refine ⟨⟨fun h => hxp h.symm, hp⟩, ?_, ?_⟩
      · rw [mem_pairSums]
        exact ⟨x, hx, q, hq, hxq, by linear_combination (norm := char2)⟩
      · rw [show y + (y + q) = q by linear_combination (norm := char2)]; exact hq
    · refine ⟨⟨fun h => hxq h.symm, hq⟩, ?_, ?_⟩
      · rw [mem_pairSums]
        exact ⟨x, hx, p, hp, hxp, by linear_combination (norm := char2)⟩
      · rw [show y + (p + y) = p by linear_combination (norm := char2)]; exact hp

/-- At an endpoint `p` of the edge `{p, q}` with sum `t`, the only uncovered edge is `{p, q}`. -/
theorem unc_eq_single {S : Finset W} {p q : W} (hq : q ∈ S) (hpq : p ≠ q) :
    unc S (p + q) p = {q} := by
  ext y
  simp only [unc, mem_filter, mem_erase, mem_singleton]
  constructor
  · rintro ⟨⟨-, hy⟩, h⟩
    by_contra hyq
    apply h
    rw [mem_pairSums]
    exact ⟨q, hq, y, hy, Ne.symm hyq, by linear_combination (norm := char2)⟩
  · rintro rfl
    refine ⟨⟨Ne.symm hpq, hq⟩, ?_⟩
    rw [show p + y + (p + y) = 0 by linear_combination (norm := char2)]
    exact zero_notMem_pairSums S

/-- `∑ₓ r_x = 2·#{d ∈ D : d + t ∉ D}` (equation (1) of the written proof, up to the factor
relating `D △ (D + t)` to `D \ (D + t)`). -/
theorem sum_card_unc {S : Finset W} (hS : IsSidon S) (t : W) :
    ∑ x ∈ S, (unc S t x).card =
      2 * ((pairSums S).filter (fun d => d + t ∉ pairSums S)).card := by
  have h1 : ∑ x ∈ S, (unc S t x).card =
      (S.offDiag.filter (fun p : W × W => p.1 + p.2 + t ∉ pairSums S)).card := by
    rw [card_filter, Finset.sum_finset_product S.offDiag S (fun x => S.erase x)]
    · refine sum_congr rfl fun x _ => ?_
      rw [unc, card_filter]
    · intro p
      simp only [mem_offDiag, mem_erase]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, Ne.symm h3, h2⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3, Ne.symm h2⟩
  rw [h1]
  have hmaps : ∀ p ∈ S.offDiag.filter (fun p : W × W => p.1 + p.2 + t ∉ pairSums S),
      p.1 + p.2 ∈ (pairSums S).filter (fun d => d + t ∉ pairSums S) := by
    intro p hp
    rw [mem_filter] at hp ⊢
    exact ⟨mem_image_of_mem _ hp.1, hp.2⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  rw [sum_congr rfl fun d hd => ?_, sum_const, smul_eq_mul, mul_comm]
  rw [mem_filter] at hd
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hd.1
  rw [filter_filter]
  rw [show (S.offDiag.filter fun q : W × W => q.1 + q.2 + t ∉ pairSums S ∧
      q.1 + q.2 = p.1 + p.2) = S.offDiag.filter (fun q : W × W => q.1 + q.2 = p.1 + p.2) from
    filter_congr fun q _ => ⟨fun h => h.2, fun h => ⟨h ▸ hd.2, h⟩⟩]
  rw [fiber_eq hS hp, card_pair (ne_swap hp)]

/-- Refinement of `sum_card_unc`: count only uncovered edges whose sum satisfies `P`. -/
theorem sum_card_unc_filter {S : Finset W} (hS : IsSidon S) (t : W) (P : W → Prop)
    [DecidablePred P] :
    ∑ x ∈ S, ((unc S t x).filter (fun y => P (x + y))).card =
      2 * ((pairSums S).filter (fun d => d + t ∉ pairSums S ∧ P d)).card := by
  have h1 : ∑ x ∈ S, ((unc S t x).filter (fun y => P (x + y))).card =
      (S.offDiag.filter (fun p : W × W => p.1 + p.2 + t ∉ pairSums S ∧ P (p.1 + p.2))).card := by
    rw [card_filter, Finset.sum_finset_product S.offDiag S (fun x => S.erase x)]
    · refine sum_congr rfl fun x _ => ?_
      rw [unc, filter_filter, card_filter]
    · intro p
      simp only [mem_offDiag, mem_erase]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, Ne.symm h3, h2⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3, Ne.symm h2⟩
  rw [h1]
  have hmaps : ∀ p ∈ S.offDiag.filter
      (fun p : W × W => p.1 + p.2 + t ∉ pairSums S ∧ P (p.1 + p.2)),
      p.1 + p.2 ∈ (pairSums S).filter (fun d => d + t ∉ pairSums S ∧ P d) := by
    intro p hp
    rw [mem_filter] at hp ⊢
    exact ⟨mem_image_of_mem _ hp.1, hp.2⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  rw [sum_congr rfl fun d hd => ?_, sum_const, smul_eq_mul, mul_comm]
  rw [mem_filter] at hd
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hd.1
  rw [filter_filter]
  rw [show (S.offDiag.filter fun q : W × W => (q.1 + q.2 + t ∉ pairSums S ∧ P (q.1 + q.2)) ∧
      q.1 + q.2 = p.1 + p.2) = S.offDiag.filter (fun q : W × W => q.1 + q.2 = p.1 + p.2) from
    filter_congr fun q _ => ⟨fun h => h.2, fun h => ⟨h ▸ hd.2, h⟩⟩]
  rw [fiber_eq hS hp, card_pair (ne_swap hp)]

/-- If `|D|` is even and `t ≠ 0`, then `#{d ∈ D : d + t ∉ D}` is even. -/
theorem even_card_filter_notMem {D : Finset W} (hD : Even D.card) {t : W} (ht : t ≠ 0) :
    Even (D.filter (fun d => d + t ∉ D)).card := by
  have hper : IsPeriod (D.filter (fun d => d + t ∈ D)) t := by
    intro z
    simp only [mem_filter]
    rw [add_assoc, ZModModule.add_self, add_zero]
    tauto
  obtain ⟨m, hm, -⟩ := sum_of_period ht hper
  have h := card_filter_add_card_filter_not (s := D) (fun d => d + t ∈ D)
  obtain ⟨r, hr⟩ := hD
  exact ⟨r - m, by omega⟩

/-- **Theorem 3, odd case, for Sidon sets.** If `|S| ≡ 2 (mod 6)`, `|S| ≥ 8` and the vector
sum of `S` is not a pair sum, every nonzero shift leaves at least `4|S|` uncovered
incidences. -/
theorem sidon_bound_odd {S : Finset W} (hS : IsSidon S) (hN : S.card % 6 = 2)
    (h8 : 8 ≤ S.card) (hs : ∑ y ∈ S, y ∉ pairSums S) {t : W} (ht : t ≠ 0) :
    4 * S.card ≤ ∑ x ∈ S, (unc S t x).card := by
  have hev : Even S.card := ⟨S.card / 2, by omega⟩
  by_cases htD : t ∈ pairSums S
  · obtain ⟨p, hp, q, hq, hpq, rfl⟩ := mem_pairSums.mp htD
    have hgen : ∀ x ∈ S \ {p, q}, 5 ≤ (unc S (p + q) x).card := by
      intro x hx
      simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hx
      obtain ⟨hx, hxp, hxq⟩ := hx
      obtain ⟨k, hk, hks⟩ := vertex hS hev hx (add_notMem_of_ne hS hp hq hpq hx hxp hxq)
      rw [exc_eq_pair hS hp hq hpq hx hxp hxq] at hk hks
      rw [card_pair hpq] at hk
      rw [sum_pair hpq] at hks
      by_contra hlt
      have h2 : (unc S (p + q) x).card = 2 := by omega
      have hkodd : Odd k := ⟨(k - 1) / 2, by omega⟩
      rw [nsmul_of_odd hkodd] at hks
      obtain ⟨a, b, hab, hU⟩ := card_eq_two.mp h2
      rw [hU, sum_pair hab] at hks
      have ha : a ∈ S := mem_of_mem_erase (mem_filter.mp (hU ▸ mem_insert_self a {b})).1
      have hb : b ∈ S :=
        mem_of_mem_erase (mem_filter.mp (hU ▸ mem_insert_of_mem (mem_singleton_self b))).1
      apply hs
      rw [mem_pairSums]
      exact ⟨a, ha, b, hb, hab, by rw [← hks]; linear_combination (norm := char2)⟩
    have hsub : ({p, q} : Finset W) ⊆ S := by
      intro y hy; simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
    have hup : (unc S (p + q) p).card = 1 := by rw [unc_eq_single hq hpq, card_singleton]
    have huq : (unc S (p + q) q).card = 1 := by
      rw [add_comm p q, unc_eq_single hp (Ne.symm hpq), card_singleton]
    rw [← sum_sdiff hsub, sum_pair hpq, hup, huq]
    have := card_nsmul_le_sum (S \ {p, q}) (fun x => (unc S (p + q) x).card) 5 hgen
    rw [card_sdiff_of_subset hsub, card_pair hpq, smul_eq_mul] at this
    omega
  · have hall : ∀ x ∈ S, 4 ≤ (unc S t x).card := by
      intro x hx
      obtain ⟨k, hk, hks⟩ := vertex hS hev hx (add_notMem_of_notMem_pairSums ht htD hx)
      rw [exc_eq_empty ht htD, card_empty] at hk
      rw [exc_eq_empty ht htD, sum_empty, add_zero] at hks
      by_contra hlt
      have h1 : (unc S t x).card = 1 := by omega
      have hkev : Even k := ⟨k / 2, by omega⟩
      rw [nsmul_of_even hkev, add_zero] at hks
      obtain ⟨a, hU⟩ := card_eq_one.mp h1
      rw [hU, sum_singleton] at hks
      have haA : a ∈ S.erase x := (mem_filter.mp (hU ▸ mem_singleton_self a)).1
      apply hs
      rw [mem_pairSums]
      exact ⟨x, hx, a, mem_of_mem_erase haA, (ne_of_mem_erase haA).symm, hks⟩
    have := card_nsmul_le_sum S (fun x => (unc S t x).card) 4 hall
    rw [smul_eq_mul] at this
    omega

/-- For a shift outside `D`, zero vector sum and `|S| ≡ 4 (mod 12)`, every vertex has at least
six uncovered edges. -/
theorem sidon_bound_six {S : Finset W} (hS : IsSidon S) (hN3 : S.card % 3 = 1)
    (hev : Even S.card) (hs : ∑ y ∈ S, y = 0) {t : W} (ht : t ≠ 0)
    (htD : t ∉ pairSums S) : 6 * S.card ≤ ∑ x ∈ S, (unc S t x).card := by
  have hall : ∀ x ∈ S, 6 ≤ (unc S t x).card := by
    intro x hx
    obtain ⟨k, hk, hks⟩ := vertex hS hev hx (add_notMem_of_notMem_pairSums ht htD hx)
    rw [exc_eq_empty ht htD, card_empty] at hk
    rw [exc_eq_empty ht htD, sum_empty, add_zero, hs] at hks
    obtain ⟨r, hr⟩ := hev
    by_contra hlt
    rcases (by omega : (unc S t x).card = 0 ∨ (unc S t x).card = 3) with h0 | h3
    · have hkodd : Odd k := ⟨k / 2, by omega⟩
      rw [nsmul_of_odd hkodd, card_eq_zero.mp h0, sum_empty, zero_add] at hks
      exact ht hks
    · have hkev : Even k := ⟨k / 2, by omega⟩
      rw [nsmul_of_even hkev, add_zero] at hks
      obtain ⟨a, b, c, hab, hac, hbc, hU⟩ := card_eq_three.mp h3
      have hmem : ∀ y ∈ unc S t x, y ∈ S ∧ y ≠ x := fun y hy =>
        ⟨mem_of_mem_erase (mem_filter.mp hy).1, ne_of_mem_erase (mem_filter.mp hy).1⟩
      obtain ⟨ha, hax⟩ := hmem a (hU ▸ by simp)
      obtain ⟨hb, hbx⟩ := hmem b (hU ▸ by simp)
      obtain ⟨hc, hcx⟩ := hmem c (hU ▸ by simp)
      rw [hU, sum_insert (by simp only [mem_insert, mem_singleton]; tauto),
        sum_insert (by simp only [mem_singleton]; exact hbc), sum_singleton] at hks
      rcases hS x hx a ha b hb c hc hax.symm hbc
          (by linear_combination (norm := char2) hks) with ⟨h, -⟩ | ⟨h, -⟩
      · exact hbx h.symm
      · exact hcx h.symm
  have := card_nsmul_le_sum S (fun x => (unc S t x).card) 6 hall
  rw [smul_eq_mul] at this
  omega

/-- **Theorem 3, even case with zero vector sum, for Sidon sets.** -/
theorem sidon_bound_even_zero {S : Finset W} (hS : IsSidon S) (hN3 : S.card % 3 = 1)
    (h4 : 4 ∣ S.card) (hs : ∑ y ∈ S, y = 0) {t : W} (ht : t ≠ 0) :
    4 * S.card ≤ ∑ x ∈ S, (unc S t x).card := by
  have hev : Even S.card := by obtain ⟨a, ha⟩ := h4; exact ⟨2 * a, by omega⟩
  by_cases htD : t ∈ pairSums S
  · obtain ⟨p, hp, q, hq, hpq, rfl⟩ := mem_pairSums.mp htD
    have hgen : ∀ x ∈ S \ {p, q}, 4 ≤ (unc S (p + q) x).card ∧
        (unc S (p + q) x).card % 3 = 1 := by
      intro x hx
      simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hx
      obtain ⟨hx, hxp, hxq⟩ := hx
      obtain ⟨k, hk, hks⟩ := vertex hS hev hx (add_notMem_of_ne hS hp hq hpq hx hxp hxq)
      rw [exc_eq_pair hS hp hq hpq hx hxp hxq] at hk hks
      rw [card_pair hpq] at hk
      rw [sum_pair hpq, hs] at hks
      refine ⟨?_, by omega⟩
      by_contra hlt
      have h1 : (unc S (p + q) x).card = 1 := by omega
      have hkev : Even k := ⟨k / 2, by omega⟩
      rw [nsmul_of_even hkev, add_zero] at hks
      obtain ⟨a, hU⟩ := card_eq_one.mp h1
      rw [hU, sum_singleton] at hks
      have haA : a ∈ S.erase x := (mem_filter.mp (hU ▸ mem_singleton_self a)).1
      have hxa : x ≠ a := (ne_of_mem_erase haA).symm
      rcases hS x hx a (mem_of_mem_erase haA) p hp q hq hxa hpq
          (by linear_combination (norm := char2) hks) with ⟨h, -⟩ | ⟨h, -⟩
      · exact hxp h
      · exact hxq h
    have hsub : ({p, q} : Finset W) ⊆ S := by
      intro y hy; simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
    have hup : (unc S (p + q) p).card = 1 := by rw [unc_eq_single hq hpq, card_singleton]
    have huq : (unc S (p + q) q).card = 1 := by
      rw [add_comm p q, unc_eq_single hp (Ne.symm hpq), card_singleton]
    have hmod4 : (∑ x ∈ S, (unc S (p + q) x).card) % 4 = 0 := by
      rw [sum_card_unc hS]
      have hD : Even (pairSums S).card := by
        have hc := two_mul_card_pairSums hS
        obtain ⟨a, ha⟩ := h4
        rw [ha] at hc
        refine ⟨a * (4 * a - 1), ?_⟩
        have : 2 * (pairSums S).card = 2 * (a * (4 * a - 1) + a * (4 * a - 1)) := by
          rw [hc]; ring
        omega
      obtain ⟨r, hr⟩ := even_card_filter_notMem hD (t := p + q) (by
        intro h; exact hpq (eq_of_add_eq_zero h))
      omega
    have hmod3 : (∑ x ∈ S, (unc S (p + q) x).card) % 3 = 1 := by
      rw [← sum_sdiff hsub, sum_pair hpq, hup, huq, Nat.add_mod, sum_nat_mod,
        sum_congr rfl fun x hx => (hgen x hx).2, sum_const,
        smul_eq_mul, mul_one, card_sdiff_of_subset hsub, card_pair hpq]
      omega
    have hlow : 4 * (S.card - 2) + 2 ≤ ∑ x ∈ S, (unc S (p + q) x).card := by
      rw [← sum_sdiff hsub, sum_pair hpq, hup, huq]
      have := card_nsmul_le_sum (S \ {p, q}) (fun x => (unc S (p + q) x).card) 4
        (fun x hx => (hgen x hx).1)
      rw [card_sdiff_of_subset hsub, card_pair hpq, smul_eq_mul] at this
      omega
    omega
  · have := sidon_bound_six hS hN3 hev hs ht htD
    omega

end SidonBounds

section APNBounds

/-- The number of entries of `γ_F` changed by the shift `t`:
`L(t) = #{z : γ_F (z + t) ≠ γ_F z}`. -/
def changeCount {n : ℕ} (F : V n → V n) (t : V n × V n) : ℕ :=
  (univ.filter (fun z => gamma F (z + t) ≠ gamma F z)).card

theorem ite_ne_ite_iff (a b : Prop) [Decidable a] [Decidable b] :
    ((if a then (1 : ZMod 2) else 0) ≠ if b then 1 else 0) ↔ ¬ (a ↔ b) := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]

theorem changeCount_eq {n : ℕ} (F : V n → V n) (t : V n × V n) :
    changeCount F t = 2 * ((pairSums (graph F)).filter
      (fun d => d + t ∉ pairSums (graph F))).card := by
  set D := pairSums (graph F)
  set A := D.filter (fun d => d + t ∉ D)
  have hset : univ.filter (fun z => gamma F (z + t) ≠ gamma F z) = A ∪ A.image (· + t) := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_image, gamma_eq,
      ite_ne_ite_iff, A]
    have key : (∃ a, (a ∈ D ∧ a + t ∉ D) ∧ a + t = z) ↔ (z + t ∈ D ∧ z ∉ D) := by
      constructor
      · rintro ⟨a, ⟨ha, hat⟩, rfl⟩
        rw [add_assoc, ZModModule.add_self, add_zero]
        exact ⟨ha, hat⟩
      · rintro ⟨h1, h2⟩
        exact ⟨z + t, ⟨h1, by rwa [add_assoc, ZModModule.add_self, add_zero]⟩,
          by rw [add_assoc, ZModModule.add_self, add_zero]⟩
    rw [key]
    tauto
  have hdisj : Disjoint A (A.image (· + t)) := by
    rw [disjoint_left]
    intro z hz hz'
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz'
    simp only [A, mem_filter] at ha hz
    exact ha.2 hz.1
  unfold changeCount
  rw [hset, card_union_of_disjoint hdisj, card_image_of_injective _ (add_left_injective t)]
  ring

theorem sum_graph {n : ℕ} (F : V n → V n) :
    ∑ p ∈ graph F, p = (∑ x, x, ∑ x, F x) := by
  unfold graph
  rw [sum_image (fun x _ y _ h => (Prod.mk.inj h).1)]
  exact Prod.ext (by rw [Prod.fst_sum]) (by rw [Prod.snd_sum])

/-- For `n ≥ 2` the vectors of `𝔽₂ⁿ` add up to zero. -/
theorem sum_univ_eq_zero {n : ℕ} (hn : 2 ≤ n) : ∑ x : V n, x = 0 := by
  set e : V n := Pi.single ⟨0, by omega⟩ 1
  have he : e ≠ 0 := by
    intro h
    have := congrFun h ⟨0, by omega⟩
    simp [e] at this
  have hper : IsPeriod (univ : Finset (V n)) e := fun z => by simp
  obtain ⟨m, hm, hsum⟩ := sum_of_period he hper
  rw [hsum]
  apply nsmul_of_even
  have hc : (univ : Finset (V n)).card = 2 ^ n := by simp
  rw [hc] at hm
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  rw [pow_add] at hm
  exact ⟨2 ^ j, by omega⟩

theorem sum_graph_notMem {n : ℕ} (hn : 2 ≤ n) (F : V n → V n) :
    ∑ p ∈ graph F, p ∉ pairSums (graph F) := by
  rw [sum_graph, mem_pairSums_graph, sum_univ_eq_zero hn]
  simp

/-- **Theorem 3 for odd `n`.** If `n ≥ 3` is odd and `F` is APN, every nonzero translation
changes at least `4·2ⁿ` entries of `γ_F`. -/
theorem theorem3_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) {F : V n → V n} (hF : IsAPN F)
    {t : V n × V n} (ht : t ≠ 0) : 4 * 2 ^ n ≤ changeCount F t := by
  have hS := graph_isSidon hF
  rw [changeCount_eq, ← sum_card_unc hS, ← card_graph F]
  refine sidon_bound_odd hS ?_ ?_ (sum_graph_notMem (by omega) F) ht
  · rw [card_graph]
    obtain ⟨k, rfl⟩ := hodd
    have h4 : (2 : ℕ) ^ (2 * k + 1) = 2 * 4 ^ k := by
      rw [pow_succ, pow_mul]; norm_num; ring
    have h3 : 4 ^ k % 3 = 1 := by rw [Nat.pow_mod]; norm_num
    rw [h4]
    omega
  · rw [card_graph]
    exact (Nat.pow_le_pow_right (by norm_num) hn : 2 ^ 3 ≤ 2 ^ n)

/-- **Theorem 3 for even `n` with zero output sum.** If `n ≥ 2` is even, `F` is APN and
`∑ₓ F x = 0`, every nonzero translation changes at least `4·2ⁿ` entries of `γ_F`. -/
theorem theorem3_even_of_sum_eq_zero {n : ℕ} (hn : 2 ≤ n) (heven : Even n) {F : V n → V n}
    (hF : IsAPN F) (hsum : ∑ x, F x = 0) {t : V n × V n} (ht : t ≠ 0) :
    4 * 2 ^ n ≤ changeCount F t := by
  have hS := graph_isSidon hF
  rw [changeCount_eq, ← sum_card_unc hS, ← card_graph F]
  refine sidon_bound_even_zero hS ?_ ?_ ?_ ht
  · rw [card_graph]
    obtain ⟨k, rfl⟩ := heven
    rw [← two_mul, pow_mul, Nat.pow_mod]
    norm_num
  · rw [card_graph]
    exact (pow_dvd_pow 2 hn : 2 ^ 2 ∣ 2 ^ n)
  · rw [sum_graph, sum_univ_eq_zero hn, hsum]
    rfl

/-- Theorem 3 in the Sidon-lemma cases: `n ≥ 3` and either `n` odd or `∑ₓ F x = 0`.
This is the first stage of the proof (Section 3.1 of `PROOF.md`). It is subsumed by the
unconditional `theorem3` below and is kept only as a named intermediate step. -/
theorem theorem3_of_odd_or_sum_eq_zero {n : ℕ} (hn : 3 ≤ n) {F : V n → V n} (hF : IsAPN F)
    (hcase : Odd n ∨ ∑ x, F x = 0) {t : V n × V n} (ht : t ≠ 0) :
    4 * 2 ^ n ≤ changeCount F t := by
  rcases hcase with hodd | hsum
  · exact theorem3_odd hn hodd hF ht
  · rcases Nat.even_or_odd n with heven | hodd
    · exact theorem3_even_of_sum_eq_zero (by omega) heven hF hsum ht
    · exact theorem3_odd hn hodd hF ht

/-- Row `a` of the pair-sum set of the graph: the pair sums with first coordinate `a`. -/
def row {n : ℕ} (F : V n → V n) (a : V n) : Finset (V n × V n) :=
  (pairSums (graph F)).filter (fun d => d.1 = a)

/-- Each nonzero row of an APN map has `2ⁿ⁻¹` elements and its elements add up to the vector
sum of the graph (the edges with input difference `a` form a perfect matching). -/
theorem row_card_sum {n : ℕ} {F : V n → V n} (hF : IsAPN F) {a : V n} (ha : a ≠ 0) :
    2 * (row F a).card = 2 ^ n ∧ ∑ d ∈ row F a, d = ∑ p ∈ graph F, p := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) ha
  have hz : ∀ c : ZMod 2, c ≠ 0 → c + 1 = 0 := by decide
  set H := (univ : Finset (V n)).filter (fun x => φ x = 0)
  set g : V n → V n × V n := fun x => (x, F x)
  set ψ : V n → V n × V n := fun x => g x + g (x + a)
  have hinj : Function.Injective (fun x : V n => x + a) := add_left_injective a
  have hHc : univ.filter (fun x => ¬ φ x = 0) = H.image (· + a) := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_image, H]
    constructor
    · intro hφz
      refine ⟨z + a, ?_, ?_⟩
      · rw [map_add, hφ]; exact hz _ hφz
      · rw [add_assoc, ZModModule.add_self, add_zero]
    · rintro ⟨b, hb, rfl⟩
      rw [map_add, hb, hφ]; decide
  have hψ1 : ∀ x, (ψ x).1 = a := fun x => by
    show x + (x + a) = a
    rw [← add_assoc, ZModModule.add_self, zero_add]
  have hrow : row F a = H.image ψ := by
    ext d
    simp only [row, mem_filter, mem_image, H, mem_univ, true_and]
    constructor
    · rintro ⟨hd, hda⟩
      obtain ⟨-, x, hx⟩ := (mem_pairSums_graph F d).mp hd
      rw [hda] at hx
      by_cases hφx : φ x = 0
      · refine ⟨x, hφx, Prod.ext ((hψ1 x).trans hda.symm) ?_⟩
        show F x + F (x + a) = d.2
        rw [← hx, add_comm]
      · refine ⟨x + a, by rw [map_add, hφ]; exact hz _ hφx, Prod.ext ?_ ?_⟩
        · exact (hψ1 _).trans hda.symm
        · show F (x + a) + F (x + a + a) = d.2
          rw [add_assoc, ZModModule.add_self, add_zero, ← hx]
    · rintro ⟨x, -, rfl⟩
      refine ⟨?_, hψ1 x⟩
      rw [mem_pairSums_graph]
      refine ⟨by rw [hψ1]; exact ha, x, ?_⟩
      rw [hψ1]
      show F (x + a) + F x = F x + F (x + a)
      exact add_comm _ _
  have hψinj : Set.InjOn ψ H := by
    intro x hx x' hx' h
    have hx : φ x = 0 := (mem_filter.mp (mem_coe.mp hx)).2
    have hx' : φ x' = 0 := (mem_filter.mp (mem_coe.mp hx')).2
    have hS := graph_isSidon hF
    have hmem : ∀ y, g y ∈ graph F := fun y => mem_image_of_mem _ (mem_univ _)
    have hne : ∀ y, g y ≠ g (y + a) := fun y h' => by
      apply ha
      have := congrArg Prod.fst h'
      simp only [g] at this
      linear_combination (norm := char2) this
    rcases hS _ (hmem x) _ (hmem (x + a)) _ (hmem x') _ (hmem (x' + a)) (hne x) (hne x') h with
      ⟨h1, -⟩ | ⟨h1, -⟩
    · exact congrArg Prod.fst h1
    · exfalso
      have h1' : x = x' + a := congrArg Prod.fst h1
      rw [h1', map_add, hx', hφ] at hx
      exact absurd hx (by decide)
  have hcard : 2 * H.card = 2 ^ n := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (V n))) (fun x => φ x = 0)
    rw [hHc, card_image_of_injective _ hinj] at h
    have hc : (univ : Finset (V n)).card = 2 ^ n := by simp
    rw [hc] at h
    change H.card + H.card = 2 ^ n at h
    omega
  refine ⟨?_, ?_⟩
  · rw [hrow, card_image_of_injOn hψinj]; exact hcard
  · rw [hrow, sum_image hψinj]
    simp only [ψ]
    rw [sum_add_distrib, ← sum_image (s := H) (f := g) (g := fun x => x + a)
      (fun x _ y _ h => hinj h), ← hHc, sum_filter_add_sum_filter_not]
    unfold graph
    rw [sum_image (fun x _ y _ h => (Prod.mk.inj h).1)]

/-- The uncovered part of row `a` for the shift `t`. -/
def rowUnc {n : ℕ} (F : V n → V n) (t : V n × V n) (a : V n) : Finset (V n × V n) :=
  (row F a).filter (fun d => d + t ∉ pairSums (graph F))

/-- Row analysis for a vertical shift when the graph sum `s` is nonzero and `n ≥ 4`. -/
theorem rowUnc_props {n : ℕ} (hn : 4 ≤ n) {F : V n → V n} (hF : IsAPN F) {a : V n}
    (ha : a ≠ 0) {t : V n × V n} (ht : t ≠ 0) (htv : t.1 = 0)
    (hs : ∑ p ∈ graph F, p ≠ 0) :
    Even (rowUnc F t a).card ∧ (rowUnc F t a).card ≠ 0 ∧
      ((rowUnc F t a).card = 2 → ∃ e₁ e₂, rowUnc F t a = {e₁, e₂} ∧
        e₁ + e₂ + t = ∑ p ∈ graph F, p) := by
  obtain ⟨hcard, hsum⟩ := row_card_sum hF ha
  set D := pairSums (graph F)
  set C := (row F a).filter (fun d => d + t ∈ D)
  have hper : IsPeriod C t := by
    intro z
    simp only [C, row, mem_filter, Prod.fst_add, htv, add_zero]
    rw [add_assoc, ZModModule.add_self, add_zero]
    tauto
  obtain ⟨m, hm, hCs⟩ := sum_of_period ht hper
  have hc := card_filter_add_card_filter_not (s := row F a) (fun d => d + t ∈ D)
  have hsm := sum_filter_add_sum_filter_not (row F a) (fun d => d + t ∈ D) (fun d => d)
  change C.card + (rowUnc F t a).card = (row F a).card at hc
  change ∑ d ∈ C, d + ∑ d ∈ rowUnc F t a, d = ∑ d ∈ row F a, d at hsm
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 4 := ⟨n - 4, by omega⟩
  have h16 : (2 : ℕ) ^ (j + 4) = 16 * 2 ^ j := by rw [pow_add]; ring
  rw [h16] at hcard
  refine ⟨⟨(row F a).card / 2 - m, by omega⟩, ?_, ?_⟩
  · intro h0
    have hmev : Even m := ⟨2 * 2 ^ j, by omega⟩
    rw [hCs, nsmul_of_even hmev, zero_add, card_eq_zero.mp h0, sum_empty, hsum] at hsm
    exact hs hsm.symm
  · intro h2
    have hmodd : Odd m := ⟨2 * 2 ^ j - 1, by have := Nat.one_le_two_pow (n := j); omega⟩
    rw [hCs, nsmul_of_odd hmodd, hsum] at hsm
    obtain ⟨e₁, e₂, hne, hU⟩ := card_eq_two.mp h2
    refine ⟨e₁, e₂, hU, ?_⟩
    rw [hU, sum_pair hne] at hsm
    rw [← hsm]
    linear_combination (norm := char2)

/-- Splitting a filtered pair-sum set by rows. -/
theorem card_filter_eq_sum_rows {n : ℕ} (F : V n → V n) (Q : V n × V n → Prop)
    [DecidablePred Q] :
    ((pairSums (graph F)).filter Q).card =
      ∑ a ∈ (univ : Finset (V n)).erase 0, ((row F a).filter Q).card := by
  have hmaps : ∀ d ∈ (pairSums (graph F)).filter Q, d.1 ∈ (univ : Finset (V n)).erase 0 := by
    intro d hd
    exact mem_erase.mpr ⟨((mem_pairSums_graph F d).mp (mem_filter.mp hd).1).1, mem_univ _⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl fun a _ => ?_
  rw [row, filter_filter, filter_filter]
  exact congrArg card (filter_congr fun d _ => and_comm)

theorem rowUnc_mem {n : ℕ} {F : V n → V n} {t d : V n × V n} :
    d ∈ rowUnc F t d.1 ↔ d ∈ pairSums (graph F) ∧ d + t ∉ pairSums (graph F) := by
  simp only [rowUnc, row, mem_filter, and_true]

/-- An uncovered edge at a vertex of uncovered degree three never lies in a row with exactly two
uncovered pair sums. -/
theorem not_bad_row {n : ℕ} (hn : 4 ≤ n) {F : V n → V n} (hF : IsAPN F) {t : V n × V n}
    (ht : t ≠ 0) (htv : t.1 = 0) (hs : ∑ p ∈ graph F, p ≠ 0) {x y y' y'' : V n × V n}
    (hx : x ∈ graph F) (hy : y ∈ unc (graph F) t x) (hy' : y' ∈ graph F)
    (hy'' : y'' ∈ graph F) (hne : y' ≠ y'')
    (hsum : x + y + (x + y') + (x + y'') = ∑ p ∈ graph F, p) :
    (rowUnc F t (x + y).1).card ≠ 2 := by
  intro h2
  set D := pairSums (graph F)
  have hyA := (mem_filter.mp hy).1
  have hxy : x + y ∈ D :=
    mem_pairSums.mpr ⟨x, hx, y, mem_of_mem_erase hyA, (ne_of_mem_erase hyA).symm, rfl⟩
  have ha : (x + y).1 ≠ 0 := ((mem_pairSums_graph F _).mp hxy).1
  obtain ⟨e₁, e₂, hU, he⟩ := (rowUnc_props hn hF ha ht htv hs).2.2 h2
  have hxyU : x + y ∈ rowUnc F t (x + y).1 :=
    rowUnc_mem.mpr ⟨hxy, (mem_filter.mp hy).2⟩
  have heU : x + y + (∑ p ∈ graph F, p + t) ∈ rowUnc F t (x + y).1 := by
    rw [hU] at hxyU ⊢
    simp only [mem_insert, mem_singleton] at hxyU ⊢
    rcases hxyU with h | h
    · right; rw [h, ← he]; linear_combination (norm := char2)
    · left; rw [h, ← he]; linear_combination (norm := char2)
  have hnot := (mem_filter.mp heU).2
  apply hnot
  rw [show x + y + (∑ p ∈ graph F, p + t) + t = y' + y'' by
    rw [← hsum]; linear_combination (norm := char2)]
  exact mem_pairSums.mpr ⟨y', hy', y'', hy'', hne, rfl⟩

/-- Vertex inequality for vertical shifts with `s ≠ 0, t`: `2 r_x ≥ 6 + β_x`, where `β_x`
counts the uncovered edges at `x` lying in rows with exactly two uncovered pair sums. -/
theorem vertex_vertical {n : ℕ} (hn : 4 ≤ n) (heven : Even n) {F : V n → V n}
    (hF : IsAPN F) {t : V n × V n} (ht : t ≠ 0) (htv : t.1 = 0)
    (hs : ∑ p ∈ graph F, p ≠ 0) (hst : ∑ p ∈ graph F, p ≠ t) {x : V n × V n}
    (hx : x ∈ graph F) :
    6 + ((unc (graph F) t x).filter
      (fun y => (rowUnc F t (x + y).1).card = 2)).card ≤ 2 * (unc (graph F) t x).card := by
  have hS := graph_isSidon hF
  have htD : t ∉ pairSums (graph F) := by
    rw [mem_pairSums_graph]; rintro ⟨h, -⟩; exact h htv
  have hN : (graph F).card % 6 = 4 := by
    rw [card_graph]
    obtain ⟨k, rfl⟩ := heven
    have h1 : (2 : ℕ) ^ (k + k) = 4 * 4 ^ (k - 1) := by
      rw [← two_mul, pow_mul]
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ]; norm_num; ring
    have h3 : 4 ^ (k - 1) % 3 = 1 := by rw [Nat.pow_mod]; norm_num
    rw [h1]; omega
  have hev : Even (graph F).card := ⟨(graph F).card / 2, by omega⟩
  obtain ⟨k, hk, hks⟩ := vertex hS hev hx (add_notMem_of_notMem_pairSums ht htD hx)
  rw [exc_eq_empty ht htD, card_empty] at hk
  rw [exc_eq_empty ht htD, sum_empty, add_zero] at hks
  have hle := card_filter_le (unc (graph F) t x) (fun y => (rowUnc F t (x + y).1).card = 2)
  have h0 : (unc (graph F) t x).card ≠ 0 := by
    intro h0
    have hkodd : Odd k := ⟨k / 2, by omega⟩
    rw [nsmul_of_odd hkodd, card_eq_zero.mp h0, sum_empty, zero_add] at hks
    exact hst hks.symm
  have h3 : (unc (graph F) t x).card = 3 →
      ((unc (graph F) t x).filter (fun y => (rowUnc F t (x + y).1).card = 2)).card = 0 := by
    intro h3
    have hkev : Even k := ⟨k / 2, by omega⟩
    rw [nsmul_of_even hkev, add_zero] at hks
    obtain ⟨a, b, c, hab, hac, hbc, hU⟩ := card_eq_three.mp h3
    have hmem : ∀ y ∈ unc (graph F) t x, y ∈ graph F := fun y hy =>
      mem_of_mem_erase (mem_filter.mp hy).1
    have ha : a ∈ unc (graph F) t x := hU ▸ by simp
    have hb : b ∈ unc (graph F) t x := hU ▸ by simp
    have hc : c ∈ unc (graph F) t x := hU ▸ by simp
    rw [hU, sum_insert (by simp only [mem_insert, mem_singleton]; tauto),
      sum_insert (by simp only [mem_singleton]; exact hbc), sum_singleton] at hks
    rw [card_eq_zero, filter_eq_empty_iff]
    intro y hy
    rw [hU] at hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact not_bad_row hn hF ht htv hs hx ha (hmem b hb) (hmem c hc) hbc
        (by rw [← hks]; abel)
    · exact not_bad_row hn hF ht htv hs hx hb (hmem a ha) (hmem c hc) hac
        (by rw [← hks]; abel)
    · exact not_bad_row hn hF ht htv hs hx hc (hmem a ha) (hmem b hb) hab
        (by rw [← hks]; abel)
  omega

/-- **Theorem 3 for vertical shifts, even `n ≥ 4`, nonzero graph sum.** -/
theorem theorem3_vertical {n : ℕ} (hn : 4 ≤ n) (heven : Even n) {F : V n → V n}
    (hF : IsAPN F) (hs : ∑ p ∈ graph F, p ≠ 0) {t : V n × V n} (ht : t ≠ 0)
    (htv : t.1 = 0) : 4 * 2 ^ n ≤ changeCount F t := by
  have hS := graph_isSidon hF
  set b := ((univ : Finset (V n)).erase 0).filter (fun a => (rowUnc F t a).card = 2) with hb
  have hT : ((pairSums (graph F)).filter (fun d => d + t ∉ pairSums (graph F))).card =
      ∑ a ∈ (univ : Finset (V n)).erase 0, (rowUnc F t a).card :=
    card_filter_eq_sum_rows F _
  have hN1 : ((univ : Finset (V n)).erase 0).card = 2 ^ n - 1 := by
    rw [card_erase_of_mem (mem_univ _)]; simp
  have hpos : 16 ≤ 2 ^ n := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hrow : ∀ a ∈ (univ : Finset (V n)).erase 0,
      4 ≤ (rowUnc F t a).card + if (rowUnc F t a).card = 2 then 2 else 0 := by
    intro a ha
    obtain ⟨hev, h0, -⟩ := rowUnc_props hn hF (ne_of_mem_erase ha) ht htv hs
    obtain ⟨r, hr⟩ := hev
    split_ifs <;> omega
  have hrows := card_nsmul_le_sum _ _ 4 hrow
  rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, smul_eq_mul, hN1, ← hb] at hrows
  rw [changeCount_eq]
  by_cases hst : ∑ p ∈ graph F, p = t
  · -- no row has exactly two uncovered sums
    have hb0 : b.card = 0 := by
      rw [card_eq_zero, hb, filter_eq_empty_iff]
      intro a ha h2
      obtain ⟨e₁, e₂, hU, he⟩ := (rowUnc_props hn hF (ne_of_mem_erase ha) ht htv hs).2.2 h2
      rw [hU] at h2
      have hne : e₁ ≠ e₂ := by rintro rfl; simp at h2
      apply hne
      apply eq_of_add_eq_zero
      rw [hst] at he
      linear_combination (norm := char2) he
    rw [hb0] at hrows
    omega
  · have hvert := sum_le_sum fun x hx => vertex_vertical hn heven hF ht htv hs hst (x := x) hx
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum,
      sum_card_unc_filter hS t (fun d => (rowUnc F t d.1).card = 2), sum_card_unc hS,
      card_graph] at hvert
    have hTB : ((pairSums (graph F)).filter (fun d => d + t ∉ pairSums (graph F) ∧ (rowUnc F t d.1).card = 2)).card = 2 * b.card := by
      rw [card_filter_eq_sum_rows F _]
      rw [show (2 * b.card) = ∑ a ∈ (univ : Finset (V n)).erase 0,
          if (rowUnc F t a).card = 2 then 2 else 0 by
        rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]]
      refine sum_congr rfl fun a _ => ?_
      have hfil : (row F a).filter (fun d => d + t ∉ pairSums (graph F) ∧ (rowUnc F t d.1).card = 2) =
          if (rowUnc F t a).card = 2 then rowUnc F t a else ∅ := by
        ext d
        rw [mem_filter]
        split_ifs with h
        · unfold rowUnc
          rw [mem_filter]
          constructor
          · rintro ⟨h1, h3, -⟩; exact ⟨h1, h3⟩
          · rintro ⟨h1, h3⟩; refine ⟨h1, h3, ?_⟩; rw [(mem_filter.mp h1).2]; exact h
        · simp only [Finset.notMem_empty, iff_false]
          rintro ⟨h1, -, h3⟩
          exact h ((mem_filter.mp h1).2 ▸ h3)
      rw [hfil]
      split_ifs with h
      · exact h
      · rfl
    rw [hTB] at hvert
    omega

/-! ### Walsh transforms (Section 3.2, shifts with nonzero first coordinate) -/

/-- The standard dot product on `𝔽₂ⁿ`. -/
def dotV {n : ℕ} (u v : V n) : ZMod 2 := ∑ i, u i * v i

/-- The standard dot product on `𝔽₂ⁿ × 𝔽₂ⁿ`. -/
def dot {n : ℕ} (z w : V n × V n) : ZMod 2 := dotV z.1 w.1 + dotV z.2 w.2

/-- The character `(-1)^{z·w}`. -/
def chi {n : ℕ} (z w : V n × V n) : ℤ := if dot z w = 0 then 1 else -1

theorem zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c; decide

theorem dotV_add_right {n : ℕ} (u v v' : V n) : dotV u (v + v') = dotV u v + dotV u v' := by
  simp only [dotV, Pi.add_apply, mul_add, sum_add_distrib]

theorem dotV_add_left {n : ℕ} (u u' v : V n) : dotV (u + u') v = dotV u v + dotV u' v := by
  simp only [dotV, Pi.add_apply, add_mul, sum_add_distrib]

theorem dotV_comm {n : ℕ} (u v : V n) : dotV u v = dotV v u := by
  simp only [dotV, mul_comm]

theorem dotV_zero_left {n : ℕ} (v : V n) : dotV 0 v = 0 := by simp [dotV]

theorem dotV_zero_right {n : ℕ} (v : V n) : dotV v 0 = 0 := by simp [dotV]

theorem dotV_single {n : ℕ} (i : Fin n) (v : V n) : dotV (Pi.single i 1) v = v i := by
  simp [dotV, Pi.single_apply]

theorem dot_add_right {n : ℕ} (z w w' : V n × V n) : dot z (w + w') = dot z w + dot z w' := by
  simp only [dot, Prod.fst_add, Prod.snd_add, dotV_add_right]; ring

theorem dot_add_left {n : ℕ} (z z' w : V n × V n) : dot (z + z') w = dot z w + dot z' w := by
  simp only [dot, Prod.fst_add, Prod.snd_add, dotV_add_left]; ring

theorem dot_comm {n : ℕ} (z w : V n × V n) : dot z w = dot w z := by
  simp only [dot, dotV_comm]

theorem dot_zero_left {n : ℕ} (w : V n × V n) : dot 0 w = 0 := by
  simp [dot, dotV_zero_left]

theorem chi_comm {n : ℕ} (z w : V n × V n) : chi z w = chi w z := by
  simp only [chi, dot_comm]

theorem chi_add {n : ℕ} (z w w' : V n × V n) : chi z (w + w') = chi z w * chi z w' := by
  unfold chi
  rw [dot_add_right]
  rcases zmod2_cases (dot z w) with h | h <;> rcases zmod2_cases (dot z w') with h' | h' <;>
    rw [h, h'] <;> decide

theorem chi_neg_of_dot {n : ℕ} {z w w' : V n × V n} (h : dot z w' = dot z w + 1) :
    chi z w' = - chi z w := by
  unfold chi
  rw [h]
  rcases zmod2_cases (dot z w) with h' | h' <;> rw [h'] <;> decide

theorem chi_zero_left {n : ℕ} (w : V n × V n) : chi 0 w = 1 := by
  simp [chi, dot_zero_left]

theorem exists_dot_eq_one {n : ℕ} {z : V n × V n} (hz : z ≠ 0) : ∃ e, dot z e = 1 := by
  have hz1 : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
  by_cases h1 : z.1 = 0
  · have h2 : z.2 ≠ 0 := fun h2 => hz (Prod.ext h1 h2)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h2
    refine ⟨(0, Pi.single i 1), ?_⟩
    simp only [dot, dotV_zero_right, zero_add]
    rw [dotV_comm, dotV_single]
    exact hz1 _ hi
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h1
    refine ⟨(Pi.single i 1, 0), ?_⟩
    simp only [dot, dotV_zero_right, add_zero]
    rw [dotV_comm, dotV_single]
    exact hz1 _ hi

theorem card_V2 (n : ℕ) : Fintype.card (V n × V n) = 2 ^ n * 2 ^ n := by simp

/-- Character orthogonality. -/
theorem sum_chi {n : ℕ} (z : V n × V n) :
    ∑ w, chi z w = if z = 0 then ((2 ^ n * 2 ^ n : ℕ) : ℤ) else 0 := by
  split_ifs with hz
  · subst hz
    simp only [chi_zero_left, sum_const, card_univ, card_V2, nsmul_eq_mul, mul_one]
  · obtain ⟨e, he⟩ := exists_dot_eq_one hz
    have h := Fintype.sum_equiv (Equiv.addRight e) (fun w => chi z (w + e)) (fun w => chi z w)
      (fun w => rfl)
    have h2 : ∑ w, chi z (w + e) = - ∑ w, chi z w := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun w _ => chi_neg_of_dot ?_
      rw [dot_add_right, he]
    linarith

theorem sum_chi' {n : ℕ} (w : V n × V n) :
    ∑ z, chi z w = if w = 0 then ((2 ^ n * 2 ^ n : ℕ) : ℤ) else 0 := by
  simp only [chi_comm _ w]
  exact sum_chi w

/-- Walsh transform of the graph. -/
def walshG {n : ℕ} (F : V n → V n) (z : V n × V n) : ℤ := ∑ p ∈ graph F, chi z p

/-- Walsh transform of the indicator of the pair-sum set. -/
def walshD {n : ℕ} (F : V n → V n) (z : V n × V n) : ℤ := ∑ d ∈ pairSums (graph F), chi z d

/-- `W(z)² = N + 2 Ŵ_D(z)` (counting ordered pairs). -/
theorem walshG_sq {n : ℕ} {F : V n → V n} (hF : IsAPN F) (z : V n × V n) :
    walshG F z ^ 2 = 2 ^ n + 2 * walshD F z := by
  have hS := graph_isSidon hF
  have h1 : walshG F z ^ 2 = ∑ p ∈ graph F, ∑ q ∈ graph F, chi z (p + q) := by
    rw [walshG, sq, sum_mul_sum]
    simp only [chi_add]
  have h2 : ∑ p ∈ graph F, ∑ q ∈ graph F, chi z (p + q) =
      ∑ p ∈ graph F, (1 + ∑ q ∈ (graph F).erase p, chi z (p + q)) := by
    refine sum_congr rfl fun p hp => ?_
    rw [← add_sum_erase (graph F) _ hp, ZModModule.add_self]
    simp [chi, dot, dotV_zero_right]
  have h3 : ∑ p ∈ graph F, ∑ q ∈ (graph F).erase p, chi z (p + q) =
      ∑ p ∈ (graph F).offDiag, chi z (p.1 + p.2) := by
    rw [Finset.sum_finset_product (graph F).offDiag (graph F) (fun x => (graph F).erase x)]
    intro p
    simp only [mem_offDiag, mem_erase]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, Ne.symm h3, h2⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3, Ne.symm h2⟩
  have h4 : ∑ p ∈ (graph F).offDiag, chi z (p.1 + p.2) = 2 * walshD F z := by
    rw [← sum_fiberwise_of_maps_to (g := fun p : (V n × V n) × (V n × V n) => p.1 + p.2)
      (t := pairSums (graph F)) (fun p hp => mem_image_of_mem _ hp)]
    rw [walshD, mul_sum]
    refine sum_congr rfl fun d hd => ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hd
    rw [fiber_eq hS hp, sum_pair (ne_swap hp)]
    simp only [Prod.fst_swap, Prod.snd_swap, add_comm p.2 p.1]
    ring
  rw [h1, h2, sum_add_distrib, h3, h4, sum_const, card_graph]
  simp

/-- Fourier inversion for the pair-sum set: `∑_z Ŵ_D(z) χ_z(v) = |V|² · 1_D(v)`. -/
theorem sum_walshD_mul_chi {n : ℕ} (F : V n → V n) (v : V n × V n) :
    ∑ z, walshD F z * chi z v =
      if v ∈ pairSums (graph F) then ((2 ^ n * 2 ^ n : ℕ) : ℤ) else 0 := by
  simp only [walshD, sum_mul]
  rw [sum_comm]
  simp only [← chi_add, sum_chi']
  rw [sum_ite, sum_const_zero, add_zero, sum_const]
  have : (pairSums (graph F)).filter (fun d => d + v = 0) =
      if v ∈ pairSums (graph F) then {v} else ∅ := by
    ext d
    split_ifs with h
    · simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨-, h'⟩; exact eq_of_add_eq_zero h'
      · rintro rfl; exact ⟨h, ZModModule.add_self _⟩
    · simp only [mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hd, h'⟩
      exact h (eq_of_add_eq_zero h' ▸ hd)
  rw [this]
  split_ifs <;> simp

/-- `∑_z Ŵ_D(z)² χ_z(t) = |V|² · #{d ∈ D : d + t ∈ D}`. -/
theorem sum_walshD_sq_mul_chi {n : ℕ} (F : V n → V n) (t : V n × V n) :
    ∑ z, walshD F z ^ 2 * chi z t = ((2 ^ n * 2 ^ n : ℕ) : ℤ) *
      ((pairSums (graph F)).filter (fun d => d + t ∈ pairSums (graph F))).card := by
  have h : ∀ z, walshD F z ^ 2 * chi z t =
      ∑ d ∈ pairSums (graph F), ∑ d' ∈ pairSums (graph F), chi z (d + d' + t) := by
    intro z
    rw [walshD, sq, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun d _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun d' _ => ?_
    rw [chi_add, chi_add]
  simp only [h]
  rw [sum_comm]
  have h2 : ∀ d, ∑ z, ∑ d' ∈ pairSums (graph F), chi z (d + d' + t) =
      if d + t ∈ pairSums (graph F) then ((2 ^ n * 2 ^ n : ℕ) : ℤ) else 0 := by
    intro d
    rw [sum_comm]
    simp only [sum_chi']
    rw [← sum_ite_eq (pairSums (graph F)) (d + t) (fun _ => ((2 ^ n * 2 ^ n : ℕ) : ℤ))]
    refine sum_congr rfl fun d' _ => ?_
    have : d + d' + t = 0 ↔ d + t = d' := by
      constructor
      · intro h'; linear_combination (norm := char2) h'
      · intro h'; rw [← h']; linear_combination (norm := char2)
    simp only [this]
  simp only [h2]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- Equation (4) of the written proof, in the form used: with `T = {z : z·t = 1}` and
`Ŵ_D` the Walsh transform of `1_D`,
`2 ∑_{z∈T} (4 Ŵ_D² - 16 Ŵ_D) = 4 |V|² #{d ∈ D : d + t ∉ D} + 16 |V|² 1_D(t)`. -/
theorem sum_T_identity {n : ℕ} (F : V n → V n) (t : V n × V n) :
    2 * ∑ z ∈ univ.filter (fun z => dot z t = 1), (4 * walshD F z ^ 2 - 16 * walshD F z) =
      4 * ((2 ^ n * 2 ^ n : ℕ) : ℤ) *
          ((pairSums (graph F)).filter (fun d => d + t ∉ pairSums (graph F))).card +
        16 * ((2 ^ n * 2 ^ n : ℕ) : ℤ) * (if t ∈ pairSums (graph F) then 1 else 0) := by
  set M : ℤ := ((2 ^ n * 2 ^ n : ℕ) : ℤ)
  set D := pairSums (graph F)
  have hT : 2 * ∑ z ∈ univ.filter (fun z => dot z t = 1), (4 * walshD F z ^ 2 - 16 * walshD F z)
      = ∑ z, (1 - chi z t) * (4 * walshD F z ^ 2 - 16 * walshD F z) := by
    rw [sum_filter, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    unfold chi
    rcases zmod2_cases (dot z t) with h | h <;> rw [h] <;> simp
  have hA : ∑ z, walshD F z ^ 2 = M * D.card := by
    have := sum_walshD_sq_mul_chi F 0
    simp only [add_zero] at this
    rw [filter_true_of_mem (fun d hd => hd)] at this
    rw [← this]
    refine sum_congr rfl fun z _ => ?_
    rw [chi_comm, chi_zero_left, mul_one]
  have hB : ∑ z, walshD F z = 0 := by
    have := sum_walshD_mul_chi F 0
    simp only [zero_notMem_pairSums, ↓reduceIte] at this
    rw [← this]
    refine sum_congr rfl fun z _ => ?_
    rw [chi_comm, chi_zero_left, mul_one]
  have hC := sum_walshD_sq_mul_chi F t
  have hD := sum_walshD_mul_chi F t
  have hsplit := card_filter_add_card_filter_not (s := D) (fun d => d + t ∈ D)
  rw [hT]
  have : ∑ z, (1 - chi z t) * (4 * walshD F z ^ 2 - 16 * walshD F z) =
      4 * ∑ z, walshD F z ^ 2 - 4 * ∑ z, walshD F z ^ 2 * chi z t
        - 16 * ∑ z, walshD F z + 16 * ∑ z, walshD F z * chi z t := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    ring
  rw [this, hA, hB, hC, hD]
  have hcast : (D.card : ℤ) = ((D.filter (fun d => d + t ∈ D)).card : ℤ) +
      ((D.filter (fun d => d + t ∉ D)).card : ℤ) := by
    rw [← hsplit]; push_cast; ring
  rw [hcast]
  split_ifs <;> ring

theorem dot_sum {n : ℕ} (z : V n × V n) (S : Finset (V n × V n)) :
    dot z (∑ p ∈ S, p) = ∑ p ∈ S, dot z p :=
  map_sum (AddMonoidHom.mk' (dot z) (dot_add_right z)) (fun p => p) S

/-- `W(z) = N - 2m` with `m ≡ z·s (mod 2)`. -/
theorem walshG_eq {n : ℕ} (F : V n → V n) (z : V n × V n) :
    ∃ m : ℕ, walshG F z = 2 ^ n - 2 * (m : ℤ) ∧ (m : ZMod 2) = dot z (∑ p ∈ graph F, p) := by
  refine ⟨((graph F).filter (fun p => dot z p = 1)).card, ?_, ?_⟩
  · have h : ∀ p, chi z p = 1 - 2 * (if dot z p = 1 then 1 else 0) := by
      intro p
      unfold chi
      rcases zmod2_cases (dot z p) with h | h <;> rw [h] <;> decide
    rw [walshG, sum_congr rfl fun p _ => h p, sum_sub_distrib, ← mul_sum, sum_boole,
      sum_const, card_graph]
    simp
  · rw [dot_sum]
    have h : ∀ p, dot z p = if dot z p = 1 then 1 else 0 := by
      intro p
      rcases zmod2_cases (dot z p) with h | h <;> rw [h] <;> decide
    rw [sum_congr rfl fun p _ => h p, sum_boole]

theorem alg_odd (W Q : ℤ) (hW : W % 4 = 2) (hQ : Q % 4 = 0) :
    16 * (Q ^ 2 - 1) ≤ (W ^ 2 - Q ^ 2) ^ 2 - 8 * (W ^ 2 - Q ^ 2) := by
  obtain ⟨c, rfl⟩ : ∃ c, W = 4 * c + 2 := ⟨W / 4, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, Q = 4 * q := ⟨Q / 4, by omega⟩
  have hk : ∀ k : ℤ, 0 ≤ k * (k + 1) := by
    intro k
    rcases le_or_gt 0 k with h | h
    · positivity
    · nlinarith
  have h1 := hk (c - q)
  have h2 := hk (c + q)
  have key : (( 4 * c + 2) ^ 2 - (4 * q) ^ 2) ^ 2 - 8 * ((4 * c + 2) ^ 2 - (4 * q) ^ 2)
      - 16 * ((4 * q) ^ 2 - 1) = 256 * ((c - q) * (c - q + 1)) * ((c + q) * (c + q + 1)) := by
    ring
  nlinarith [mul_nonneg h1 h2]

theorem alg_even (W N : ℤ) (hW : W % 4 = 0) (hN : N % 16 = 0) :
    0 ≤ (W ^ 2 - N) ^ 2 - 8 * (W ^ 2 - N) := by
  obtain ⟨c, rfl⟩ : ∃ c, W = 4 * c := ⟨W / 4, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, N = 16 * e := ⟨N / 16, by omega⟩
  have key : ((4 * c) ^ 2 - 16 * e) ^ 2 - 8 * ((4 * c) ^ 2 - 16 * e) =
      128 * ((c ^ 2 - e) * (2 * (c ^ 2 - e) - 1)) := by ring
  rw [key]
  have : 0 ≤ (c ^ 2 - e) * (2 * (c ^ 2 - e) - 1) := by
    rcases le_or_gt (c ^ 2 - e) 0 with h | h
    · nlinarith
    · nlinarith
  linarith

theorem card_filter_shift {n : ℕ} (e : V n × V n) (P : V n × V n → Prop) [DecidablePred P] :
    (univ.filter (fun z => P (z + e))).card = (univ.filter P).card :=
  card_equiv (Equiv.addRight e) (fun z => by simp)

theorem zmod2_add_cancel (x i a : ZMod 2) : x + a = i + a ↔ x = i := add_left_inj a

/-- Translating by `e` permutes the classes `{z : z·t = i, z·s = j}`. -/
theorem card_class_shift {n : ℕ} (s t e : V n × V n) (i j : ZMod 2) :
    (univ.filter (fun z => dot z t = i + dot e t ∧ dot z s = j + dot e s)).card =
      (univ.filter (fun z => dot z t = i ∧ dot z s = j)).card := by
  rw [← card_filter_shift e]
  congr 1
  ext z
  simp only [mem_filter, mem_univ, true_and, dot_add_left, zmod2_add_cancel]

theorem card_classes {n : ℕ} (s t : V n × V n) :
    (univ.filter (fun z => dot z t = 0 ∧ dot z s = 0)).card +
      (univ.filter (fun z => dot z t = 0 ∧ dot z s = 1)).card +
      (univ.filter (fun z => dot z t = 1 ∧ dot z s = 0)).card +
      (univ.filter (fun z => dot z t = 1 ∧ dot z s = 1)).card = 2 ^ n * 2 ^ n := by
  have hne : ∀ c : ZMod 2, ¬ c = 1 ↔ c = 0 := by decide
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (V n × V n)))
    (fun z => dot z t = 1)
  have h2 := card_filter_add_card_filter_not
    (s := (univ : Finset (V n × V n)).filter (fun z => dot z t = 1)) (fun z => dot z s = 1)
  have h3 := card_filter_add_card_filter_not
    (s := (univ : Finset (V n × V n)).filter (fun z => ¬ dot z t = 1)) (fun z => dot z s = 1)
  simp only [filter_filter, hne] at h1 h2 h3
  rw [card_univ, card_V2] at h1
  omega

/-- For a mask `z = (u, 0)` with `z·t = 1`, the Walsh transform of the graph vanishes. -/
theorem walshG_eq_zero {n : ℕ} (F : V n → V n) {z t : V n × V n} (hz2 : z.2 = 0)
    (hzt : dot z t = 1) : walshG F z = 0 := by
  have hdot : ∀ w : V n × V n, dot z w = dotV z.1 w.1 := by
    intro w; simp only [dot, hz2, dotV_zero_left, add_zero]
  have hu : dotV z.1 t.1 = 1 := by rw [← hdot]; exact hzt
  have hsum : walshG F z = ∑ x, chi z (x, F x) := by
    unfold walshG graph
    rw [sum_image (fun x _ y _ h => (Prod.mk.inj h).1)]
  have h := Fintype.sum_equiv (Equiv.addRight t.1) (fun x => chi z (x + t.1, F (x + t.1)))
    (fun x => chi z (x, F x)) (fun x => rfl)
  have h2 : ∑ x, chi z (x + t.1, F (x + t.1)) = - ∑ x, chi z (x, F x) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x _ => chi_neg_of_dot ?_
    rw [hdot, hdot, dotV_add_right, hu]
  rw [hsum]
  linarith

/-- Counting masks: with `s = (0, σ)`, `σ ≠ 0` and `t.1 ≠ 0`, the masks with `z·t = z·s = 1`
form a quarter of all masks, and the masks `(u, 0)` with `z·t = 1` number `2ⁿ⁻¹`. -/
theorem card_masks {n : ℕ} {s t : V n × V n} (hs1 : s.1 = 0) (hs2 : s.2 ≠ 0)
    (htv : t.1 ≠ 0) :
    4 * ((univ : Finset (V n × V n)).filter (fun z => dot z t = 1 ∧ dot z s = 1)).card =
        2 ^ n * 2 ^ n ∧
      2 * ((univ : Finset (V n × V n)).filter (fun z => z.2 = 0 ∧ dot z t = 1)).card =
        2 ^ n := by
  have hz1 : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp htv
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hs2
  set e₂ : V n × V n := (Pi.single i₀ 1, 0)
  have he₂t : dot e₂ t = 1 := by
    simp only [e₂, dot, dotV_single, dotV_zero_left, add_zero]; exact hz1 _ hi₀
  have he₂s : dot e₂ s = 0 := by
    simp only [e₂, dot, dotV_single, dotV_zero_left, add_zero, hs1]; rfl
  obtain ⟨e₁, he₁t, he₁s⟩ : ∃ e₁ : V n × V n, dot e₁ t = 0 ∧ dot e₁ s = 1 := by
    set e : V n × V n := (0, Pi.single j₀ 1)
    have hes : dot e s = 1 := by
      simp only [e, dot, dotV_single, dotV_zero_left, zero_add]; exact hz1 _ hj₀
    rcases zmod2_cases (dot e t) with h | h
    · exact ⟨e, h, hes⟩
    · refine ⟨e + e₂, ?_, ?_⟩
      · rw [dot_add_left, h, he₂t]; decide
      · rw [dot_add_left, hes, he₂s]; decide
  -- class counts
  set c := fun i j : ZMod 2 => (univ.filter (fun z => dot z t = i ∧ dot z s = j)).card
  have hc1 : c 1 1 = c 0 1 := by
    have := card_class_shift s t e₂ 0 1
    rw [he₂t, he₂s] at this
    simpa using this
  have hc2 : c 1 0 = c 0 0 := by
    have := card_class_shift s t e₂ 0 0
    rw [he₂t, he₂s] at this
    simpa using this
  have hc3 : c 1 1 = c 1 0 := by
    have := card_class_shift s t e₁ 1 0
    rw [he₁t, he₁s] at this
    simpa using this
  have hcsum := card_classes s t
  have hA1 : 4 * (univ.filter (fun z => dot z t = 1 ∧ dot z s = 1)).card = 2 ^ n * 2 ^ n := by
    change 4 * c 1 1 = _
    change c 0 0 + c 0 1 + c 1 0 + c 1 1 = _ at hcsum
    omega
  -- the masks (u, 0)
  set d := fun i : ZMod 2 => (univ.filter (fun z => z.2 = 0 ∧ dot z t = i)).card
  have hd1 : d 1 = d 0 := by
    have h := card_filter_shift e₂ (fun z => z.2 = 0 ∧ dot z t = 1)
    change _ = d 1 at h
    rw [← h]
    congr 1
    ext z
    simp only [mem_filter, mem_univ, true_and, dot_add_left, he₂t, Prod.snd_add, e₂, add_zero]
    have : ∀ x : ZMod 2, x + 1 = 1 ↔ x = 0 := by decide
    rw [this]
  have hd : d 0 + d 1 = 2 ^ n := by
    have hne : ∀ c : ZMod 2, ¬ c = 1 ↔ c = 0 := by decide
    have h1 := card_filter_add_card_filter_not
      (s := (univ : Finset (V n × V n)).filter (fun z => z.2 = 0)) (fun z => dot z t = 1)
    simp only [filter_filter, hne] at h1
    have himg : (univ : Finset (V n × V n)).filter (fun z => z.2 = 0) =
        (univ : Finset (V n)).image (fun u => (u, 0)) := by
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro h; exact ⟨z.1, Prod.ext rfl h.symm⟩
      · rintro ⟨u, rfl⟩; rfl
    rw [himg, card_image_of_injective _ (fun u v h => (Prod.mk.inj h).1)] at h1
    have hc : (univ : Finset (V n)).card = 2 ^ n := by simp
    rw [hc] at h1
    change d 1 + d 0 = 2 ^ n at h1
    omega
  exact ⟨hA1, by change 2 * d 1 = 2 ^ n; omega⟩

/-- `g = Y² - 8Y` for `Y = 2 Ŵ_D`. -/
def gfun {n : ℕ} (F : V n → V n) (z : V n × V n) : ℤ := 4 * walshD F z ^ 2 - 16 * walshD F z

/-- Pointwise bounds for `g` (even `n ≥ 4`): `g ≥ 0`, and `g ≥ 16(N - 1)` when `z·s = 1`. -/
theorem gfun_bounds {n : ℕ} (hn : 4 ≤ n) (heven : Even n) {F : V n → V n} (hF : IsAPN F)
    (z : V n × V n) :
    0 ≤ gfun F z ∧ (dot z (∑ p ∈ graph F, p) = 1 →
      16 * (((2 ^ n : ℕ) : ℤ) - 1) ≤ gfun F z) := by
  obtain ⟨k, hk⟩ := heven
  have hQ : (2 ^ k : ℤ) % 4 = 0 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    rw [pow_add]; norm_num
  have hNQ : ((2 ^ n : ℕ) : ℤ) = (2 ^ k) ^ 2 := by
    push_cast; rw [hk, ← two_mul, pow_mul']
  have hN16 : ((2 ^ n : ℕ) : ℤ) % 16 = 0 := by
    rw [hNQ]
    obtain ⟨q, hq⟩ : ∃ q : ℤ, (2 : ℤ) ^ k = 4 * q := ⟨2 ^ k / 4, by omega⟩
    rw [hq]; ring_nf; omega
  have hgW : gfun F z = (walshG F z ^ 2 - ((2 ^ n : ℕ) : ℤ)) ^ 2 -
      8 * (walshG F z ^ 2 - ((2 ^ n : ℕ) : ℤ)) := by
    rw [walshG_sq hF z, gfun]; push_cast; ring
  obtain ⟨m, hm, hms⟩ := walshG_eq F z
  have hodd : dot z (∑ p ∈ graph F, p) = 1 → 16 * (((2 ^ n : ℕ) : ℤ) - 1) ≤ gfun F z := by
    intro hzs
    rw [hzs] at hms
    obtain ⟨j, rfl⟩ := (ZMod.natCast_eq_one_iff_odd).mp hms
    have hW : walshG F z % 4 = 2 := by
      rw [hm]; push_cast at hN16 ⊢; omega
    have := alg_odd (walshG F z) (2 ^ k) hW hQ
    rw [hgW, hNQ]
    linarith
  refine ⟨?_, hodd⟩
  rcases zmod2_cases (dot z (∑ p ∈ graph F, p)) with hzs | hzs
  · rw [hzs] at hms
    obtain ⟨j, rfl⟩ := (ZMod.natCast_eq_zero_iff_even).mp hms
    have hW : walshG F z % 4 = 0 := by
      rw [hm]; push_cast at hN16 ⊢; omega
    rw [hgW]
    exact alg_even _ _ hW hN16
  · have := hodd hzs
    have : (1 : ℤ) ≤ ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
    linarith

theorem final_arith {N u A1 A2 G1 G2 GT ind : ℤ} (hN : 16 ≤ N) (hA1 : 4 * A1 = N ^ 2)
    (hA2 : 2 * A2 = N) (hG1 : A1 * (16 * (N - 1)) ≤ G1) (hG2 : G2 = A2 * (N ^ 2 + 8 * N))
    (hlow : G1 + G2 ≤ GT) (hid : 2 * GT = 4 * N ^ 2 * u + 16 * N ^ 2 * ind) (hind : ind ≤ 1) :
    4 * N ≤ 2 * u := by
  have h2 : 9 * N ^ 3 ≤ 2 * (G1 + G2) := by
    rw [hG2]; nlinarith
  have key : 9 * N ^ 3 ≤ 4 * N ^ 2 * u + 16 * N ^ 2 := by nlinarith [sq_nonneg N]
  by_contra hlt
  have hu : u ≤ 2 * N - 1 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg N)]

/-- **Theorem 3 for shifts with nonzero first coordinate, even `n ≥ 4`, nonzero graph sum.** -/
theorem theorem3_nonvertical {n : ℕ} (hn : 4 ≤ n) (heven : Even n) {F : V n → V n}
    (hF : IsAPN F) (hs : ∑ p ∈ graph F, p ≠ 0) {t : V n × V n} (htv : t.1 ≠ 0) :
    4 * 2 ^ n ≤ changeCount F t := by
  have hs1 : (∑ p ∈ graph F, p).1 = 0 := by rw [sum_graph, sum_univ_eq_zero (by omega)]
  have hs2 : (∑ p ∈ graph F, p).2 ≠ 0 := fun h => hs (Prod.ext hs1 h)
  obtain ⟨hA1, hA2⟩ := card_masks hs1 hs2 htv
  set T := (univ : Finset (V n × V n)).filter (fun z => dot z t = 1)
  set A1 := (univ : Finset (V n × V n)).filter
    (fun z => dot z t = 1 ∧ dot z (∑ p ∈ graph F, p) = 1)
  set A2 := (univ : Finset (V n × V n)).filter (fun z => z.2 = 0 ∧ dot z t = 1)
  have hsub : A1 ∪ A2 ⊆ T := by
    intro z hz
    simp only [A1, A2, T, mem_union, mem_filter, mem_univ, true_and] at hz ⊢
    rcases hz with h | h
    · exact h.1
    · exact h.2
  have hdisj : Disjoint A1 A2 := by
    rw [disjoint_left]
    intro z h1 h2
    simp only [A1, A2, mem_filter, mem_univ, true_and] at h1 h2
    have : dot z (∑ p ∈ graph F, p) = 0 := by
      simp only [dot, h2.1, hs1, dotV_zero_left, dotV_zero_right, add_zero]
    rw [this] at h1
    exact absurd h1.2 (by decide)
  have hlow : ∑ z ∈ A1, gfun F z + ∑ z ∈ A2, gfun F z ≤ ∑ z ∈ T, gfun F z := by
    rw [← sum_union hdisj]
    exact sum_le_sum_of_subset_of_nonneg hsub
      (fun z _ _ => (gfun_bounds hn heven hF z).1)
  have hG1 : (A1.card : ℤ) * (16 * (((2 ^ n : ℕ) : ℤ) - 1)) ≤ ∑ z ∈ A1, gfun F z := by
    have := card_nsmul_le_sum A1 (gfun F) (16 * (((2 ^ n : ℕ) : ℤ) - 1))
      (fun z hz => (gfun_bounds hn heven hF z).2 (mem_filter.mp hz).2.2)
    rwa [nsmul_eq_mul] at this
  have hG2 : ∑ z ∈ A2, gfun F z = (A2.card : ℤ) *
      (((2 ^ n : ℕ) : ℤ) ^ 2 + 8 * ((2 ^ n : ℕ) : ℤ)) := by
    rw [sum_congr rfl fun z hz => ?_, sum_const, nsmul_eq_mul]
    rw [gfun, ← sub_eq_zero]
    have h0 := walshG_eq_zero F (mem_filter.mp hz).2.1 (mem_filter.mp hz).2.2
    have hsq := walshG_sq hF z
    rw [h0] at hsq
    have hw : 2 * walshD F z = - ((2 ^ n : ℕ) : ℤ) := by push_cast; linarith
    nlinarith [hw]
  have hid := sum_T_identity F t
  have hMN : ((2 ^ n * 2 ^ n : ℕ) : ℤ) = ((2 ^ n : ℕ) : ℤ) ^ 2 := by push_cast; ring
  rw [hMN] at hid
  have hN16 : (16 : ℤ) ≤ ((2 ^ n : ℕ) : ℤ) := by
    have : 2 ^ 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    exact_mod_cast this
  have hind : (if t ∈ pairSums (graph F) then (1 : ℤ) else 0) ≤ 1 := by split_ifs <;> norm_num
  have hfin := final_arith hN16 (by exact_mod_cast hA1.trans (by ring))
    (by exact_mod_cast hA2) hG1 hG2 hlow hid hind
  rw [changeCount_eq]
  exact_mod_cast hfin

/-- **Theorem 3.** For `n ≥ 3`, an APN map `F` on `𝔽₂ⁿ` and a nonzero shift `t`, at least
`4·2ⁿ` entries of `γ_F` change under translation by `t`. -/
theorem theorem3 {n : ℕ} (hn : 3 ≤ n) {F : V n → V n} (hF : IsAPN F) {t : V n × V n}
    (ht : t ≠ 0) : 4 * 2 ^ n ≤ changeCount F t := by
  rcases Nat.even_or_odd n with heven | hodd
  · have hn4 : 4 ≤ n := by obtain ⟨k, hk⟩ := heven; omega
    by_cases hs : ∑ p ∈ graph F, p = 0
    · have hsum : ∑ x, F x = 0 := by
        have := congrArg Prod.snd hs
        rwa [sum_graph] at this
      exact theorem3_even_of_sum_eq_zero (by omega) heven hF hsum ht
    · by_cases htv : t.1 = 0
      · exact theorem3_vertical hn4 heven hF hs ht htv
      · exact theorem3_nonvertical hn4 heven hF hs htv
  · exact theorem3_odd hn hodd hF ht

/-- **Theorem 3, vertical refinement.** For even `n ≥ 2`, an APN map with `∑ₓ F x = 0` and a
nonzero vertical shift `t = (0, β)`, at least `6·2ⁿ` entries of `γ_F` change. -/
theorem theorem3_vertical_six {n : ℕ} (hn : 2 ≤ n) (heven : Even n) {F : V n → V n}
    (hF : IsAPN F) (hsum : ∑ x, F x = 0) {t : V n × V n} (ht : t ≠ 0) (htv : t.1 = 0) :
    6 * 2 ^ n ≤ changeCount F t := by
  have hS := graph_isSidon hF
  rw [changeCount_eq, ← sum_card_unc hS, ← card_graph F]
  refine sidon_bound_six hS ?_ ?_ ?_ ht ?_
  · rw [card_graph]
    obtain ⟨k, rfl⟩ := heven
    rw [← two_mul, pow_mul, Nat.pow_mod]
    norm_num
  · rw [card_graph]
    exact Nat.even_pow.mpr ⟨even_two, by omega⟩
  · rw [sum_graph, sum_univ_eq_zero hn, hsum]
    rfl
  · rw [mem_pairSums_graph]; rintro ⟨h, -⟩; exact h htv

/-- Multiplication in `𝔽₈ = 𝔽₂[α]/(α³ + α + 1)`, in coordinates for the basis `1, α, α²`. -/
def mul8 (a b : V 3) : V 3 :=
  ![a 0 * b 0 + a 1 * b 2 + a 2 * b 1,
    a 0 * b 1 + a 1 * b 0 + a 1 * b 2 + a 2 * b 1 + a 2 * b 2,
    a 0 * b 2 + a 1 * b 1 + a 2 * b 0 + a 2 * b 2]

/-- The cube map `x ↦ x³` of `𝔽₈`. -/
def cube8 (x : V 3) : V 3 := mul8 x (mul8 x x)

/-- **Sharpness of Theorem 3.** The cube map of `𝔽₈` is APN, every nonzero translation
changes at least `32 = 4·8` entries of `γ_F`, and every nonzero vertical translation
`(0, β)` changes exactly `32`. -/
theorem theorem3_cube_sharp :
    IsAPN cube8 ∧ (∀ t : V 3 × V 3, t ≠ 0 → 32 ≤ changeCount cube8 t) ∧
      ∀ β : V 3, β ≠ 0 → changeCount cube8 (0, β) = 32 := by
  have hAPN : IsAPN cube8 := by
    unfold IsAPN
    decide +kernel
  refine ⟨hAPN, fun t ht => theorem3_odd (le_refl 3) (by decide) hAPN ht, ?_⟩
  unfold changeCount
  decide +kernel

end APNBounds

section Bent

/-- The Walsh transform `∑ₓ (-1)^{u·x + v·F(x)}` of the component `x ↦ v·F(x)` at `u`. -/
def walshComp {n : ℕ} (F : V n → V n) (u v : V n) : ℤ :=
  ∑ x, if dotV u x + dotV v (F x) = 0 then 1 else -1

/-- The component `x ↦ v·F(x)` is bent: `|∑ₓ (-1)^{u·x + v·F(x)}| = √(2ⁿ)` for every `u`
(stated with squares). -/
def IsBent {n : ℕ} (F : V n → V n) (v : V n) : Prop :=
  ∀ u, walshComp F u v ^ 2 = 2 ^ n

instance {n : ℕ} (F : V n → V n) : DecidablePred (IsBent F) := fun v => by
  unfold IsBent; infer_instance

theorem walshComp_eq {n : ℕ} (F : V n → V n) (u v : V n) :
    walshComp F u v = walshG F (u, v) := by
  unfold walshComp walshG graph
  rw [sum_image (fun x _ y _ h => (Prod.mk.inj h).1)]
  rfl

theorem walshD_eq_zero_of_bent {n : ℕ} {F : V n → V n} (hF : IsAPN F) {v : V n}
    (hv : IsBent F v) (u : V n) : walshD F (u, v) = 0 := by
  have h1 := walshG_sq hF (u, v)
  have h2 := hv u
  rw [walshComp_eq] at h2
  linarith

/-- **Linear spanning of the non-bent masks** (from Theorem 1): for `n ≥ 3` and `β ≠ 0` some
nonzero mask `v` with non-bent component has `β·v = 1`. -/
theorem exists_nonbent_dot_one {n : ℕ} (hn : 3 ≤ n) {F : V n → V n} (hF : IsAPN F)
    {β : V n} (hβ : β ≠ 0) : ∃ v, v ≠ 0 ∧ ¬ IsBent F v ∧ dotV β v = 1 := by
  by_contra hcon
  push Not at hcon
  have hcon' : ∀ v, v ≠ 0 → ¬ IsBent F v → dotV β v = 0 := by
    intro v hv hnb
    rcases zmod2_cases (dotV β v) with h | h
    · exact h
    · exact absurd h (hcon v hv hnb)
  set t : V n × V n := (0, β)
  have ht : t ≠ 0 := fun h => hβ (congrArg Prod.snd h)
  have hchi : ∀ z, walshD F z * chi z t = walshD F z := by
    intro z
    have hdot : dot z t = dotV z.2 β := by simp [dot, t, dotV_zero_right]
    by_cases hv : z.2 = 0
    · rw [chi, hdot, hv, dotV_zero_left]; simp
    · by_cases hb : IsBent F z.2
      · have := walshD_eq_zero_of_bent hF hb z.1
        rw [show z = (z.1, z.2) from rfl, this, zero_mul]
      · rw [chi, hdot, dotV_comm, hcon' _ hv hb]; simp
  have hper : IsPeriod (pairSums (graph F)) t := by
    intro w
    have h1 := sum_walshD_mul_chi F w
    have h2 := sum_walshD_mul_chi F (w + t)
    have h3 : ∑ z, walshD F z * chi z (w + t) = ∑ z, walshD F z * chi z w := by
      refine sum_congr rfl fun z _ => ?_
      rw [chi_add, ← mul_assoc, mul_comm (walshD F z) (chi z w), mul_assoc, hchi, mul_comm]
    rw [h3, h1] at h2
    have hM : ((2 ^ n * 2 ^ n : ℕ) : ℤ) ≠ 0 := by positivity
    by_cases hw : w ∈ pairSums (graph F) <;> by_cases hwt : w + t ∈ pairSums (graph F) <;>
      simp only [hw, hwt, ↓reduceIte] at h2 <;> first | exact absurd h2 hM | exact absurd h2.symm hM | tauto
  refine sidon_pairSums_no_period (graph_isSidon hF) ?_ (graph_nonempty F) ht hper
  rw [card_graph]
  exact (pow_dvd_pow 2 hn : 2 ^ 3 ∣ 2 ^ n)

/-- A finite additive subgroup of `𝔽₂ⁿ`, given as a `Finset`. -/
def IsAddSubgroupFinset {n : ℕ} (U : Finset (V n)) : Prop :=
  (0 : V n) ∈ U ∧ ∀ a ∈ U, ∀ b ∈ U, a + b ∈ U

/-- Character sums over a subgroup: `∑_{v∈U} (-1)^{v·y}` is `|U|` or `0`. -/
theorem sum_subgroup_char {n : ℕ} {U : Finset (V n)} (hU : IsAddSubgroupFinset U) (y : V n) :
    ∑ v ∈ U, (if dotV v y = 0 then (1 : ℤ) else -1) =
      if ∀ v ∈ U, dotV v y = 0 then (U.card : ℤ) else 0 := by
  split_ifs with h
  · rw [Finset.sum_ite_of_true h]; simp
  · push Not at h
    obtain ⟨v₀, hv₀, hv₀y⟩ := h
    have h1 : dotV v₀ y = 1 := by
      rcases zmod2_cases (dotV v₀ y) with h' | h'
      · exact absurd h' hv₀y
      · exact h'
    have hS : ∑ v ∈ U, (if dotV v y = 0 then (1 : ℤ) else -1) =
        ∑ v ∈ U, (if dotV (v + v₀) y = 0 then (1 : ℤ) else -1) := by
      refine sum_nbij' (fun v => v + v₀) (fun v => v + v₀) (fun v hv => hU.2 v hv v₀ hv₀)
        (fun v hv => hU.2 v hv v₀ hv₀) (fun v _ => ?_) (fun v _ => ?_) (fun v _ => ?_)
      · simp only [add_assoc, ZModModule.add_self, add_zero]
      · simp only [add_assoc, ZModModule.add_self, add_zero]
      · simp only [add_assoc, ZModModule.add_self, add_zero]
    have hneg : ∑ v ∈ U, (if dotV (v + v₀) y = 0 then (1 : ℤ) else -1) =
        - ∑ v ∈ U, (if dotV v y = 0 then (1 : ℤ) else -1) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun v _ => ?_
      rw [dotV_add_left, h1]
      rcases zmod2_cases (dotV v y) with h' | h' <;> rw [h'] <;> decide
    linarith

/-- **Vectorial bent bound** (integrality): if `n = 2m` with `m ≥ 1`, every subgroup of masks of
order `2^k` with `k ≥ m + 1` contains a nonzero mask whose component is not bent. -/
theorem exists_nonbent_of_subgroup {m : ℕ} (hm : 1 ≤ m) (F : V (2 * m) → V (2 * m))
    {U : Finset (V (2 * m))} (hU : IsAddSubgroupFinset U) {k : ℕ} (hk : m + 1 ≤ k)
    (hcard : U.card = 2 ^ k) : ∃ v ∈ U, v ≠ 0 ∧ ¬ IsBent F v := by
  by_contra hcon
  push Not at hcon
  set W : V (2 * m) → ℤ := fun v => walshComp F 0 v
  -- the sum over `U`
  have hsum : ∑ v ∈ U, W v = (U.card : ℤ) *
      ((univ : Finset (V (2 * m))).filter (fun x => ∀ v ∈ U, dotV v (F x) = 0)).card := by
    simp only [W, walshComp, dotV_zero_left, zero_add]
    rw [sum_comm]
    simp only [sum_subgroup_char hU]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have hW0 : W 0 = 2 ^ (2 * m) := by
    simp only [W, walshComp, dotV_zero_left, add_zero, ↓reduceIte, sum_const, card_univ]
    simp
  set P : ℤ := 2 ^ m
  have hP : (2 : ℤ) ^ (2 * m) = P ^ 2 := by simp only [P]; ring
  have hval : ∀ v ∈ U.erase 0, W v = P ∨ W v = -P := by
    intro v hv
    have h := hcon v (mem_of_mem_erase hv) (ne_of_mem_erase hv) 0
    rw [hP] at h
    exact sq_eq_sq_iff_eq_or_eq_neg.mp h
  set j := ((U.erase 0).filter (fun v => W v = -P)).card
  have hsum' : ∑ v ∈ U.erase 0, W v = ((U.card : ℤ) - 1) * P - 2 * P * j := by
    have : ∀ v ∈ U.erase 0, W v = P - 2 * P * (if W v = -P then 1 else 0) := by
      intro v hv
      rcases hval v hv with h | h
      · have hPpos : (0 : ℤ) < P := by positivity
        have hne : W v ≠ -P := by rw [h]; intro h'; linarith
        simp only [hne, ↓reduceIte]; linarith
      · have h1 : (if W v = -P then (1 : ℤ) else 0) = 1 := by simp [h]
        rw [h1, h]; ring
    rw [sum_congr rfl this, sum_sub_distrib, ← mul_sum, sum_boole, sum_const,
      card_erase_of_mem hU.1, nsmul_eq_mul]
    have : (1 : ℕ) ≤ U.card := card_pos.mpr ⟨0, hU.1⟩
    push_cast [this]
    ring
  rw [← add_sum_erase U W hU.1, hW0, hsum', hP] at hsum
  set c := ((univ : Finset (V (2 * m))).filter (fun x => ∀ v ∈ U, dotV v (F x) = 0)).card
  obtain ⟨r, hr⟩ : ∃ r : ℕ, U.card = 2 * 2 ^ m * r := by
    refine ⟨2 ^ (k - m - 1), ?_⟩
    rw [hcard, ← pow_succ', ← pow_add]
    congr 1; omega
  obtain ⟨P', hP'⟩ : ∃ P' : ℤ, P = 2 * P' := ⟨2 ^ (m - 1), by
    simp only [P]; rw [← pow_succ']; congr 1; omega⟩
  rw [hr] at hsum
  push_cast at hsum
  have hPpos : (0 : ℤ) < P := by positivity
  -- divide by `P`
  have key : P * (2 * (r * c)) = P * (P + 2 * P * r - 1 - 2 * j) := by
    simp only [P] at hsum ⊢
    linear_combination (-1 : ℤ) * hsum
  have key2 := mul_left_cancel₀ hPpos.ne' key
  rw [hP'] at key2
  have h3 : 2 * ((r : ℤ) * c) + 1 = 2 * (P' + 2 * (P' * r) - j) := by linarith
  generalize (r : ℤ) * c = X at h3
  generalize P' + 2 * (P' * r) - j = Y at h3
  omega

/-- A proper subgroup of `𝔽₂ⁿ` lies in a linear hyperplane `β^⊥`. -/
theorem exists_hyperplane {n : ℕ} {G : Finset (V n)} (hG : IsAddSubgroupFinset G) {x : V n}
    (hx : x ∉ G) : ∃ β : V n, β ≠ 0 ∧ ∀ g ∈ G, dotV β g = 0 := by
  let p : Submodule (ZMod 2) (V n) :=
    { carrier := ↑G
      add_mem' := fun ha hb => hG.2 _ ha _ hb
      zero_mem' := hG.1
      smul_mem' := fun c g hg => by
        rcases zmod2_cases c with rfl | rfl
        · rw [zero_smul]; exact hG.1
        · rw [one_smul]; exact hg }
  obtain ⟨f, hfx, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := p) hx inferInstance
  set β : V n := fun i => f (fun j => if i = j then 1 else 0)
  have hfβ : ∀ v, f v = dotV β v := by
    intro v
    rw [LinearMap.pi_apply_eq_sum_univ f v, dotV]
    refine sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, mul_comm]
  refine ⟨β, ?_, ?_⟩
  · intro hβ
    apply hfx
    rw [hfβ, hβ, dotV_zero_left]
  · intro g hg
    have : f g ∈ p.map f := Submodule.mem_map_of_mem (p := p) hg
    rw [hf, Submodule.mem_bot] at this
    rw [← hfβ]; exact this

theorem card_dot_eq_zero {n : ℕ} {β : V n} (hβ : β ≠ 0) :
    2 * ((univ : Finset (V n)).filter (fun v => dotV β v = 0)).card = 2 ^ n := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hβ
  have hz1 : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
  set e : V n := Pi.single i 1
  have he : dotV β e = 1 := by rw [dotV_comm, dotV_single]; exact hz1 _ hi
  have hne : ∀ c : ZMod 2, ¬ c = 0 ↔ c = 1 := by decide
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (V n))) (fun v => dotV β v = 0)
  simp only [hne] at h1
  have h2 : ((univ : Finset (V n)).filter (fun v => dotV β v = 0)).card =
      ((univ : Finset (V n)).filter (fun v => dotV β v = 1)).card := by
    refine card_equiv (Equiv.addRight e) (fun v => ?_)
    simp only [mem_filter, mem_univ, true_and, Equiv.coe_addRight, dotV_add_right, he]
    rcases zmod2_cases (dotV β v) with h | h <;> rw [h] <;> decide
  have hc : (univ : Finset (V n)).card = 2 ^ n := by simp
  omega

theorem two_pow_sub_le {m j : ℕ} (hj : m ≤ j) : 2 ^ m + j ≤ 2 ^ j + m := by
  induction j, hj using Nat.le_induction with
  | base => omega
  | succ j hj ih =>
    have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    rw [pow_succ]; omega

/-- Cosets of `C` meeting `E`, as `Finset`s. -/
def cosetsMeeting {n : ℕ} (C E : Finset (V n)) : Finset (Finset (V n)) :=
  E.image (fun e => C.image (· + e))

theorem card_translate {n : ℕ} (C : Finset (V n)) (e : V n) : (C.image (· + e)).card = C.card :=
  card_image_of_injective _ (add_left_injective e)

/-- **The quotient counting argument of Section 2**, without quotient types: a set of nonzero
vectors that spans (every subgroup containing it is everything) and meets every subgroup of
order at least `2^{m+1}` has at least `2^m - 1 + m` elements, where `n = 2m`. -/
theorem card_ge_of_span_of_hit {m : ℕ} {E : Finset (V (2 * m))} (h0 : (0 : V (2 * m)) ∉ E)
    (hspan : ∀ G : Finset (V (2 * m)), IsAddSubgroupFinset G → E ⊆ G → G = univ)
    (hhit : ∀ C : Finset (V (2 * m)), IsAddSubgroupFinset C → ∀ k, m + 1 ≤ k →
      C.card = 2 ^ k → ∃ v ∈ C, v ∈ E) :
    2 ^ m - 1 + m ≤ E.card := by
  have claim : ∀ f : ℕ, ∀ C : Finset (V (2 * m)), ∀ c : ℕ, IsAddSubgroupFinset C →
      C.card = 2 ^ c → Disjoint C E → (cosetsMeeting C E).card = f →
      2 ^ m - 1 + m ≤ f + c := by
    intro f
    induction f using Nat.strong_induction_on with
    | _ f ih =>
    intro C c hC hcard hdisj hf
    by_cases hA : ∃ x ∈ E, ∃ y ∈ E, x + y ∉ C ∧ ∀ e ∈ E, x + y + e ∉ C
    · obtain ⟨x, hx, y, hy, hxy, hall⟩ := hA
      set C' := C ∪ C.image (· + (x + y))
      have hC' : IsAddSubgroupFinset C' := by
        refine ⟨mem_union_left _ hC.1, ?_⟩
        intro a ha b hb
        simp only [C', mem_union, mem_image] at ha hb ⊢
        rcases ha with ha | ⟨a', ha', rfl⟩ <;> rcases hb with hb | ⟨b', hb', rfl⟩
        · exact Or.inl (hC.2 a ha b hb)
        · exact Or.inr ⟨a + b', hC.2 a ha b' hb', by abel⟩
        · exact Or.inr ⟨a' + b, hC.2 a' ha' b hb, by abel⟩
        · left
          rw [show a' + (x + y) + (b' + (x + y)) = a' + b' by
            rw [show a' + (x + y) + (b' + (x + y)) = a' + b' + ((x + y) + (x + y)) by abel, ZModModule.add_self,
              add_zero]]
          exact hC.2 a' ha' b' hb'
      have hdisjCw : Disjoint C (C.image (· + (x + y))) := by
        rw [disjoint_left]
        intro a ha ha'
        obtain ⟨b, hb, hab⟩ := mem_image.mp ha'
        apply hxy
        rw [show x + y = a + b by rw [← hab]; linear_combination (norm := char2)]
        exact hC.2 a ha b hb
      have hcard' : C'.card = 2 ^ (c + 1) := by
        rw [card_union_of_disjoint hdisjCw, card_translate, hcard, pow_succ]; ring
      have hdisj' : Disjoint C' E := by
        rw [disjoint_left]
        intro a ha haE
        simp only [C', mem_union, mem_image] at ha
        rcases ha with ha | ⟨b, hb, rfl⟩
        · exact disjoint_left.mp hdisj ha haE
        · apply hall _ haE
          rw [show x + y + (b + (x + y)) = b by
            rw [show x + y + (b + (x + y)) = b + ((x + y) + (x + y)) by abel, ZModModule.add_self, add_zero]]
          exact hb
      set φ : Finset (V (2 * m)) → Finset (V (2 * m)) := fun K => K ∪ K.image (· + (x + y))
      have hφ : ∀ e, C'.image (· + e) = φ (C.image (· + e)) := by
        intro e
        ext z
        simp only [C', φ, mem_image, mem_union]
        constructor
        · rintro ⟨a, ha | ⟨b, hb, rfl⟩, rfl⟩
          · exact Or.inl ⟨a, ha, rfl⟩
          · exact Or.inr ⟨b + e, ⟨b, hb, rfl⟩, by abel⟩
        · rintro (⟨a, ha, rfl⟩ | ⟨_, ⟨b, hb, rfl⟩, rfl⟩)
          · exact ⟨a, Or.inl ha, rfl⟩
          · exact ⟨b + (x + y), Or.inr ⟨b, hb, rfl⟩, by abel⟩
      have himg : cosetsMeeting C' E = (cosetsMeeting C E).image φ := by
        unfold cosetsMeeting
        rw [image_image]
        exact image_congr fun e _ => hφ e
      have hlt : (cosetsMeeting C' E).card < f := by
        rw [himg, ← hf]
        apply lt_of_le_of_ne card_image_le
        intro heq
        rw [card_image_iff] at heq
        have hxm : C.image (· + x) ∈ cosetsMeeting C E := mem_image_of_mem _ hx
        have hym : C.image (· + y) ∈ cosetsMeeting C E := mem_image_of_mem _ hy
        have hyx : C.image (· + y) = (C.image (· + x)).image (· + (x + y)) := by
          rw [image_image]
          exact image_congr fun a _ => by
            show a + y = a + x + (x + y)
            rw [show a + x + (x + y) = a + y + (x + x) by abel, ZModModule.add_self, add_zero]
        have hKK : ∀ K : Finset (V (2 * m)),
            (K.image (· + (x + y))).image (· + (x + y)) = K := by
          intro K
          ext z
          simp only [mem_image]
          constructor
          · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩
            rw [add_assoc, ZModModule.add_self, add_zero]; exact hb
          · intro hz
            exact ⟨z + (x + y), ⟨z, hz, rfl⟩, by rw [add_assoc, ZModModule.add_self, add_zero]⟩
        have hφeq : φ (C.image (· + x)) = φ (C.image (· + y)) := by
          simp only [φ]
          rw [hyx, hKK, union_comm]
        have hxy' := heq hxm hym hφeq
        apply hxy
        have hmem : x ∈ C.image (· + y) := by
          rw [← hxy']; exact mem_image.mpr ⟨0, hC.1, zero_add x⟩
        obtain ⟨a, ha, hax⟩ := mem_image.mp hmem
        rw [show x + y = a by rw [← hax]; linear_combination (norm := char2)]
        exact ha
      have := ih _ hlt C' (c + 1) hC' hcard' hdisj' rfl
      omega
    · push Not at hA
      set G := C ∪ (cosetsMeeting C E).biUnion id
      have hmemG : ∀ z, z ∈ G ↔ z ∈ C ∨ ∃ e ∈ E, ∃ a ∈ C, a + e = z := by
        intro z
        constructor
        · intro h
          rcases mem_union.mp h with h | h
          · exact Or.inl h
          obtain ⟨K, hK, hzK⟩ := mem_biUnion.mp h
          obtain ⟨e, he, rfl⟩ := mem_image.mp hK
          obtain ⟨a, ha, rfl⟩ := mem_image.mp hzK
          exact Or.inr ⟨e, he, a, ha, rfl⟩
        · rintro (h | ⟨e, he, a, ha, rfl⟩)
          · exact mem_union_left _ h
          · exact mem_union_right _
              (mem_biUnion.mpr ⟨_, mem_image_of_mem _ he, mem_image_of_mem _ ha⟩)
      have hG : IsAddSubgroupFinset G := by
        refine ⟨(hmemG 0).mpr (Or.inl hC.1), ?_⟩
        intro a ha b hb
        rw [hmemG] at ha hb ⊢
        rcases ha with ha | ⟨e₁, he₁, a₁, ha₁, rfl⟩ <;>
          rcases hb with hb | ⟨e₂, he₂, b₁, hb₁, rfl⟩
        · exact Or.inl (hC.2 a ha b hb)
        · exact Or.inr ⟨e₂, he₂, a + b₁, hC.2 a ha b₁ hb₁, by abel⟩
        · exact Or.inr ⟨e₁, he₁, a₁ + b, hC.2 a₁ ha₁ b hb, by abel⟩
        · by_cases h12 : e₁ + e₂ ∈ C
          · left
            rw [show a₁ + e₁ + (b₁ + e₂) = (a₁ + b₁) + (e₁ + e₂) by abel]
            exact hC.2 _ (hC.2 a₁ ha₁ b₁ hb₁) _ h12
          · obtain ⟨e, he, hec⟩ := hA e₁ he₁ e₂ he₂ h12
            right
            refine ⟨e, he, (a₁ + b₁) + (e₁ + e₂ + e), hC.2 _ (hC.2 a₁ ha₁ b₁ hb₁) _ hec, ?_⟩
            rw [show a₁ + b₁ + (e₁ + e₂ + e) + e = a₁ + b₁ + (e₁ + e₂) + (e + e) by abel,
              ZModModule.add_self, add_zero]
            abel
      have hEG : E ⊆ G := fun e he => (hmemG e).mpr (Or.inr ⟨e, he, 0, hC.1, zero_add e⟩)
      have hGu := hspan G hG hEG
      have hcardG : 2 ^ (2 * m) ≤ 2 ^ c * (1 + f) := by
        have h1 : (univ : Finset (V (2 * m))).card = 2 ^ (2 * m) := by simp
        rw [← h1, ← hGu]
        calc G.card ≤ C.card + ((cosetsMeeting C E).biUnion id).card := card_union_le _ _
          _ ≤ C.card + ∑ K ∈ cosetsMeeting C E, (id K).card :=
              Nat.add_le_add_left card_biUnion_le _
          _ = 2 ^ c * (1 + f) := by
              have hsumK : ∑ K ∈ cosetsMeeting C E, (id K).card = f * 2 ^ c := by
                rw [sum_congr rfl (g := fun _ => 2 ^ c) (fun K hK => by
                  obtain ⟨e, -, rfl⟩ := mem_image.mp hK
                  rw [id_eq, card_translate, hcard]), sum_const, smul_eq_mul, hf]
              rw [hsumK, hcard]; ring
      have hcm : c ≤ m := by
        by_contra hlt
        obtain ⟨v, hvC, hvE⟩ := hhit C hC c (by omega) hcard
        exact disjoint_left.mp hdisj hvC hvE
      have hj : 2 ^ (2 * m - c) ≤ 1 + f := by
        have : 2 ^ (2 * m) = 2 ^ c * 2 ^ (2 * m - c) := by rw [← pow_add]; congr 1; omega
        rw [this] at hcardG
        exact Nat.le_of_mul_le_mul_left hcardG (by positivity)
      have := two_pow_sub_le (m := m) (j := 2 * m - c) (by omega)
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
  have h := claim E.card {0} 0 ⟨mem_singleton_self 0, fun a ha b hb => by
      rw [mem_singleton] at ha hb ⊢; rw [ha, hb, add_zero]⟩ (by simp)
    (by rw [disjoint_singleton_left]; exact h0) (by
      unfold cosetsMeeting
      rw [card_image_of_injective]
      intro a b hab
      have hab' : ({0} : Finset (V (2 * m))).image (· + a) =
          ({0} : Finset (V (2 * m))).image (· + b) := hab
      have : a ∈ ({0} : Finset (V (2 * m))).image (· + b) := by
        rw [← hab']; exact mem_image.mpr ⟨0, mem_singleton_self 0, zero_add a⟩
      obtain ⟨z, hz, hzb⟩ := mem_image.mp this
      rw [mem_singleton] at hz
      rw [← hzb, hz, zero_add])
  omega

/-- **Theorem 2.** Let `n = 2m ≥ 4` and `F` APN on `𝔽₂ⁿ`. Write `E` for the nonzero masks whose
components are not bent.
1. `E` affinely spans `𝔽₂ⁿ`: it lies in no affine hyperplane `{v : β·v = c}` with `β ≠ 0`.
2. `|E| ≥ 2^m - 1 + m`.
3. At most `2ⁿ - 2^m - m` nonzero masks give bent components.
4. No affine hyperplane consists entirely of nonzero masks with bent components. -/
theorem theorem2 {m : ℕ} (hm : 2 ≤ m) {F : V (2 * m) → V (2 * m)} (hF : IsAPN F) :
    (∀ β : V (2 * m), β ≠ 0 → ∀ c : ZMod 2, ∃ v, v ≠ 0 ∧ ¬ IsBent F v ∧ dotV β v ≠ c) ∧
    2 ^ m - 1 + m ≤ ((univ : Finset (V (2 * m))).filter (fun v => v ≠ 0 ∧ ¬ IsBent F v)).card ∧
    ((univ : Finset (V (2 * m))).filter (fun v => v ≠ 0 ∧ IsBent F v)).card ≤
      2 ^ (2 * m) - 2 ^ m - m ∧
    (∀ β : V (2 * m), β ≠ 0 → ∀ c : ZMod 2, ∃ v, dotV β v = c ∧ ¬ (v ≠ 0 ∧ IsBent F v)) := by
  set E := (univ : Finset (V (2 * m))).filter (fun v => v ≠ 0 ∧ ¬ IsBent F v)
  have hlin := fun β (hβ : β ≠ 0) => exists_nonbent_dot_one (by omega) hF hβ
  have hhit : ∀ C : Finset (V (2 * m)), IsAddSubgroupFinset C → ∀ k, m + 1 ≤ k →
      C.card = 2 ^ k → ∃ v ∈ C, v ∈ E := by
    intro C hC k hk hcard
    obtain ⟨v, hvC, hv0, hvb⟩ := exists_nonbent_of_subgroup (by omega) F hC hk hcard
    exact ⟨v, hvC, mem_filter.mpr ⟨mem_univ _, hv0, hvb⟩⟩
  have haff : ∀ β : V (2 * m), β ≠ 0 → ∀ c : ZMod 2,
      ∃ v, v ≠ 0 ∧ ¬ IsBent F v ∧ dotV β v ≠ c := by
    intro β hβ c
    rcases zmod2_cases c with rfl | rfl
    · obtain ⟨v, hv0, hvb, hv1⟩ := hlin β hβ
      exact ⟨v, hv0, hvb, by rw [hv1]; decide⟩
    · set U := (univ : Finset (V (2 * m))).filter (fun v => dotV β v = 0)
      have hU : IsAddSubgroupFinset U := by
        refine ⟨mem_filter.mpr ⟨mem_univ _, dotV_zero_right β⟩, ?_⟩
        intro a ha b hb
        rw [mem_filter] at ha hb ⊢
        exact ⟨mem_univ _, by rw [dotV_add_right, ha.2, hb.2, add_zero]⟩
      have hcU : U.card = 2 ^ (2 * m - 1) := by
        have h := card_dot_eq_zero hβ
        change 2 * U.card = _ at h
        have : (2 : ℕ) ^ (2 * m) = 2 * 2 ^ (2 * m - 1) := by
          rw [← pow_succ']; congr 1; omega
        omega
      obtain ⟨v, hvU, hv0, hvb⟩ := exists_nonbent_of_subgroup (by omega) F hU
        (k := 2 * m - 1) (by omega) hcU
      refine ⟨v, hv0, hvb, ?_⟩
      rw [(mem_filter.mp hvU).2]; decide
  have hspan : ∀ G : Finset (V (2 * m)), IsAddSubgroupFinset G → E ⊆ G → G = univ := by
    intro G hG hEG
    by_contra hne
    obtain ⟨x, hx⟩ : ∃ x, x ∉ G := by
      by_contra h; push Not at h; exact hne (eq_univ_iff_forall.mpr h)
    obtain ⟨β, hβ, hβG⟩ := exists_hyperplane hG hx
    obtain ⟨v, hv0, hvb, hv1⟩ := hlin β hβ
    have := hβG v (hEG (mem_filter.mpr ⟨mem_univ _, hv0, hvb⟩))
    rw [hv1] at this
    exact absurd this (by decide)
  have hcount : 2 ^ m - 1 + m ≤ E.card :=
    card_ge_of_span_of_hit (by simp [E]) hspan hhit
  refine ⟨haff, hcount, ?_, ?_⟩
  · have h1 := card_filter_add_card_filter_not
      (s := (univ : Finset (V (2 * m))).filter (fun v => v ≠ 0)) (fun v => IsBent F v)
    simp only [filter_filter] at h1
    have h2 : ((univ : Finset (V (2 * m))).filter (fun v => v ≠ 0)).card = 2 ^ (2 * m) - 1 := by
      rw [filter_ne', card_erase_of_mem (mem_univ _)]; simp
    change _ + E.card = _ at h1
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  · intro β hβ c
    obtain ⟨v, hv0, hvb, hvc⟩ := haff β hβ (c + 1)
    have hz : ∀ a b : ZMod 2, a ≠ b + 1 → a = b := by decide
    exact ⟨v, hz _ _ hvc, fun h => hvb h.2⟩

/-- Multiplication in `𝔽₁₆ = 𝔽₂[α]/(α⁴ + α + 1)`, in coordinates for `1, α, α², α³`. -/
def mul16 (a b : V 4) : V 4 :=
  ![a 0 * b 0 + (a 1 * b 3 + a 2 * b 2 + a 3 * b 1),
    a 0 * b 1 + a 1 * b 0 + (a 1 * b 3 + a 2 * b 2 + a 3 * b 1) + (a 2 * b 3 + a 3 * b 2),
    a 0 * b 2 + a 1 * b 1 + a 2 * b 0 + (a 2 * b 3 + a 3 * b 2) + a 3 * b 3,
    a 0 * b 3 + a 1 * b 2 + a 2 * b 1 + a 3 * b 0 + a 3 * b 3]

/-- The cube map `x ↦ x³` of `𝔽₁₆`. -/
def cube16 (x : V 4) : V 4 := mul16 x (mul16 x x)

/-- **Sharpness of Theorem 2** (`m = 2`): the cube map of `𝔽₁₆` is APN and has exactly
`10 = 2⁴ - 2² - 2` nonzero masks with bent components. -/
theorem theorem2_cube_sharp :
    IsAPN cube16 ∧
      ((univ : Finset (V 4)).filter (fun v => v ≠ 0 ∧ IsBent cube16 v)).card = 2 ^ 4 - 2 ^ 2 - 2 := by
  refine ⟨?_, ?_⟩
  · unfold IsAPN
    decide +kernel
  · decide +kernel

end Bent

end CarletAPNLinearStructures

#print axioms CarletAPNLinearStructures.theorem2
#print axioms CarletAPNLinearStructures.theorem2_cube_sharp
#print axioms CarletAPNLinearStructures.theorem3
#print axioms CarletAPNLinearStructures.theorem3_vertical_six
#print axioms CarletAPNLinearStructures.theorem3_odd
#print axioms CarletAPNLinearStructures.theorem3_even_of_sum_eq_zero
#print axioms CarletAPNLinearStructures.theorem3_of_odd_or_sum_eq_zero
#print axioms CarletAPNLinearStructures.theorem3_cube_sharp

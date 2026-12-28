import Conjectures.AbelianMinimumCovers.ProductBound
import Mathlib.FieldTheory.Finite.Basic

/-!
# Products of a cyclic and an elementary abelian group of the same order

Let `G` be a finite `p`-group of order at most `p ^ (2 * m - 1)` with an element `x` of order `p ^ m`
and an elementary abelian subgroup `E` of order `p ^ m`.

* For odd `p` and `m ≥ 4` the group `G` has no subgroup `C_{p^2} × C_{p^2}`.
* For `p = 2` and `m = 5` the group `G` has no subgroup `C_8 × C_4`.

The second statement is the case `m = 5` of Theorem 2 in the written proof. The first one replaces
the theorem of Konvisser and Jonah that the written proof cites for odd `p` and `m ≤ 5`.
-/

namespace AbelianMinimumCovers

open Subgroup

universe u

variable {G : Type u} [Group G] {p : ℕ}

/-- The situation of this file. -/
structure Tight (p m : ℕ) (x : G) (E : Subgroup G) : Prop where
  hG : IsPGroup p G
  hm : 4 ≤ m
  hpm : m < p ^ (m - 2)
  hx : orderOf x = p ^ m
  hE : IsElementary p E
  hEc : Nat.card E = p ^ m
  hcard : Nat.card G ≤ p ^ (2 * m - 1)

namespace Tight

variable [Fact p.Prime] [Finite G] {m : ℕ} {x : G} {E : Subgroup G}

omit [Fact p.Prime] [Finite G] in
lemma core (_ : Tight p m x E) : IsElementary p E → IsElementary p E.normalCore := fun h =>
  ⟨fun e he => h.pow_eq e (normalCore_le E he),
    fun a ha b hb => h.comm a (normalCore_le E ha) b (normalCore_le E hb)⟩

lemma gen (h : Tight p m x E) (g : G) : ∃ i : ℕ, ∃ e ∈ E, g = x ^ i * e :=
  exists_pow_mul (by have := h.hm; omega) h.hx h.hE h.hEc h.hcard g

omit [Finite G] in
lemma dvd_of_pow_mem (h : Tight p m x E) {i : ℕ} (hi : x ^ i ∈ E) : p ^ (m - 1) ∣ i := by
  have hp := (Fact.out (p := p.Prime)).pos
  have h1 := h.hE.pow_eq _ hi
  rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, h.hx] at h1
  have hm := h.hm
  obtain ⟨n, hn⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  subst hn
  rw [pow_succ] at h1
  exact Nat.dvd_of_mul_dvd_mul_right hp h1

lemma pow_mem_core (h : Tight p m x E) {i : ℕ} (hi : p ^ (m - 1) ∣ i) : x ^ i ∈ E.normalCore := by
  have hp := (Fact.out (p := p.Prime)).pos
  have hm := h.hm
  have hz : x ^ p ^ (m - 1) ∈ E := by
    obtain ⟨n, hn0, hn, hnE⟩ := E.exists_pow_mem_of_index_ne_zero FiniteIndex.index_ne_zero x
    have h1 : E.index ≤ p ^ (m - 1) := by
      have := h.hcard
      rw [← E.card_mul_index, h.hEc, show 2 * m - 1 = m + (m - 1) by omega, pow_add] at this
      exact Nat.le_of_mul_le_mul_left this (pow_pos hp m)
    have h2 := Nat.le_of_dvd hn0 (h.dvd_of_pow_mem hnE)
    rwa [show n = p ^ (m - 1) by omega] at hnE
  have hcore : x ^ p ^ (m - 1) ∈ E.normalCore := by
    intro b
    obtain ⟨j, e, he, rfl⟩ := h.gen b
    have : x ^ j * e * x ^ p ^ (m - 1) * (x ^ j * e)⁻¹ = x ^ p ^ (m - 1) := by
      rw [mul_assoc (x ^ j), h.hE.comm _ he _ hz, ← mul_assoc, ← pow_add, add_comm, pow_add]
      group
    rwa [this]
  obtain ⟨c, rfl⟩ := hi
  rw [pow_mul]
  exact pow_mem hcore c

omit [Fact p.Prime] [Finite G] in
lemma mul_mem_core_of_conj {t k : G} (hk : k ∈ E.normalCore)
    (hgen : ∀ g : G, ∃ i : ℕ, ∃ e ∈ E, g = x ^ i * e) (hE : IsElementary p E) (ht : t ∈ E)
    (h : t⁻¹ * x * t = x * k) : t ∈ E.normalCore := by
  have key : ∀ i : ℕ, ∃ l ∈ E.normalCore, x ^ i * t * (x ^ i)⁻¹ = t * l := by
    intro i
    induction i with
    | zero => exact ⟨1, one_mem _, by simp⟩
    | succ i ih =>
      obtain ⟨l, hl, hl'⟩ := ih
      refine ⟨x * k * x⁻¹ * (x * l * x⁻¹), mul_mem (E.normalCore_normal.conj_mem k hk x)
        (E.normalCore_normal.conj_mem l hl x), ?_⟩
      have e1 : x * t * x⁻¹ = t * (x * k * x⁻¹) := by
        rw [← mul_assoc, ← h]; group
      calc x ^ (i + 1) * t * (x ^ (i + 1))⁻¹ = x * (x ^ i * t * (x ^ i)⁻¹) * x⁻¹ := by
            rw [pow_succ']; group
        _ = x * t * x⁻¹ * (x * l * x⁻¹) := by rw [hl']; group
        _ = _ := by rw [e1]; group
  intro b
  obtain ⟨j, e, he, rfl⟩ := hgen b
  obtain ⟨l, hl, hl'⟩ := key j
  have : x ^ j * e * t * (x ^ j * e)⁻¹ = t * l := by
    rw [← hl', mul_assoc (x ^ j), hE.comm e he t ht]; group
  rw [this]
  exact mul_mem ht (normalCore_le E hl)

/-- An element of `E` that sends `x` to `x ^ e` modulo the core of `E`, where `e ≡ 1` modulo
`p ^ (m - 2)`, lies in the core. -/
lemma mem_core_of_modEq (h : Tight p m x E) {t k : G} {e : ℕ} (ht : t ∈ E)
    (hk : k ∈ E.normalCore) (hconj : t⁻¹ * x * t = x ^ e * k) (he : e ≡ 1 [MOD p ^ (m - 2)]) :
    t ∈ E.normalCore := by
  have hp := Fact.out (p := p.Prime)
  have hm := h.hm
  have hK := h.core h.hE
  have hKc : Nat.card E.normalCore ≤ p ^ m := by
    rw [← h.hEc]; exact Nat.le_of_dvd Nat.card_pos (card_dvd_of_le (normalCore_le E))
  have hcoset : ∀ g : G, ∀ k ∈ E.normalCore, (g * k) ^ p ^ (m - 2) = g ^ p ^ (m - 2) :=
    fun g k hk => mul_pow_eq_pow h.hG E.normalCore_normal hK hKc h.hpm g hk
  -- `u` commutes with the core and with `t`
  obtain ⟨u, hu⟩ : ∃ u, u = x ^ p ^ (m - 2) := ⟨_, rfl⟩
  have huk : ∀ k ∈ E.normalCore, Commute u k := by
    intro k hk
    have h1 := hcoset x (x⁻¹ * k * x * k⁻¹) (mul_mem (by
      simpa using E.normalCore_normal.conj_mem k hk x⁻¹) (inv_mem hk))
    rw [show x * (x⁻¹ * k * x * k⁻¹) = k * x * k⁻¹ by group, conj_pow, ← hu] at h1
    exact (mul_inv_eq_iff_eq_mul.1 h1).symm
  obtain ⟨a, ha⟩ : ∃ a, e = 1 + p ^ (m - 2) * a := by
    have h1 : 1 < p ^ (m - 2) := Nat.one_lt_pow (by omega) hp.one_lt
    have he1 : 1 ≤ e := by
      rcases Nat.eq_zero_or_pos e with rfl | h0
      · have := (Nat.modEq_iff_dvd' (by omega : 0 ≤ 1)).1 he
        rw [Nat.dvd_one] at this
        omega
      · exact h0
    obtain ⟨a, ha⟩ := (Nat.modEq_iff_dvd' he1).1 he.symm
    exact ⟨a, by omega⟩
  have hxe : x ^ e = x * u ^ a := by rw [ha, pow_add, pow_one, pow_mul, hu]
  have huu : u ^ p ^ (m - 2) = 1 := by
    rw [hu, ← pow_mul, ← pow_add, ← orderOf_dvd_iff_pow_eq_one, h.hx]
    exact pow_dvd_pow p (by omega)
  have htu : t⁻¹ * u * t = u := by
    have h1 : t⁻¹ * u * t = (t⁻¹ * x * t) ^ p ^ (m - 2) := by
      have := conj_pow (i := p ^ (m - 2)) (a := t⁻¹) (b := x)
      rw [inv_inv] at this
      rw [this, hu]
    have hxu : Commute x (u ^ a) := by rw [hu]; exact ((Commute.refl x).pow_right _).pow_right _
    rw [h1, hconj, hcoset _ k hk, hxe, hxu.mul_pow, ← hu, ← pow_mul, mul_comm a, pow_mul, huu]
    simp
  have htk : t * k = k * t := h.hE.comm t ht k (normalCore_le E hk)
  have hut : Commute u t := by
    have : u * t = t * u := by
      calc u * t = t * (t⁻¹ * u * t) := by group
        _ = t * u := by rw [htu]
    exact this
  have hiter : ∀ j : ℕ, (t ^ j)⁻¹ * x * t ^ j = x * (u ^ (a * j) * k ^ j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have c1 : Commute t (u ^ (a * j) * k ^ j) :=
        ((hut.symm).pow_right _).mul_right (Commute.pow_right htk _)
      have c2 : Commute k (u ^ (a * j)) := ((huk k hk).symm).pow_right _
      calc (t ^ (j + 1))⁻¹ * x * t ^ (j + 1) = t⁻¹ * ((t ^ j)⁻¹ * x * t ^ j) * t := by
            rw [pow_succ]; group
        _ = t⁻¹ * x * (u ^ (a * j) * k ^ j * t) := by rw [ih]; group
        _ = t⁻¹ * x * t * (u ^ (a * j) * k ^ j) := by rw [← c1.eq]; group
        _ = x * u ^ a * (k * u ^ (a * j)) * k ^ j := by rw [hconj, hxe]; group
        _ = x * (u ^ (a * (j + 1)) * k ^ (j + 1)) := by
            rw [c2.eq, mul_add, mul_one, add_comm, pow_add, pow_succ' k]; group
  have hup : u ^ (a * p) = 1 := by
    have h1 := hiter p
    rw [h.hE.pow_eq t ht, hK.pow_eq k hk] at h1
    simpa using h1
  have hpa : x ^ (p ^ (m - 2) * a) ∈ E.normalCore := by
    apply h.pow_mem_core
    rw [hu, ← pow_mul, ← orderOf_dvd_iff_pow_eq_one, h.hx] at hup
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    rw [show n + 2 - 1 = n + 1 by omega]
    rw [show n + 2 - 2 = n by omega] at hup ⊢
    rw [show n + 2 = n + 1 + 1 by ring, pow_succ, ← mul_assoc] at hup
    exact Nat.dvd_of_mul_dvd_mul_right hp.pos hup
  refine mul_mem_core_of_conj (x := x) (k := x ^ (p ^ (m - 2) * a) * k) (mul_mem hpa hk) h.gen h.hE
    ht ?_
  rw [hconj, ha, pow_add, pow_one, mul_assoc]

omit [Finite G] in
/-- The exponents of the action of elements of `E` have `p`-th power `1` modulo `p ^ (m - 1)`. -/
lemma pow_modEq (h : Tight p m x E) {t k : G} {e : ℕ} (ht : t ∈ E)
    (hk : k ∈ E.normalCore) (hconj : t⁻¹ * x * t = x ^ e * k) : e ^ p ≡ 1 [MOD p ^ (m - 1)] := by
  have hp := Fact.out (p := p.Prime)
  have hm := h.hm
  have hKn := E.normalCore_normal
  let q := QuotientGroup.mk' E.normalCore
  have hq : ∀ g, q g = 1 ↔ g ∈ E.normalCore := fun g => QuotientGroup.eq_one_iff g
  have h1 : (q t)⁻¹ * q x * q t = q x ^ e := by
    have := congrArg q hconj
    simpa [(hq k).2 hk] using this
  have h2 : ∀ j : ℕ, (q t ^ j)⁻¹ * q x * q t ^ j = q x ^ e ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc (q t ^ (j + 1))⁻¹ * q x * q t ^ (j + 1)
          = (q t)⁻¹ * ((q t ^ j)⁻¹ * q x * q t ^ j) * q t := by rw [pow_succ]; group
        _ = ((q t)⁻¹ * q x * q t) ^ e ^ j := by
            have := conj_pow (i := e ^ j) (a := (q t)⁻¹) (b := q x)
            rw [inv_inv] at this
            rw [ih, this]
        _ = _ := by rw [h1, ← pow_mul, pow_succ']
  have h3 := h2 p
  rw [← map_pow, h.hE.pow_eq t ht, map_one] at h3
  simp only [inv_one, one_mul, mul_one] at h3
  have h4 : x⁻¹ * x ^ e ^ p ∈ E.normalCore := by
    rw [← hq, map_mul, map_inv, map_pow, ← h3]; simp
  have h5 := h.hE.pow_eq _ (normalCore_le E h4)
  have hc : Commute x⁻¹ (x ^ e ^ p) := ((Commute.refl x).inv_left).pow_right _
  rw [hc.mul_pow, inv_pow, inv_mul_eq_one, ← pow_mul, pow_eq_pow_iff_modEq, h.hx] at h5
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have h6 : e ^ p * p ≡ 1 * p [MOD p ^ n * p] := by rw [one_mul, ← pow_succ]; exact h5.symm
  exact Nat.ModEq.mul_right_cancel' hp.ne_zero h6

/-- A proper subgroup that contains `x` and the core of `E` is normalized by an element of `E`
outside of it. -/
lemma exists_normalizing (h : Tight p m x E) {L : Subgroup G} (hxL : x ∈ L) (hL : L ≠ ⊤) :
    ∃ t ∈ E, t ∉ L ∧ t⁻¹ * x * t ∈ L ∧ ∀ g ∈ L, t⁻¹ * g * t ∈ L := by
  have := h.hG.isNilpotent
  obtain ⟨g, hg, hgL⟩ := IsConcreteLE.exists_of_lt
    (Group.normalizerCondition_of_isNilpotent (G := G) L (lt_top_iff_ne_top.2 hL))
  obtain ⟨i, t, ht, rfl⟩ := h.gen g
  have htn : t ∈ normalizer (L : Set G) := by
    have := mul_mem (inv_mem (le_normalizer (pow_mem hxL i))) hg
    simpa using this
  have hall : ∀ g ∈ L, t⁻¹ * g * t ∈ L := fun g hg => by
    have := (mem_normalizer_iff.1 (inv_mem htn) g).1 hg
    simpa using this
  exact ⟨t, ht, fun h' => hgL (mul_mem (pow_mem hxL i) h'), hall x hxL, hall⟩

lemma mem_sup_core {g : G} (hg : g ∈ zpowers x ⊔ E.normalCore) :
    ∃ i : ℕ, ∃ k ∈ E.normalCore, g = x ^ i * k := by
  have := E.normalCore_normal
  obtain ⟨y, hy, k, hk, rfl⟩ := mem_sup_of_normal_right.1 hg
  obtain ⟨i, rfl⟩ := mem_powers_iff_mem_zpowers.2 hy
  exact ⟨i, k, hk, rfl⟩

lemma sup_core_ne_top (h : Tight p m x E) (hE : E.normalCore ≠ E) :
    zpowers x ⊔ E.normalCore ≠ ⊤ := by
  intro htop
  refine hE (le_antisymm (normalCore_le E) fun e he => ?_)
  obtain ⟨i, k, hk, rfl⟩ := mem_sup_core (x := x) (E := E) (htop ▸ mem_top e)
  have : x ^ i ∈ E := by simpa using mul_mem he (inv_mem (normalCore_le E hk))
  exact mul_mem (h.pow_mem_core (h.dvd_of_pow_mem this)) hk

end Tight

/-- Two commuting elements whose images modulo an elementary abelian normal subgroup are powers of
one element of a `p`-group: one of the two `p`-th powers is a power of the other. -/
lemma pow_dependent [Fact p.Prime] {K : Subgroup G} (hKn : K.Normal)
    (hK : ∀ k ∈ K, k ^ p = 1) {x a b : G} {m i j : ℕ} (hx : x ^ p ^ m = 1) (hab : Commute a b)
    (ha : (a : G ⧸ K) = (x : G ⧸ K) ^ i) (hb : (b : G ⧸ K) = (x : G ⧸ K) ^ j) :
    (∃ n : ℕ, b ^ p = a ^ (n * p)) ∨ ∃ n : ℕ, a ^ p = b ^ (n * p) := by
  have hp := Fact.out (p := p.Prime)
  have key : ∀ (a b : G) (i j : ℕ), Commute a b → (a : G ⧸ K) = (x : G ⧸ K) ^ i →
      (b : G ⧸ K) = (x : G ⧸ K) ^ j → Nat.gcd i (p ^ m) ∣ j → ∃ n : ℕ, b ^ p = a ^ (n * p) := by
    intro a b i j hab ha hb hd
    obtain ⟨c, hc⟩ := hd
    obtain ⟨n, hn⟩ : ∃ n : ℕ, i * n ≡ Nat.gcd i (p ^ m) [MOD p ^ m] := by
      have hpos : 0 < p ^ m := pow_pos hp.pos m
      have h1 := Nat.gcd_eq_gcd_ab i (p ^ m)
      refine ⟨(Nat.gcdA i (p ^ m) % (p ^ m : ℕ)).toNat, ?_⟩
      rw [← Int.natCast_modEq_iff]
      push_cast
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hpos.ne'))]
      have h2 : (i : ℤ) * (Nat.gcdA i (p ^ m) % (p ^ m : ℕ)) ≡ i * Nat.gcdA i (p ^ m)
          [ZMOD (p ^ m : ℕ)] := (Int.mod_modEq _ _).mul_left _
      push_cast at h2 h1
      refine h2.trans ?_
      rw [h1]
      exact (Int.modEq_iff_dvd.2 ⟨Nat.gcdB i (p ^ m), by ring⟩)
    refine ⟨n * c, ?_⟩
    have hx' : (x : G ⧸ K) ^ p ^ m = 1 := by rw [← QuotientGroup.mk_pow, hx]; rfl
    have h1 : (b : G ⧸ K) = ((a ^ (n * c) : G) : G ⧸ K) := by
      rw [QuotientGroup.mk_pow, ha, hb, ← pow_mul, pow_eq_pow_iff_modEq]
      have h2 : j ≡ i * (n * c) [MOD p ^ m] := by
        rw [hc, ← mul_assoc]; exact (hn.mul_right c).symm
      exact h2.of_dvd (orderOf_dvd_of_pow_eq_one hx')
    have h2 := hK _ (QuotientGroup.eq.1 h1)
    rw [((hab.symm.pow_right _).inv_left).mul_pow, inv_pow, inv_mul_eq_one, ← pow_mul] at h2
    exact h2
  have hdiv : Nat.gcd i (p ^ m) ∣ Nat.gcd j (p ^ m) ∨ Nat.gcd j (p ^ m) ∣ Nat.gcd i (p ^ m) := by
    obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow hp).1 (Nat.gcd_dvd_right i (p ^ m))
    obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow hp).1 (Nat.gcd_dvd_right j (p ^ m))
    rw [hr, hs]
    exact (le_total r s).imp (pow_dvd_pow p) (pow_dvd_pow p)
  rcases hdiv with h | h
  · exact Or.inl (key a b i j hab ha hb (h.trans (Nat.gcd_dvd_left _ _)))
  · exact Or.inr (key b a j i hab.symm hb ha (h.trans (Nat.gcd_dvd_left _ _)))

lemma modEq_one_of_pow [Fact p.Prime] (hodd : p ≠ 2) {e n : ℕ} (hn : 1 ≤ n)
    (h : e ^ p ≡ 1 [MOD p ^ (n + 1)]) : e ≡ 1 [MOD p ^ n] := by
  have hp := Fact.out (p := p.Prime)
  have h1 : e ≡ 1 [MOD p] := by
    have h2 : e ^ p ≡ 1 [MOD p] := h.of_dvd (dvd_pow_self p (by omega))
    rw [← ZMod.natCast_eq_natCast_iff] at h2 ⊢
    push_cast at h2 ⊢
    rwa [ZMod.pow_card] at h2
  have h3 : (p : ℤ) ∣ (e : ℤ) - 1 := by
    have := (Int.natCast_modEq_iff.2 h1).symm.dvd
    simpa using this
  have h4 : ¬(p : ℤ) ∣ (e : ℤ) := fun h5 => by
    have := dvd_sub h5 h3
    rw [sub_sub_cancel] at this
    exact hp.one_lt.ne' (Nat.dvd_one.1 (by exact_mod_cast this))
  have h5 := Int.emultiplicity_pow_sub_pow hp (hp.odd_of_ne_two hodd) h3 h4 p
  have h6 : ((p : ℤ) ^ (n + 1)) ∣ (e : ℤ) ^ p - 1 ^ p := by
    have := (Int.natCast_modEq_iff.2 h).symm.dvd
    rw [one_pow]
    exact_mod_cast this
  have h7 := le_emultiplicity_of_pow_dvd h6
  have h8 : emultiplicity p p = 1 := by
    have := (Nat.finiteMultiplicity_iff.2 ⟨hp.ne_one, hp.pos⟩).emultiplicity_self
    exact this
  rw [h5, h8] at h7
  have h9 : ((n : ℕ) : ℕ∞) ≤ emultiplicity (p : ℤ) ((e : ℤ) - 1) := by
    have h10 : ((n : ℕ) : ℕ∞) + 1 ≤ emultiplicity (p : ℤ) ((e : ℤ) - 1) + 1 := by exact_mod_cast h7
    exact (ENat.add_le_add_iff_right (by simp)).1 h10
  have h11 := pow_dvd_of_le_emultiplicity h9
  refine (Int.natCast_modEq_iff.1 (Int.modEq_iff_dvd.2 ?_)).symm
  exact_mod_cast h11

/-- **Odd primes.** Under the hypotheses of `Tight` with `p` odd, any two commuting elements have
dependent `p`-th powers. In particular `G` has no subgroup `C_{p^2} × C_{p^2}`. -/
theorem Tight.odd [Fact p.Prime] [Finite G] {m : ℕ} {x : G} {E : Subgroup G}
    (h : Tight p m x E) (hodd : p ≠ 2) {a b : G} (hab : Commute a b) :
    (∃ n : ℕ, b ^ p = a ^ (n * p)) ∨ ∃ n : ℕ, a ^ p = b ^ (n * p) := by
  have hm := h.hm
  have hKn := E.normalCore_normal
  have hEK : E.normalCore = E := by
    by_contra hne
    obtain ⟨t, ht, htL, hconj, -⟩ :=
      h.exists_normalizing (mem_sup_left (mem_zpowers x)) (h.sup_core_ne_top hne)
    obtain ⟨e, k, hk, hek⟩ := Tight.mem_sup_core hconj
    have h1 := h.pow_modEq ht hk hek
    rw [show m - 1 = m - 2 + 1 by omega] at h1
    exact htL (mem_sup_right (h.mem_core_of_modEq ht hk hek (modEq_one_of_pow hodd (by omega) h1)))
  have hq : ∀ g : G, ∃ i : ℕ, (g : G ⧸ E.normalCore) = (x : G ⧸ E.normalCore) ^ i := by
    intro g
    obtain ⟨i, e, he, rfl⟩ := h.gen g
    refine ⟨i, ?_⟩
    rw [← QuotientGroup.mk_pow, eq_comm, QuotientGroup.eq, hEK]
    simpa using he
  obtain ⟨i, hi⟩ := hq a
  obtain ⟨j, hj⟩ := hq b
  exact pow_dependent hKn (h.core h.hE).pow_eq (by rw [← h.hx]; exact pow_orderOf_eq_one x) hab hi hj

/-- For `p = 2` and `m = 5` there is an element `t ∈ E` that sends `x` to `x ^ e` modulo the core of
`E` with `e ≡ 7` modulo `8`, and `G` is generated by `x`, `t` and the core, unless `E` is normal. -/
lemma Tight.two_structure [Finite G] {x : G} {E : Subgroup G} (h : Tight 2 5 x E)
    (hne : E.normalCore ≠ E) :
    ∃ t ∈ E, ∃ e : ℕ, ∃ k ∈ E.normalCore, t⁻¹ * x * t = x ^ e * k ∧ e % 8 = 7 ∧
      ∀ g : G, (∃ i : ℕ, ∃ k ∈ E.normalCore, g = x ^ i * k) ∨
        ∃ i : ℕ, ∃ k ∈ E.normalCore, g * t = x ^ i * k := by
  have hKn := E.normalCore_normal
  let q := QuotientGroup.mk' E.normalCore
  have hq : ∀ g, q g = 1 ↔ g ∈ E.normalCore := fun g => QuotientGroup.eq_one_iff g
  set L := zpowers x ⊔ E.normalCore with hL
  have hxL : x ∈ L := mem_sup_left (mem_zpowers x)
  have hexp : ∀ {t k : G} {e : ℕ}, t ∈ E → k ∈ E.normalCore → t⁻¹ * x * t = x ^ e * k →
      t ∉ E.normalCore → e % 8 = 7 := by
    intro t k e ht hk hek htK
    have h1 := h.pow_modEq ht hk hek
    have h2 : ¬e ≡ 1 [MOD 2 ^ (5 - 2)] := fun h2 => htK (h.mem_core_of_modEq ht hk hek h2)
    norm_num [Nat.ModEq] at h1 h2
    have h3 : e % 16 < 16 := Nat.mod_lt _ (by norm_num)
    rw [Nat.pow_mod] at h1
    have h4 : e % 8 = e % 16 % 8 := by omega
    rw [h4] at h2 ⊢
    generalize e % 16 = r at *
    interval_cases r <;> simp_all
  obtain ⟨t, ht, htL, hconj, hall⟩ := h.exists_normalizing hxL (h.sup_core_ne_top hne)
  obtain ⟨e, k, hk, hek⟩ := Tight.mem_sup_core hconj
  have he := hexp ht hk hek (fun h' => htL (mem_sup_right h'))
  refine ⟨t, ht, e, k, hk, hek, he, ?_⟩
  have htt : t * t = 1 := by rw [← pow_two]; exact h.hE.pow_eq t ht
  have hti : t⁻¹ = t := inv_eq_of_mul_eq_one_right htt
  have hall' : ∀ g ∈ L, t * g * t ∈ L := fun g hg => by simpa [hti] using hall g hg
  let S : Subgroup G :=
    { carrier := {g | g ∈ L ∨ g * t ∈ L}
      one_mem' := Or.inl (one_mem _)
      mul_mem' := by
        rintro a b (ha | ha) (hb | hb)
        · exact Or.inl (mul_mem ha hb)
        · exact Or.inr (by rw [mul_assoc]; exact mul_mem ha hb)
        · refine Or.inr ?_
          have := mul_mem ha (hall' b hb)
          rwa [show a * t * (t * b * t) = a * (t * t) * b * t by group, htt, mul_one] at this
        · refine Or.inl ?_
          have := mul_mem ha (hall' _ hb)
          rwa [show a * t * (t * (b * t) * t) = a * (t * t) * b * (t * t) by group, htt, mul_one,
            mul_one] at this
      inv_mem' := by
        rintro a (ha | ha)
        · exact Or.inl (inv_mem ha)
        · refine Or.inr ?_
          have := hall' _ (inv_mem ha)
          rwa [mul_inv_rev, hti, show t * (t * a⁻¹) * t = t * t * a⁻¹ * t by group, htt,
            one_mul] at this }
  have hLS : L ≤ S := fun g hg => Or.inl hg
  have htS : t ∈ S := Or.inr (by rw [htt]; exact one_mem _)
  have hS : S = ⊤ := by
    by_contra hS
    obtain ⟨s, hs, hsS, hsconj, -⟩ := h.exists_normalizing (hLS hxL) hS
    have hsK : s ∉ E.normalCore := fun h' => hsS (hLS (mem_sup_right h'))
    rcases hsconj with h1 | h1
    · obtain ⟨f, l, hl, hfl⟩ := Tight.mem_sup_core h1
      have hf := hexp hs hl hfl hsK
      -- the product of the two elements acts with exponent `1` modulo `8`
      have h2 : (q (t * s))⁻¹ * q x * q (t * s) = q x ^ (f * e) := by
        have h3 : (q t)⁻¹ * q x * q t = q x ^ e := by
          have := congrArg q hek
          simpa [(hq k).2 hk] using this
        have h4 : (q s)⁻¹ * q x * q s = q x ^ f := by
          have := congrArg q hfl
          simpa [(hq l).2 hl] using this
        have h5 := conj_pow (i := e) (a := (q s)⁻¹) (b := q x)
        rw [inv_inv] at h5
        calc (q (t * s))⁻¹ * q x * q (t * s) = (q s)⁻¹ * ((q t)⁻¹ * q x * q t) * q s := by
              rw [map_mul]; group
          _ = _ := by rw [h3, ← h5, h4, pow_mul]
      have h3 : (x ^ (f * e))⁻¹ * ((t * s)⁻¹ * x * (t * s)) ∈ E.normalCore := by
        rw [← hq, map_mul, map_inv, inv_mul_eq_one, map_pow, ← h2]
        simp only [map_mul, map_inv]
      have h4 := hexp (e := f * e) (mul_mem ht hs) h3 (mul_inv_cancel_left _ _).symm (fun h' => hsS (by
        have := mul_mem htS (hLS (mem_sup_right h'))
        rwa [← mul_assoc, htt, one_mul] at this))
      rw [Nat.mul_mod, he, hf] at h4
      norm_num at h4
    · obtain ⟨i, l, hl, hil⟩ := Tight.mem_sup_core h1
      -- the image of `x` under `s` has a square in the group generated by `x ^ 8` and the core
      have h3 : (q t)⁻¹ * q x * q t = q x ^ e := by
        have := congrArg q hek
        simpa [(hq k).2 hk] using this
      have hqt : q t * q t = 1 := by rw [← map_mul, htt, map_one]
      have hqti : (q t)⁻¹ = q t := inv_eq_of_mul_eq_one_right hqt
      have h4 : q (s⁻¹ * x * s) = q x ^ i * q t := by
        have := congrArg q hil
        rw [map_mul q _ t, map_mul q _ l, (hq l).2 hl, mul_one, map_pow] at this
        rw [← this, mul_assoc (q (s⁻¹ * x * s)), hqt, mul_one]
      have h5 : q (s⁻¹ * x * s) ^ 2 = q x ^ (i + e * i) := by
        have h6 := conj_pow (i := i) (a := (q t)⁻¹) (b := q x)
        rw [inv_inv, h3, hqti] at h6
        rw [h4, pow_two]
        calc q x ^ i * q t * (q x ^ i * q t) = q x ^ i * (q t * q x ^ i * q t) := by group
          _ = _ := by rw [← h6, ← pow_mul, pow_add]
      have h6 : x ^ ((i + e * i) * 2) ∈ E.normalCore := by
        apply h.pow_mem_core
        obtain ⟨c, hc⟩ : ∃ c, e = 8 * c + 7 := ⟨e / 8, by omega⟩
        rw [hc]
        exact ⟨i * (c + 1), by ring⟩
      have h7 : s⁻¹ * x ^ 4 * s ∈ E.normalCore := by
        have h8 := conj_pow (i := 4) (a := s⁻¹) (b := x)
        rw [inv_inv] at h8
        rw [← hq, ← h8, map_pow, show 4 = 2 * 2 by rfl, pow_mul, h5, ← pow_mul, ← map_pow, hq]
        exact h6
      have h8 : x ^ 4 ∈ E.normalCore := by
        have := hKn.conj_mem _ h7 s
        rwa [show s * (s⁻¹ * x ^ 4 * s) * s⁻¹ = x ^ 4 by group] at this
      have := h.dvd_of_pow_mem (normalCore_le E h8)
      norm_num at this
  intro g
  have hg : g ∈ S := hS ▸ mem_top g
  exact hg.imp Tight.mem_sup_core Tight.mem_sup_core

/-- **The case `p = 2` and `m = 5`.** Under the hypotheses of `Tight` the group `G` has no
subgroup `C_8 × C_4`. The hypotheses on `a` and `b` hold for generators of such a subgroup. -/
theorem Tight.two [Finite G] {x : G} {E : Subgroup G} (h : Tight 2 5 x E) {a b : G}
    (hab : Commute a b) (ha : a ^ 4 ≠ 1) (hb : b ^ 4 = 1)
    (h1 : ∀ n : ℕ, b ^ 2 ≠ (a ^ 2) ^ (n * 2)) (h2 : ∀ n : ℕ, (a ^ 2) ^ 2 ≠ b ^ (n * 2)) :
    False := by
  have hKn := E.normalCore_normal
  have hK2 := (h.core h.hE).pow_eq
  have hx : x ^ 2 ^ 5 = 1 := by rw [← h.hx]; exact pow_orderOf_eq_one x
  -- the case in which both classes are powers of the class of `x`
  have hdep : ∀ i j : ℕ, ((a ^ 2 : G) : G ⧸ E.normalCore) = (x : G ⧸ E.normalCore) ^ i →
      (b : G ⧸ E.normalCore) = (x : G ⧸ E.normalCore) ^ j → False := fun i j hi hj => by
    rcases pow_dependent (p := 2) hKn hK2 hx (hab.pow_left 2) hi hj with ⟨n, hn⟩ | ⟨n, hn⟩
    · exact h1 n hn
    · exact h2 n hn
  have hX : ∀ i : ℕ, (x : G ⧸ E.normalCore) ^ i = 1 ↔ 16 ∣ i := fun i => by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact ⟨fun h' => by simpa using h.dvd_of_pow_mem (normalCore_le E h'),
      fun h' => h.pow_mem_core (by simpa using h')⟩
  by_cases hne : E.normalCore = E
  · have hq : ∀ g : G, ∃ i : ℕ, (g : G ⧸ E.normalCore) = (x : G ⧸ E.normalCore) ^ i := by
      intro g
      obtain ⟨i, e, he, rfl⟩ := h.gen g
      refine ⟨i, ?_⟩
      rw [← QuotientGroup.mk_pow, eq_comm, QuotientGroup.eq, hne]
      simpa using he
    obtain ⟨i, hi⟩ := hq (a ^ 2)
    obtain ⟨j, hj⟩ := hq b
    exact hdep i j hi hj
  obtain ⟨t, ht, e, k, hk, hek, he, hgen⟩ := h.two_structure hne
  obtain ⟨X, hXx⟩ : ∃ X, X = (x : G ⧸ E.normalCore) := ⟨_, rfl⟩
  obtain ⟨T, hTt⟩ : ∃ T, T = (t : G ⧸ E.normalCore) := ⟨_, rfl⟩
  rw [← hXx] at hX hdep
  have hTT : T * T = 1 := by
    rw [hTt, ← QuotientGroup.mk_mul, ← pow_two, h.hE.pow_eq t ht]; rfl
  have hTi : T⁻¹ = T := inv_eq_of_mul_eq_one_right hTT
  have hTX : ∀ j : ℕ, T * X ^ j * T = X ^ (e * j) := by
    have h3 : T * X * T = X ^ e := by
      have h4 : ((t⁻¹ * x * t : G) : G ⧸ E.normalCore) = ((x ^ e * k : G) : G ⧸ E.normalCore) := by
        rw [hek]
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_mul,
        (QuotientGroup.eq_one_iff k).2 hk, mul_one, QuotientGroup.mk_pow, ← hTt, ← hXx, hTi] at h4
      exact h4
    intro j
    have h5 := conj_pow (i := j) (a := T) (b := X)
    rw [hTi, h3, ← pow_mul] at h5
    exact h5.symm
  have hclass : ∀ g : G, (∃ i : ℕ, (g : G ⧸ E.normalCore) = X ^ i) ∨
      ∃ i : ℕ, (g : G ⧸ E.normalCore) = X ^ i * T := by
    intro g
    refine (hgen g).imp ?_ ?_
    · rintro ⟨i, k, hk, rfl⟩
      exact ⟨i, by rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff k).2 hk, mul_one,
        QuotientGroup.mk_pow, hXx]⟩
    · rintro ⟨i, k, hk, hik⟩
      refine ⟨i, ?_⟩
      have h3 : ((g * t : G) : G ⧸ E.normalCore) = ((x ^ i * k : G) : G ⧸ E.normalCore) := by
        rw [hik]
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff k).2 hk, mul_one,
        QuotientGroup.mk_pow, ← hXx, ← hTt] at h3
      rw [← h3, mul_assoc, hTT, mul_one]
  -- squares of the second class are powers of `X ^ 8`
  have hsq : ∀ (g : G) (i : ℕ), (g : G ⧸ E.normalCore) = X ^ i * T →
      ((g ^ 2 : G) : G ⧸ E.normalCore) = X ^ (i + e * i) := fun g i hg => by
    rw [QuotientGroup.mk_pow, hg, pow_two, pow_add, ← hTX i]; group
  -- elements of the two classes that commute
  have hcomm : ∀ (g l : G) (i j : ℕ), Commute g l → (g : G ⧸ E.normalCore) = X ^ i * T →
      (l : G ⧸ E.normalCore) = X ^ j → l ^ 4 = 1 := by
    intro g l i j hgl hg hl
    have h3 : (g : G ⧸ E.normalCore) * l = l * g := by
      rw [← QuotientGroup.mk_mul, hgl.eq]; rfl
    rw [hg, hl] at h3
    have h4 : X ^ (e * j) = X ^ j := by
      rw [← hTX j]
      have h5 : X ^ i * (T * X ^ j * T) = X ^ i * X ^ j := by
        calc X ^ i * (T * X ^ j * T) = X ^ i * T * X ^ j * T := by group
          _ = X ^ j * X ^ i * (T * T) := by rw [h3]; group
          _ = X ^ i * X ^ j := by rw [hTT, mul_one, ← pow_add, ← pow_add, add_comm]
      exact mul_left_cancel h5
    have h5 : X ^ ((e - 1) * j) = 1 := by
      have : e * j = (e - 1) * j + j := by
        obtain ⟨c, rfl⟩ : ∃ c, e = c + 1 := ⟨e - 1, by omega⟩
        rw [Nat.add_sub_cancel]; ring
      rw [this, pow_add] at h4
      exact mul_eq_right.1 h4
    rw [hX] at h5
    have h6 : 8 ∣ j := by
      obtain ⟨c, hc⟩ : ∃ c, e - 1 = 2 * (4 * c + 3) := ⟨e / 8, by omega⟩
      rw [hc, mul_assoc] at h5
      have h7 : 8 ∣ (4 * c + 3) * j :=
        Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 2) (by simpa using h5)
      have h8 : Nat.Coprime 2 (4 * c + 3) := by
        rw [Nat.coprime_two_left]; exact ⟨2 * c + 1, by ring⟩
      exact Nat.Coprime.dvd_of_dvd_mul_left (h8.pow_left 3) h7
    have h7 : l ^ 2 ∈ E.normalCore := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, hl, ← pow_mul, hX]
      omega
    have := hK2 _ h7
    rwa [← pow_mul] at this
  rcases hclass a with ⟨i, hi⟩ | ⟨i, hi⟩
  · rcases hclass b with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact hdep (i * 2) j (by rw [QuotientGroup.mk_pow, hi, pow_mul]) hj
    · exact ha (hcomm b a j i hab.symm hj hi)
  · rcases hclass b with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact hdep _ j (hsq a i hi) hj
    · have h3 : ((a * b : G) : G ⧸ E.normalCore) = X ^ (i + e * j) := by
        rw [QuotientGroup.mk_mul, hi, hj, pow_add, ← hTX j]; group
      have h4 := hcomm a (a * b) i _ ((Commute.refl a).mul_right hab) hi h3
      rw [hab.mul_pow, hb, mul_one] at h4
      exact ha h4

end AbelianMinimumCovers

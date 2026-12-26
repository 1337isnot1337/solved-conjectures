import Conjectures.CillerueloQuasiSidon.CompatibleSublists
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.Interval

/-!
# Options, lines and the consolidation of positions (positions.md and joins.md)

A progression option of positions.md has the digits `optDigit q λ a x`, the least residue of
`λ a x` modulo a prime `q`, for `0 ≤ x < R`. A line of positions.md and joins.md is the set
`lineSet p m` of packed points `u + 2p·(m u mod p)`, `0 ≤ u < p`. For a finite set `B` of
integers, `diffSet B` is the set of differences `b - b'`.

* `card_option_diff`: an option has at most `4R` distinct integer differences.
* `card_line_diff`, `card_line_diff_diff`: for `D = S - S` with `S` a line, `|D| ≤ 4p` and
  `|D - D| ≤ 16p`, as in joins.md.
* `card_bad_multipliers`: for a step `a` not divisible by `q`, `R ≤ q` and any finite set `B` of
  old digits, at most `2R |B - B|` multipliers `λ` allow a collision
  `optDigit λ a x + b = optDigit λ a x' + b'` with `x ≠ x'`.
* `exists_consolidation`: the consolidation step of positions.md. Given old items `S` with digit
  sets of at most `D` differences, new steps `T` not divisible by `q`, `4RD ≤ q - 1`,
  `|S| ≥ 8k` and `|T| ≥ 3k·8^k`, there are a nonzero multiplier and sublists of size `k` such
  that every old-new pair of digits is determined by its integer sum.

The sizes of the families are treated in `ManyPrimes` (many primes in `(N, 4N]`, in place of the
prime number theorem) and the bound for packed triples in `PackedTriples`.
-/

open Finset

namespace CillerueloQuasiSidon

/-- The digit of a progression option: the least residue of `λ a x` modulo `q`. -/
def optDigit (q : ℕ) (lam : ZMod q) (a x : ℕ) : ℕ := (lam * a * x).val

/-- The set of differences of a finite set of integers. -/
def diffSet (B : Finset ℤ) : Finset ℤ := (B ×ˢ B).image fun p => p.1 - p.2

lemma mem_diffSet {B : Finset ℤ} {d : ℤ} : d ∈ diffSet B ↔ ∃ b ∈ B, ∃ b' ∈ B, d = b - b' := by
  simp only [diffSet, mem_image, mem_product, Prod.exists]
  constructor
  · rintro ⟨b, b', ⟨hb, hb'⟩, rfl⟩; exact ⟨b, hb, b', hb', rfl⟩
  · rintro ⟨b, hb, b', hb', rfl⟩; exact ⟨b, b', ⟨hb, hb'⟩, rfl⟩

/-- In `(-Tp, Tp)` a residue class modulo `p` has at most `2T` elements. -/
lemma card_fiber_le (p T : ℕ) [NeZero p] (r : ZMod p) :
    ((Ioo (-((T * p : ℕ) : ℤ)) ((T * p : ℕ) : ℤ)).filter fun f : ℤ => (f : ZMod p) = r).card
      ≤ 2 * T := by
  have hp : (0 : ℤ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  set r0 : ℤ := (r.val : ℤ)
  have hr0 : 0 ≤ r0 ∧ r0 < p := ⟨by positivity, by simp only [r0]; exact_mod_cast ZMod.val_lt r⟩
  have key : ∀ f ∈ (Ioo (-((T * p : ℕ) : ℤ)) ((T * p : ℕ) : ℤ)).filter
      (fun f : ℤ => (f : ZMod p) = r), f = r0 + p * ((f - r0) / p) ∧
        (f - r0) / p ∈ Ico (-(T : ℤ)) T := by
    intro f hf
    simp only [mem_filter, mem_Ioo] at hf
    obtain ⟨⟨h1, h2⟩, h3⟩ := hf
    have hdvd : (p : ℤ) ∣ f - r0 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast [r0]; rw [h3, ZMod.natCast_zmod_val, sub_self]
    obtain ⟨k, hk⟩ := hdvd
    have hk' : (f - r0) / p = k := by rw [hk]; exact Int.mul_ediv_cancel_left k hp.ne'
    rw [hk']
    push_cast at h1 h2
    refine ⟨by linarith, ?_⟩
    rw [mem_Ico]
    constructor
    · by_contra h; push Not at h
      have : k ≤ -(T : ℤ) - 1 := by omega
      have : (p : ℤ) * k ≤ p * (-(T : ℤ) - 1) := mul_le_mul_of_nonneg_left this hp.le
      nlinarith
    · by_contra h; push Not at h
      have : (p : ℤ) * T ≤ p * k := mul_le_mul_of_nonneg_left h hp.le
      nlinarith
  calc _ ≤ (Ico (-(T : ℤ)) T).card := card_le_card_of_injOn (fun f => (f - r0) / p)
          (fun f hf => (key f hf).2) (fun f hf g hg hfg => by
            rw [(key f hf).1, (key g hg).1]; simp only at hfg; rw [hfg])
    _ = 2 * T := by simp; omega

/-- A set of integers in `(-Tp, Tp)` whose residues lie in a set `Rs` has at most `2T |Rs|`
elements. -/
lemma card_le_of_residues (p T : ℕ) [NeZero p] (D : Finset ℤ) (Rs : Finset (ZMod p))
    (hD : ∀ d ∈ D, -((T * p : ℕ) : ℤ) < d ∧ d < ((T * p : ℕ) : ℤ))
    (hR : ∀ d ∈ D, (d : ZMod p) ∈ Rs) : D.card ≤ 2 * T * Rs.card := by
  calc D.card ≤ 2 * T * (D.image fun d : ℤ => (d : ZMod p)).card := by
        apply card_le_mul_card_image
        intro r _
        refine le_trans (card_le_card ?_) (card_fiber_le p T r)
        intro d hd
        simp only [mem_filter, mem_Ioo] at hd ⊢
        exact ⟨hD d hd.1, hd.2⟩
    _ ≤ 2 * T * Rs.card := Nat.mul_le_mul_left _ (card_le_card fun r hr => by
        obtain ⟨d, hd, rfl⟩ := mem_image.1 hr; exact hR d hd)

lemma card_Ioo_neg (R : ℕ) : (Ioo (-(R : ℤ)) R).card ≤ 2 * R := by simp; omega

/-- **Differences of an option** (positions.md): at most `4R`. -/
theorem card_option_diff (q : ℕ) [NeZero q] (lam : ZMod q) (a R : ℕ) :
    (diffSet ((range R).image fun x => (optDigit q lam a x : ℤ))).card ≤ 4 * R := by
  have h := card_le_of_residues q 1 (diffSet ((range R).image fun x => (optDigit q lam a x : ℤ)))
    ((Ioo (-(R : ℤ)) R).image fun e : ℤ => lam * a * e) ?_ ?_
  · calc _ ≤ 2 * 1 * ((Ioo (-(R : ℤ)) R).image fun e : ℤ => lam * a * e).card := h
      _ ≤ 2 * 1 * (2 * R) := Nat.mul_le_mul_left _ (card_image_le.trans (card_Ioo_neg R))
      _ = 4 * R := by ring
  · intro d hd
    obtain ⟨b, hb, b', hb', rfl⟩ := mem_diffSet.1 hd
    obtain ⟨x, -, rfl⟩ := mem_image.1 hb
    obtain ⟨x', -, rfl⟩ := mem_image.1 hb'
    have h1 : optDigit q lam a x < q := ZMod.val_lt _
    have h2 : optDigit q lam a x' < q := ZMod.val_lt _
    constructor <;> push_cast <;> omega
  · intro d hd
    obtain ⟨b, hb, b', hb', rfl⟩ := mem_diffSet.1 hd
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
    obtain ⟨x', hx', rfl⟩ := mem_image.1 hb'
    rw [mem_range] at hx hx'
    refine mem_image.2 ⟨(x : ℤ) - x', mem_Ioo.2 ⟨by omega, by omega⟩, ?_⟩
    simp only [optDigit]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring

/-- The packed points `u + 2p·(m u mod p)` of the line of slope `m` through zero. -/
def lineSet (p : ℕ) (m : ZMod p) : Finset ℤ :=
  (range p).image fun u : ℕ => (u : ℤ) + 2 * p * ((m * u).val : ℤ)

/-- Packed pairs `e + 2p f` with `e, f ∈ (-Tp, Tp)` and `f ≡ m e`: at most `4Tp · T` of them. -/
lemma card_packed_line (p T : ℕ) [NeZero p] (m : ZMod p) (D : Finset ℤ)
    (hD : ∀ d ∈ D, ∃ e f : ℤ, -((T * p : ℕ) : ℤ) < e ∧ e < ((T * p : ℕ) : ℤ) ∧
      -((T * p : ℕ) : ℤ) < f ∧ f < ((T * p : ℕ) : ℤ) ∧ (f : ZMod p) = m * e ∧ d = e + 2 * p * f) :
    D.card ≤ 2 * (T * p) * (2 * T) := by
  set I := Ioo (-((T * p : ℕ) : ℤ)) ((T * p : ℕ) : ℤ)
  let Pairs := I.biUnion fun e => (I.filter fun f : ℤ => (f : ZMod p) = m * e).image fun f => (e, f)
  have hsub : D ⊆ Pairs.image fun ef : ℤ × ℤ => ef.1 + 2 * p * ef.2 := by
    intro d hd
    obtain ⟨e, f, h1, h2, h3, h4, h5, rfl⟩ := hD d hd
    refine mem_image.2 ⟨(e, f), mem_biUnion.2 ⟨e, mem_Ioo.2 ⟨h1, h2⟩, mem_image.2 ⟨f, ?_, rfl⟩⟩, rfl⟩
    exact mem_filter.2 ⟨mem_Ioo.2 ⟨h3, h4⟩, h5⟩
  calc D.card ≤ (Pairs.image fun ef : ℤ × ℤ => ef.1 + 2 * p * ef.2).card := card_le_card hsub
    _ ≤ Pairs.card := card_image_le
    _ ≤ ∑ e ∈ I, ((I.filter fun f : ℤ => (f : ZMod p) = m * e).image fun f => (e, f)).card :=
        card_biUnion_le
    _ ≤ ∑ e ∈ I, 2 * T := sum_le_sum fun e _ => card_image_le.trans (card_fiber_le p T _)
    _ = I.card * (2 * T) := by rw [sum_const, smul_eq_mul]
    _ ≤ 2 * (T * p) * (2 * T) := Nat.mul_le_mul_right _ (card_Ioo_neg _)

/-- **Differences of a line** (joins.md): `|S - S| ≤ 4p`. -/
theorem card_line_diff (p : ℕ) [NeZero p] (m : ZMod p) :
    (diffSet (lineSet p m)).card ≤ 4 * p := by
  have h := card_packed_line p 1 m (diffSet (lineSet p m)) ?_
  · linarith
  intro d hd
  obtain ⟨b, hb, b', hb', rfl⟩ := mem_diffSet.1 hd
  obtain ⟨u, hu, rfl⟩ := mem_image.1 hb
  obtain ⟨u', hu', rfl⟩ := mem_image.1 hb'
  rw [mem_range] at hu hu'
  have h1 := ZMod.val_lt (m * (u : ZMod p))
  have h2 := ZMod.val_lt (m * (u' : ZMod p))
  refine ⟨(u : ℤ) - u', ((m * u).val : ℤ) - (m * u').val, by push_cast; omega, by push_cast; omega,
    by push_cast; omega, by push_cast; omega, ?_, by ring⟩
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring

/-- **Second differences of a line** (joins.md): `|(S - S) - (S - S)| ≤ 16p`. -/
theorem card_line_diff_diff (p : ℕ) [NeZero p] (m : ZMod p) :
    (diffSet (diffSet (lineSet p m))).card ≤ 16 * p := by
  have h := card_packed_line p 2 m (diffSet (diffSet (lineSet p m))) ?_
  · linarith
  intro d hd
  obtain ⟨c, hc, c', hc', rfl⟩ := mem_diffSet.1 hd
  have rep : ∀ c ∈ diffSet (lineSet p m), ∃ e f : ℤ, -(p : ℤ) < e ∧ e < p ∧ -(p : ℤ) < f ∧ f < p ∧
      (f : ZMod p) = m * e ∧ c = e + 2 * p * f := by
    intro c hc
    obtain ⟨b, hb, b', hb', rfl⟩ := mem_diffSet.1 hc
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hb
    obtain ⟨u', hu', rfl⟩ := mem_image.1 hb'
    rw [mem_range] at hu hu'
    have h1 := ZMod.val_lt (m * (u : ZMod p))
    have h2 := ZMod.val_lt (m * (u' : ZMod p))
    refine ⟨(u : ℤ) - u', ((m * u).val : ℤ) - (m * u').val, by omega, by omega,
      by omega, by omega, ?_, by ring⟩
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
  obtain ⟨e, f, h1, h2, h3, h4, h5, rfl⟩ := rep c hc
  obtain ⟨e', f', h1', h2', h3', h4', h5', rfl⟩ := rep c' hc'
  refine ⟨e - e', f - f', by push_cast; omega, by push_cast; omega, by push_cast; omega,
    by push_cast; omega, by push_cast; rw [h5, h5']; ring, by ring⟩

/-- The multipliers allowing a collision between the option with step `a` and the old digits
`B`. -/
def badMultipliers (q : ℕ) [NeZero q] (a R : ℕ) (B : Finset ℤ) : Finset (ZMod q) :=
  (Finset.univ : Finset (ZMod q)).filter fun lam => ∃ x < R, ∃ x' < R, x ≠ x' ∧
    ∃ b ∈ B, ∃ b' ∈ B, (optDigit q lam a x : ℤ) + b = optDigit q lam a x' + b'

/-- **Few bad multipliers** (positions.md): at most `2R |B - B|`. -/
theorem card_bad_multipliers (q : ℕ) [Fact q.Prime] [NeZero q] (a R : ℕ) (ha : (a : ZMod q) ≠ 0)
    (hR : R ≤ q) (B : Finset ℤ) :
    (badMultipliers q a R B).card ≤ 2 * R * (diffSet B).card := by
  have hsub : badMultipliers q a R B ⊆ ((Ioo (-(R : ℤ)) R) ×ˢ diffSet B).image
      fun ed : ℤ × ℤ => (ed.2 : ZMod q) * ((a : ZMod q) * ed.1)⁻¹ := by
    intro lam hlam
    simp only [badMultipliers, mem_filter, mem_univ, true_and] at hlam
    obtain ⟨x, hx, x', hx', hne, b, hb, b', hb', h⟩ := hlam
    refine mem_image.2 ⟨((x : ℤ) - x', b' - b), mem_product.2 ⟨mem_Ioo.2 ⟨by omega, by omega⟩,
      mem_diffSet.2 ⟨b', hb', b, hb, rfl⟩⟩, ?_⟩
    have hc := congrArg (fun z : ℤ => (z : ZMod q)) h
    simp only [optDigit] at hc
    push_cast at hc
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hc
    have he : (((x : ℤ) - x' : ℤ) : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      intro hd
      obtain ⟨k, hk⟩ := hd
      have : k = 0 := by
        rcases lt_trichotomy k 0 with h0 | h0 | h0
        · have : (q : ℤ) * k ≤ -q := by nlinarith
          omega
        · exact h0
        · have : (q : ℤ) ≤ q * k := by nlinarith
          omega
      subst this; omega
    have hae : (a : ZMod q) * (((x : ℤ) - x' : ℤ) : ZMod q) ≠ 0 := mul_ne_zero ha he
    simp only
    rw [eq_comm, eq_mul_inv_iff_mul_eq₀ hae]
    push_cast
    linear_combination hc
  calc (badMultipliers q a R B).card ≤ (((Ioo (-(R : ℤ)) R) ×ˢ diffSet B).image
        fun ed : ℤ × ℤ => (ed.2 : ZMod q) * ((a : ZMod q) * ed.1)⁻¹).card := card_le_card hsub
    _ ≤ ((Ioo (-(R : ℤ)) R) ×ˢ diffSet B).card := card_image_le
    _ ≤ 2 * R * (diffSet B).card := by
        rw [card_product]; exact Nat.mul_le_mul_right _ (card_Ioo_neg R)

/-- Outside the bad multipliers an old-new pair of digits is determined by its sum. -/
theorem option_decode {q : ℕ} [NeZero q] {lam : ZMod q} {a R : ℕ} {B : Finset ℤ}
    (hgood : lam ∉ badMultipliers q a R B) {x x' : ℕ} (hx : x < R) (hx' : x' < R) {b b' : ℤ}
    (hb : b ∈ B) (hb' : b' ∈ B)
    (h : (optDigit q lam a x : ℤ) + b = optDigit q lam a x' + b') : x = x' ∧ b = b' := by
  by_cases hxx : x = x'
  · subst hxx; exact ⟨rfl, by linarith⟩
  · exact absurd (mem_filter.2 ⟨mem_univ _, x, hx, x', hx', hxx, b, hb, b', hb', h⟩) hgood

/-- **Consolidation** (positions.md). Old items `S` with digit sets `B s` having at most `D`
differences, new steps `T` not divisible by the prime `q`, `R ≤ q` and `4RD ≤ q - 1`. If
`|S| ≥ 8k` and `|T| ≥ 3k·8^k`, there are a nonzero multiplier `λ` and sublists of size `k` such
that for every old item `s` and new step `a` in them, the integer sum of an old digit and a new
digit determines both. -/
theorem exists_consolidation {α : Type*} [DecidableEq α] (q : ℕ) [hq : Fact q.Prime] (R D k : ℕ)
    (hR : R ≤ q) (S : Finset α) (B : α → Finset ℤ) (hB : ∀ s ∈ S, (diffSet (B s)).card ≤ D)
    (T : Finset ℕ) (hT0 : ∀ a ∈ T, (a : ZMod q) ≠ 0) (hRD : 4 * R * D ≤ q - 1)
    (hS : 8 * k ≤ S.card) (hT : 3 * k * 8 ^ k ≤ T.card) :
    ∃ lam : ZMod q, lam ≠ 0 ∧ ∃ S' ⊆ S, ∃ T' ⊆ T, S'.card = k ∧ T'.card = k ∧
      ∀ s ∈ S', ∀ a ∈ T', ∀ x < R, ∀ x' < R, ∀ b ∈ B s, ∀ b' ∈ B s,
        (optDigit q lam a x : ℤ) + b = optDigit q lam a x' + b' → x = x' ∧ b = b' := by
  classical
  have : NeZero q := ⟨hq.out.ne_zero⟩
  set Λ := (Finset.univ : Finset (ZMod q)).erase 0
  have hΛ : Λ.card = q - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  have hq1 : 1 < q := hq.out.one_lt
  have hΛne : Λ.Nonempty := by rw [← card_pos, hΛ]; omega
  let compat : ZMod q → α → ℕ → Prop := fun lam s a => lam ∉ badMultipliers q a R (B s)
  have hbad : 2 * ∑ l ∈ Λ, ((S ×ˢ T).filter fun p => ¬ compat l p.1 p.2).card ≤
      Λ.card * (S.card * T.card) := by
    have hswap : ∑ l ∈ Λ, ((S ×ˢ T).filter fun p => ¬ compat l p.1 p.2).card =
        ∑ p ∈ S ×ˢ T, (Λ.filter fun l => ¬ compat l p.1 p.2).card := by
      simp only [card_filter]; rw [sum_comm]
    rw [hswap]
    have hle : ∀ p ∈ S ×ˢ T, (Λ.filter fun l => ¬ compat l p.1 p.2).card ≤ 2 * R * D := by
      intro p hp
      obtain ⟨hs, ha⟩ := mem_product.1 hp
      calc (Λ.filter fun l => ¬ compat l p.1 p.2).card ≤ (badMultipliers q p.2 R (B p.1)).card :=
            card_le_card fun l hl => by
              have := (mem_filter.1 hl).2; simp only [compat, not_not] at this; exact this
        _ ≤ 2 * R * (diffSet (B p.1)).card := card_bad_multipliers q p.2 R (hT0 _ ha) hR _
        _ ≤ 2 * R * D := Nat.mul_le_mul_left _ (hB _ hs)
    calc 2 * ∑ p ∈ S ×ˢ T, (Λ.filter fun l => ¬ compat l p.1 p.2).card
        ≤ 2 * ∑ p ∈ S ×ˢ T, 2 * R * D := Nat.mul_le_mul_left _ (sum_le_sum hle)
      _ = (S.card * T.card) * (4 * R * D) := by rw [sum_const, card_product, smul_eq_mul]; ring
      _ ≤ (S.card * T.card) * (q - 1) := Nat.mul_le_mul_left _ hRD
      _ = Λ.card * (S.card * T.card) := by rw [hΛ]; ring
  obtain ⟨l, hl, S', hS', T', hT', h1, h2, h3⟩ :=
    exists_compatible_sublists Λ hΛne S T compat k hS hT hbad
  refine ⟨l, (mem_erase.1 hl).1, S', hS', T', hT', h1, h2, ?_⟩
  intro s hs a ha x hx x' hx' b hb b' hb' h
  exact option_decode (h3 s hs a ha) hx hx' hb hb' h

end CillerueloQuasiSidon

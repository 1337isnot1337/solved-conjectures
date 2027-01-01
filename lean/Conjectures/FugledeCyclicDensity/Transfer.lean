import Conjectures.FugledeCyclicDensity.SmallPrime
import Conjectures.FugledeCyclicDensity.OddPrime

/-!
# From product coordinates to `ZMod N`

The Chinese remainder theorem on rows, and the same map with unit multipliers on columns, turn
the character pairing of `ZMod (p ^ n * h)` into the product pairing. This carries the
small-prime theorem and the odd-prime reduction over to `ZMod N`.
-/

set_option linter.unusedSectionVars false

namespace FugledeCyclicDensity

open Finset

variable {p n h : ℕ} [hp : Fact p.Prime] [NeZero h]

lemma tl_map {Γ Γ' : Type*} [AddCommGroup Γ] [Fintype Γ] [AddCommGroup Γ'] [Fintype Γ']
    (e : Γ ≃+ Γ') {A T : Finset Γ} {T' : Finset Γ'} (hT : T = T'.map e.symm.toEquiv.toEmbedding)
    (H : Tl (A.map e.toEquiv.toEmbedding) T') : Tl A T := by
  subst hT
  obtain ⟨h1, h2⟩ := H
  refine ⟨?_, ?_⟩
  · intro a ha a' ha' hne t ht t' ht' he
    obtain ⟨u, hu, rfl⟩ := mem_map.1 ht
    obtain ⟨u', hu', rfl⟩ := mem_map.1 ht'
    refine h1 (e a) (mem_map.2 ⟨a, ha, rfl⟩) (e a') (mem_map.2 ⟨a', ha', rfl⟩)
      (fun h => hne (e.injective h)) u hu u' hu' ?_
    have := congrArg e he
    simpa using this
  · rw [card_map] at h2 ⊢
    rw [h2, Fintype.card_congr e.toEquiv]

/-- Coordinates in which the pairing of `ZMod (p ^ n * h)` is the product pairing. -/
lemma exists_coords (hph : p.Coprime h) [NeZero (p ^ n * h)] :
    ∃ (e : ZMod (p ^ n * h) ≃+ G p n h) (f : ZMod (p ^ n * h) ≃ G p n h),
      ∀ x y, (ZMod.stdAddChar (x * y) : ℂ) = E (e x) (f y) := by
  have hco : (p ^ n).Coprime h := hph.pow_left n
  let e := ZMod.chineseRemainder hco
  have hbez : (1 : ℤ) = (p ^ n : ℕ) * Nat.gcdA (p ^ n) h + h * Nat.gcdB (p ^ n) h := by
    rw [← Nat.gcd_eq_gcd_ab, hco]; rfl
  set w := Nat.gcdA (p ^ n) h
  set u := Nat.gcdB (p ^ n) h
  have hu : IsUnit (u : ZMod (p ^ n)) := by
    have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) hbez
    push_cast at this
    rw [show ((p : ZMod (p ^ n)) ^ n) = 0 by exact_mod_cast ZMod.natCast_self (p ^ n), zero_mul,
      zero_add] at this
    exact IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans this.symm)
  have hw : IsUnit (w : ZMod h) := by
    have := congrArg (Int.cast : ℤ → ZMod h) hbez
    push_cast at this
    rw [ZMod.natCast_self, zero_mul, add_zero] at this
    exact IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans this.symm)
  refine ⟨e.toAddEquiv,
    e.toEquiv.trans ((Units.mulLeft hu.unit).prodCongr (Units.mulLeft hw.unit)), fun x y => ?_⟩
  have key : ∀ z : ZMod (p ^ n * h), (ZMod.stdAddChar z : ℂ) =
      ZMod.stdAddChar ((u : ZMod (p ^ n)) * (e z).1) *
        ZMod.stdAddChar ((w : ZMod h) * (e z).2) := by
    intro z
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective z
    have h1 : e (j : ZMod (p ^ n * h)) = ((j : ZMod (p ^ n)), (j : ZMod h)) := by
      rw [map_intCast]; rfl
    rw [h1, ← Int.cast_mul, ← Int.cast_mul, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe,
      ZMod.stdAddChar_coe, ← Complex.exp_add]
    congr 1
    have h2 : ((p ^ n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero n hp.out.ne_zero
    have h3 : (h : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne h
    have h4 := congrArg (Int.cast : ℤ → ℂ) hbez
    rw [Nat.cast_mul]
    push_cast at h2 h4 ⊢
    field_simp
    linear_combination (j : ℂ) * h4
  rw [key, map_mul e]
  change _ = ZMod.stdAddChar ((e x).1 * ((u : ZMod (p ^ n)) * (e y).1)) *
    ZMod.stdAddChar ((e x).2 * ((w : ZMod h) * (e y).2))
  rw [Prod.fst_mul, Prod.snd_mul, mul_left_comm (u : ZMod (p ^ n)), mul_left_comm (w : ZMod h)]

lemma pair_map [NeZero (p ^ n * h)] {e : ZMod (p ^ n * h) ≃+ G p n h}
    {f : ZMod (p ^ n * h) ≃ G p n h}
    (H : ∀ x y, (ZMod.stdAddChar (x * y) : ℂ) = E (e x) (f y)) {A B : Finset (ZMod (p ^ n * h))} :
    Pair (A.map e.toEquiv.toEmbedding) (B.map f.toEmbedding) ↔ PairZ (p ^ n * h) A B := by
  have h1 : ∀ a a', hat (B.map f.toEmbedding) (e a - e a') =
      ∑ b ∈ B, (ZMod.stdAddChar ((a - a') * b) : ℂ) := by
    intro a a'
    rw [hat, sum_map]
    exact sum_congr rfl fun b _ => by rw [H, map_sub]; rfl
  rw [Pair, PairZ, card_map, card_map]
  refine and_congr_right fun _ => ⟨fun h2 a ha a' ha' hne => ?_, fun h2 => ?_⟩
  · rw [← h1]
    exact h2 _ (mem_map.2 ⟨a, ha, rfl⟩) _ (mem_map.2 ⟨a', ha', rfl⟩) fun h => hne (e.injective h)
  · intro x hx x' hx' hne
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hx
    obtain ⟨a', ha', rfl⟩ := mem_map.1 hx'
    exact (h1 a a').trans (h2 a ha a' ha' fun h => hne (by rw [h]))

lemma tl_card {N : ℕ} [NeZero N] {A B T : Finset (ZMod N)} (hA : PairZ N A B) (H : Tl A T) :
    B.card * T.card = N := by rw [← hA.1, H.2, ZMod.card]

lemma le_of_dvd_pow {v s : ℕ} (hph : p.Coprime h) (H : p ^ v * s ∣ p ^ n * h) : v ≤ n := by
  have h1 : p ^ v ∣ p ^ n :=
    (hph.pow_left v).dvd_of_dvd_mul_right ((dvd_mul_right _ _).trans H)
  exact (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).1 h1

/-- The small-prime theorem in `ZMod N`. -/
lemma small_prime_zmod {N v s : ℕ} [NeZero N] (hN : N = p ^ n * h) (hph : p.Coprime h)
    (hs : ¬ p ∣ s) (hsh : (p : ℤ) ∣ s - h) (hq : h ≤ (p + 1) * s) (hp23 : p = 2 ∨ p = 3)
    {B : Finset (ZMod N)} (hB : B.card = p ^ v * s) (hA : ∃ A, PairZ N A B) :
    (h = s ∨ h = (p + 1) * s) ∧ v ≤ n ∧ ∃ T, ∀ A, PairZ N A B → Tl A T := by
  subst hN
  obtain ⟨e, f, H⟩ := exists_coords (n := n) hph
  obtain ⟨A, hA⟩ := hA
  obtain ⟨⟨T, hT, hTc⟩, h1⟩ := small_prime hph hs hsh hq hp23 v (B.map f.toEmbedding)
    (by rw [card_map, hB]) ⟨_, (pair_map H).2 hA⟩
  have h2 : ∀ A, PairZ (p ^ n * h) A B → Tl A (T.map e.symm.toEquiv.toEmbedding) := by
    intro A hA
    have hA' := (pair_map H).2 hA
    refine tl_map e rfl ⟨hT.disjoint hA', ?_⟩
    rw [hA'.1, mul_comm, Fintype.card_prod, ZMod.card, ZMod.card]
    exact le_antisymm (hT.card_le hA') hTc
  refine ⟨h1, le_of_dvd_pow (s := s) hph ?_, _, h2⟩
  rw [← hB]
  exact Dvd.intro _ (tl_card hA (h2 A hA))

/-- The odd-prime reduction in `ZMod N`. -/
lemma odd_prime_zmod {N v s : ℕ} [NeZero N] (hN : N = p ^ n * h) (hph : p.Coprime h)
    (hs : ¬ p ∣ s) (hp3 : 3 ≤ p) (hlt : h < p * s)
    {B : Finset (ZMod N)} (hB : B.card = p ^ v * s) (hA : ∃ A, PairZ N A B) :
    v ≤ n ∧ ∃ B0 : Finset (ZMod h), B0.card = s ∧ (∃ A0, PairZ h A0 B0) ∧
      ∀ D, (∀ A0, PairZ h A0 B0 → Tl A0 D) → ∃ T, ∀ A, PairZ N A B → Tl A T := by
  subst hN
  obtain ⟨e, f, H⟩ := exists_coords (n := n) hph
  obtain ⟨A, hA⟩ := hA
  obtain ⟨h1, B0, h2, h3, h4⟩ := odd_prime (B := B.map f.toEmbedding) hph hs hp3 hlt
    (by rw [card_map, hB]) ⟨_, (pair_map H).2 hA⟩
  exact ⟨h1, B0, h2, h3, fun D hD => ⟨_, fun A hA => tl_map e rfl (h4 D hD _ ((pair_map H).2 hA))⟩⟩

end FugledeCyclicDensity

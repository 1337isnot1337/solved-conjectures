module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraSymmetry.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66AlgebraProgression
public import Conjectures.Erdos66SlopeQR

/-!
Section 2. A single coloring for every list selected from a fixed finite
family of positive rational squares. Only the auxiliary prime is confined
to a progression. The center, offset and all signs may vary after coloring.
-/

@[expose] public section

namespace Erdos66

open Filter Finset

namespace Radicals

variable {I : Type} {a b : I → ℕ} {p k : ℕ}

theorem ratio_coloring_all [Fintype I] (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hk : 0 < k) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      (∀ i, SquareMod p (a i * b i)) → ∃ n : ℕ, ∃ C : ZMod p → Fin n,
        n ^ (k ^ 2) ≤ L * p ∧ RatioBound a b k C := by
  let N := ∏ i, a i * b i
  have hN : 0 < N := prod_pos (fun i _ ↦ Nat.mul_pos (ha i) (hb i))
  apply ratio_coloring_split ha hb (Nat.mul_pos (by decide : 0 < 8) hN)
    (Nat.coprime_one_left _) hk
  intro l _ hl i
  have hd : a i * b i ∣ N := dvd_prod_of_mem _ (mem_univ i)
  have hχ := Slope.character_one (hl.of_dvd (dvd_mul_right 8 N))
    (Nat.mul_pos (ha i) (hb i)) (hl.of_dvd (hd.trans (dvd_mul_left _ _)))
  have hn : ((a i * b i : ℕ) : ZMod l) ≠ 0 := by
    intro hz
    rw [hz, quadraticChar_zero] at hχ
    exact zero_ne_one hχ
  obtain ⟨r, hr⟩ := (quadraticChar_one_iff_isSquare hn).mp hχ
  exact ⟨r, fun h ↦ hn (by rw [hr, h, zero_mul]), by rw [sq, ← hr]⟩

theorem cast_fraction {K : Type} [DivisionRing K] {q : ℚ} (hq : 0 < q) :
    (q : K) = (q.num.natAbs : K) / q.den := by
  rw [Rat.cast_def, ← Int.cast_natCast q.num.natAbs, Int.natAbs_of_nonneg (Rat.num_pos.mpr hq).le]

theorem eventually_units [Fintype I] (ha : ∀ i, 0 < a i) :
    ∀ᶠ p : ℕ in atTop, ∀ i, (a i : ZMod p) ≠ 0 := by
  apply eventually_all.mpr
  intro i
  filter_upwards [eventually_gt_atTop (a i)] with p hp
  exact mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt (ha i) hp)

variable [Fact p.Prime]

theorem product_split {m n : ℕ} (hm : (m : ZMod p) ≠ 0) (hn : (n : ZMod p) ≠ 0)
    (hs : IsSquare ((m : ZMod p) / n)) : SquareMod p (m * n) := by
  obtain ⟨r, hr⟩ := hs
  have he : (r * n) ^ 2 = (m : ZMod p) * n := by
    rw [mul_pow, sq r, ← hr]
    field_simp
  refine ⟨r * n, ?_, by rw [Nat.cast_mul, he]⟩
  intro hz
  exact mul_ne_zero hm hn (by rw [← he, hz, zero_pow (by decide : 2 ≠ 0)])

theorem pair_split (hs : ∀ i, SquareMod p (a i * b i)) (i : I × I) :
    SquareMod p ((a i.1 * b i.2) * (b i.1 * a i.2)) := by
  obtain ⟨x, hx, hx'⟩ := hs i.1
  obtain ⟨y, hy, hy'⟩ := hs i.2
  refine ⟨x * y, mul_ne_zero hx hy, ?_⟩
  rw [mul_pow, hx', hy', ← Nat.cast_mul, mul_mul_mul_comm (a i.1) (b i.2), mul_comm (b i.2)]

theorem pair_bound {ι : Type} {C : ZMod p → ι} {J : Type} (hk : 0 < k)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hu : ∀ i, (a i : ZMod p) ≠ 0)
    (hc : RatioBound (fun i : I × I ↦ a i.1 * b i.2) (fun i ↦ b i.1 * a i.2) k C)
    (T : Finset J) (f : J → I) (r : J → ZMod p) (t z : ZMod p) (hz : z ≠ 0)
    (he : ∀ i ∈ T, (b (f i) : ZMod p) * (r i) ^ 2 = a (f i) * z ^ 2)
    (hi : ∀ i ∈ T, ∀ j ∈ T, a (f i) * b (f j) = a (f j) * b (f i) → i = j)
    (hr : ∀ i ∈ T, C (t + r i) = C (t - r i)) : T.card < k := by
  by_cases h : T.Nonempty
  · obtain ⟨j, hj⟩ := h
    have hj0 : r j ≠ 0 := by
      intro h0
      apply mul_ne_zero (hu (f j)) (pow_ne_zero 2 hz)
      rw [← he j hj, h0, zero_pow (by decide : 2 ≠ 0), mul_zero]
    apply hc T (fun i ↦ (f i, f j)) t (r j) r hj0 (hr j hj) hr
    · intro i h
      simp only [Nat.cast_mul]
      calc
        _ = (a (f j) : ZMod p) * (b (f i) * r i ^ 2) := by ring
        _ = (a (f i) : ZMod p) * (a (f j) * z ^ 2) := by rw [he i h]; ring
        _ = _ := by rw [← he j hj]; ring
    · intro i h v hv heq
      apply hi i h v hv
      apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (hb (f j)) (ha (f j)))
      rw [mul_mul_mul_comm, heq, mul_mul_mul_comm]
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    exact hk

end Radicals

open Radicals

/-- One coloring controls every sublist of pairwise distinct rational squares.
The exponent bound on the palette is given in integral form. -/
theorem symmetric_coloring {I : Type} [Fintype I] {q : I → ℚ} {k : ℕ}
    (hq : ∀ i, 0 < q i) (hk : 0 < k) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      (∀ i, IsSquare (q i : ZMod p)) → ∃ n : ℕ, ∃ C : ZMod p → Fin n,
        n ^ (k ^ 2) ≤ L * p ∧
        ∀ {J : Type} (T : Finset J) (f : J → I) (r : J → ZMod p) (t z : ZMod p),
          z ≠ 0 → Set.InjOn (q ∘ f) ↑T → (∀ i ∈ T, r i ^ 2 = (q (f i) : ZMod p)) →
          #(T.filter fun i ↦ C (t + r i * z) = C (t - r i * z)) < k := by
  let a := fun i ↦ (q i).num.natAbs
  let b := fun i ↦ (q i).den
  have ha (i : I) : 0 < a i := Int.natAbs_pos.mpr (Rat.num_pos.mpr (hq i)).ne'
  have hb (i : I) : 0 < b i := (q i).pos
  have hq' (i : I) : (a i : ℚ) / b i = q i := by
    simpa only [Rat.cast_id] using (cast_fraction (K := ℚ) (hq i)).symm
  obtain ⟨L, hL, hs⟩ := ratio_coloring_all
    (fun i : I × I ↦ Nat.mul_pos (ha i.1) (hb i.2))
    (fun i ↦ Nat.mul_pos (hb i.1) (ha i.2)) hk
  refine ⟨L, hL, ?_⟩
  filter_upwards [hs, eventually_units ha, eventually_units hb] with p hp hua hub
  intro _ hsplit
  have hu (i : I) : SquareMod p (a i * b i) :=
    product_split (hua i) (hub i) (by rw [← cast_fraction (hq i)]; exact hsplit i)
  obtain ⟨n, C, hn, hc⟩ := hp (pair_split hu)
  refine ⟨n, C, hn, ?_⟩
  intro J T f r t z hz hi hr
  apply pair_bound hk ha hb hua hc _ f (fun i ↦ r i * z) t z hz
  · intro i h
    rw [mul_pow, hr i (mem_filter.mp h).1, cast_fraction (hq (f i))]
    change (b (f i) : ZMod p) * (a (f i) / (b (f i) : ZMod p) * z ^ 2) = _
    have h0 := hub (f i)
    field_simp
  · intro i h j hj he
    apply hi (mem_filter.mp h).1 (mem_filter.mp hj).1
    change q (f i) = q (f j)
    rw [← hq', ← hq', div_eq_div_iff (by exact_mod_cast (hb (f i)).ne')
      (by exact_mod_cast (hb (f j)).ne')]
    exact_mod_cast he
  · exact fun i h ↦ (mem_filter.mp h).2

end Erdos66

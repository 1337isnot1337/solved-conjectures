import Conjectures.ListColourUniversal.Attached
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Few groupings

Lemma 3: over a set of `m = r d` vertices of a `d`-choosable graph at most `r! C ^ m` groupings of
these vertices into sets of size `d` can be realised by attached cliques.
-/

namespace ListColourUniversal

open Finset

universe u

variable {V : Type*}

/-- The pairs `(x, a)` of Lemma 3: `x` lists `r` disjoint `d`-cliques outside `A`, and `a` is a
bijection to `A` such that `x p` is adjacent to `a p` for all `p`. -/
def groupings (G : SimpleGraph V) (A : Finset V) (r d : ℕ) :
    Set ((Fin r × Fin d → V) × (Fin r × Fin d → V)) :=
  {P | Function.Injective P.1 ∧ (∀ p, P.1 p ∉ A) ∧ Set.BijOn P.2 Set.univ A ∧
    (∀ p, G.Adj (P.1 p) (P.2 p)) ∧ ∀ b i j, i ≠ j → G.Adj (P.1 (b, i)) (P.1 (b, j))}

lemma self_pow_le (r : ℕ) : r ^ r ≤ r.factorial * 3 ^ r := by
  have h := Real.pow_div_factorial_le_exp (r : ℝ) (by positivity) r
  rw [div_le_iff₀ (by positivity)] at h
  have h3 : Real.exp (r : ℝ) ≤ 3 ^ r := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) r
  have : (r : ℝ) ^ r ≤ r.factorial * 3 ^ r := by
    rw [mul_comm]
    exact h.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  exact_mod_cast this

/-- The number of ways to choose the neighbours `a` for given cliques `x`. -/
lemma card_neighbours_le {G : SimpleGraph V} {D : ℕ} (hD : Degenerate G D) [DecidableEq V]
    [DecidableRel G.Adj] {A X : Finset V} {I : Type*} [Fintype I] [DecidableEq I] {x : I → V}
    (hx : Function.Injective x) (hxX : ∀ p, x p ∈ X) :
    #(Fintype.piFinset fun p => A.filter fun v => G.Adj (x p) v) ≤
      2 ^ (#(A ∪ X) * (D + 1) ^ 2) := by
  classical
  rw [Fintype.card_piFinset]
  calc ∏ p, #(A.filter fun v => G.Adj (x p) v)
      ≤ ∏ p, 2 ^ #(A.filter fun v => G.Adj (x p) v) :=
        prod_le_prod fun p _ => Nat.lt_two_pow_self.le
    _ = 2 ^ ∑ p, #(A.filter fun v => G.Adj (x p) v) := prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := by
      refine Nat.pow_le_pow_right two_pos (le_trans ?_ (card_cliqueMaps_le hD (A ∪ X) two_pos))
      rw [← card_sigma]
      refine card_le_card_of_injOn (fun q => ![x q.1, q.2]) (fun q hq => ?_) fun q _ q' _ h => ?_
      · obtain ⟨-, h2⟩ := mem_sigma.1 hq
        obtain ⟨hA, hadj⟩ := mem_filter.1 h2
        refine mem_cliqueMaps.2 ⟨fun i => ?_, fun i j hij => ?_⟩
        · fin_cases i
          · exact mem_union_right _ (hxX _)
          · exact mem_union_left _ hA
        · fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · exact hadj
          · exact hadj.symm
          · exact absurd rfl hij
      · obtain ⟨p, v⟩ := q
        obtain ⟨p', v'⟩ := q'
        have h0 : x p = x p' := congrFun h 0
        have h1 : v = v' := congrFun h 1
        rw [hx h0, h1]

/-- **Lemma 3.** For every `d ≥ 1` there is a constant `C` such that for every `d`-choosable graph,
every `r ≥ 1` and every set `A` of `r d` vertices there are at most `r! C ^ (r d)` pairs `(x, a)` as
in `groupings`. -/
theorem exists_groupings_const {d : ℕ} (hd : 1 ≤ d) : ∃ C, 1 ≤ C ∧
    ∀ {V : Type u} {G : SimpleGraph V}, Choosable G d → ∀ r, 1 ≤ r → ∀ A : Finset V, #A = r * d →
      (groupings G A r d).Finite ∧
        (groupings G A r d).ncard ≤ r.factorial * C ^ (r * d) := by
  classical
  obtain ⟨C₁, hC₁⟩ := exists_attached_const.{u} hd
  obtain ⟨D, hD⟩ := exists_degenerate.{u} d
  refine ⟨(3 * (d * (C₁ * (D + 1) ^ d)) + 1) * 2 ^ ((1 + C₁) * (D + 1) ^ 2),
    Nat.mul_pos (by positivity) (by positivity), fun {V G} hG r hr A hA => ?_⟩
  obtain ⟨X, hAX, hXc, hX⟩ := hC₁ hG A (card_pos.1 (hA ▸ Nat.mul_pos hr hd))
  have hDG := hD hG
  let S₁ : Finset (Fin r → Fin d → V) := Fintype.piFinset fun _ => cliqueMaps G X d
  let S : Finset (Σ _ : Fin r → Fin d → V, Fin r × Fin d → V) :=
    (S₁.filter fun x => Function.Injective fun p : Fin r × Fin d => x p.1 p.2).sigma fun x =>
      Fintype.piFinset fun p => A.filter fun v => G.Adj (x p.1 p.2) v
  let e : (Fin r × Fin d → V) × (Fin r × Fin d → V) →
      (Σ _ : Fin r → Fin d → V, Fin r × Fin d → V) := fun P => ⟨fun b i => P.1 (b, i), P.2⟩
  have he : Function.Injective e := by
    rintro ⟨x, a⟩ ⟨x', a'⟩ h
    simp only [e, Sigma.mk.injEq, heq_eq_eq] at h
    obtain ⟨h1, h2⟩ := h
    refine Prod.ext (funext fun p => congrFun (congrFun h1 p.1) p.2) h2
  have hmaps : Set.MapsTo e (groupings G A r d) S := by
    rintro ⟨x, a⟩ ⟨h1, h2, h3, h4, h5⟩
    have h6 : ∀ p, a p ∈ A := fun p => h3.1 (Set.mem_univ p)
    refine mem_coe.2 (mem_sigma.2 ⟨mem_filter.2 ⟨Fintype.mem_piFinset.2 fun b => ?_, h1⟩,
      Fintype.mem_piFinset.2 fun p => mem_filter.2 ⟨h6 p, h4 p⟩⟩)
    exact mem_cliqueMaps.2 ⟨hX _ ⟨h5 b, fun i => ⟨h2 _, a (b, i), h6 _, h4 _⟩⟩, h5 b⟩
  have hfin : (groupings G A r d).Finite :=
    Set.Finite.of_finite_image (S.finite_toSet.subset hmaps.image_subset) he.injOn
  refine ⟨hfin, ?_⟩
  have hAX' : #(A ∪ X) ≤ (1 + C₁) * (r * d) := by
    calc _ ≤ #A + #X := card_union_le _ _
      _ ≤ r * d + C₁ * (r * d) := by rw [hA] at hXc ⊢; omega
      _ = _ := by ring
  calc (groupings G A r d).ncard ≤ (S : Set _).ncard :=
        Set.ncard_le_ncard_of_injOn e (fun _ h => hmaps h) he.injOn S.finite_toSet
    _ = #S := Set.ncard_coe_finset S
    _ ≤ #S₁ * 2 ^ (#(A ∪ X) * (D + 1) ^ 2) := by
        rw [card_sigma]
        refine (sum_le_card_nsmul _ _ (2 ^ (#(A ∪ X) * (D + 1) ^ 2)) fun x hx => ?_).trans ?_
        · obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
          exact card_neighbours_le hDG hx2 fun p =>
            (mem_cliqueMaps.1 (Fintype.mem_piFinset.1 hx1 p.1)).1 p.2
        · exact Nat.mul_le_mul_right _ (card_filter_le _ _)
    _ ≤ (C₁ * (r * d) * (D + 1) ^ d) ^ r *
          2 ^ ((1 + C₁) * (r * d) * (D + 1) ^ 2) := by
        refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ hAX'))
        rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
        refine Nat.pow_le_pow_left ((card_cliqueMaps_le hDG X hd).trans ?_) r
        rw [← hA]
        exact Nat.mul_le_mul_right _ hXc
    _ = r ^ r * (d * (C₁ * (D + 1) ^ d)) ^ r *
          (2 ^ ((1 + C₁) * (D + 1) ^ 2)) ^ (r * d) := by
        rw [← pow_mul, ← mul_pow]
        congr 2 <;> ring
    _ ≤ (r.factorial * 3 ^ r) * (d * (C₁ * (D + 1) ^ d)) ^ r *
          (2 ^ ((1 + C₁) * (D + 1) ^ 2)) ^ (r * d) := by
        gcongr
        exact self_pow_le r
    _ = r.factorial * (3 * (d * (C₁ * (D + 1) ^ d))) ^ r *
          (2 ^ ((1 + C₁) * (D + 1) ^ 2)) ^ (r * d) := by rw [mul_pow 3]; ring
    _ ≤ r.factorial * (3 * (d * (C₁ * (D + 1) ^ d)) + 1) ^ (r * d) *
          (2 ^ ((1 + C₁) * (D + 1) ^ 2)) ^ (r * d) := by
        refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)
        calc _ ≤ (3 * (d * (C₁ * (D + 1) ^ d)) + 1) ^ r := Nat.pow_le_pow_left (Nat.le_succ _) r
          _ ≤ _ := Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_mul_of_pos_right r hd)
    _ = _ := by rw [mul_assoc, ← mul_pow]

/-- The choice of `r`: the number of groupings that can be realised is at most half of `m!`. -/
lemma exists_round_size {d C : ℕ} (hd : 2 ≤ d) (hC : 1 ≤ C) :
    ∃ r, 1 ≤ r ∧ 2 * (r.factorial * C ^ (r * d)) ≤ (r * d).factorial := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hd
  refine ⟨2 * C ^ 2, by have := Nat.pow_le_pow_left hC 2; omega, ?_⟩
  set r := 2 * C ^ 2 with hr
  have hr1 : 1 ≤ r := by have := Nat.pow_le_pow_left hC 2; omega
  have h1 := Nat.factorial_mul_pow_le_factorial (m := r) (n := r * (1 + e))
  have h2 : r + r * (1 + e) = r * (2 + e) := by ring
  rw [h2] at h1
  refine le_trans ?_ h1
  have h3 : 2 * C ^ (r * (2 + e)) ≤ (r + 1) ^ (r * (1 + e)) := by
    calc 2 * C ^ (r * (2 + e)) ≤ 2 ^ (r * (1 + e)) * C ^ (2 * (r * (1 + e))) := by
          refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right hC ?_)
          · exact Nat.le_self_pow (Nat.mul_ne_zero (by omega) (by omega)) 2
          · nlinarith
      _ = r ^ (r * (1 + e)) := by rw [pow_mul C, ← mul_pow]
      _ ≤ _ := Nat.pow_le_pow_left (Nat.le_succ r) _
  calc _ = r.factorial * (2 * C ^ (r * (2 + e))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h3

end ListColourUniversal

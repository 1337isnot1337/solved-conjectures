import Conjectures.HallTenenbaumMinimum.UpperRecord

/-!
# Hall–Tenenbaum minimum: integers with a large power of a small prime

The first step of Section 3 of `SIEVE.md` discards the integers `n` whose shifts carry powers of
the primes up to `P ^ 2` with product above `x ^ η`. Their contribution is at most a constant
times `(v - u) F(1)`.
-/

namespace HallTenenbaumMinimum

open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

/-- The part of the shifts of `n` supported on the primes of `S`. -/
noncomputable def smoothPart (h : ι → ℕ) (S : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ p ∈ S, (p : ℝ) ^ emax h n p

theorem count_dvd_le (q c : ℕ) (hq : 0 < q) {u v : ℕ} (huv : u ≤ v) :
    (((Ioc u v).filter (fun n => q ∣ n + c)).card : ℝ) ≤ ((v : ℝ) - u) / q + 1 := by
  have h1 := (classes_dvd q c hq).count_near huv
  rw [abs_le] at h1
  push_cast at h1
  rw [one_mul] at h1
  have h2 := sub_le_iff_le_add.1 h1.2
  convert h2 using 1
  · congr 2
    ext n
    simp only [mem_filter]
  · ring

/-- **The discarded integers.** -/
theorem discard_bound [Nonempty ι] {f : ι → ArithmeticFunction ℝ} {b : ι → ℝ} {B : ℝ}
    (hf : MultData f b B) (h : ι → ℕ) (ℓ : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {η : ℝ}
    (hη : 0 < η) : ∃ C : ℝ, 0 < C ∧
    ∀ (F : (ι → ℝ) → ℝ) (D : ℝ), TestFunction F D → D ≤ 2 ^ ℓ → ∀ x : ℝ, 1 ≤ x →
    ∀ u v : ℕ, u ≤ v → x ^ η ≤ (v : ℝ) - u → (∀ i, ((v + h i : ℕ) : ℝ) ≤ x ^ 2) →
      ∑ n ∈ (Ioc u v).filter (fun n => x ^ η < smoothPart h S n), F (fun i => f i (n + h i)) ≤
        C * ((v : ℝ) - u) * F (fun _ => 1) := by
  set s := S.card with hs
  set ε := η / (2 * (s + 1)) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨Ccr, hCcr, hcr⟩ := crude_bound hf ℓ hε0
  refine ⟨2 * (s + 1) * Fintype.card ι * Ccr, by positivity, fun F D hF hD x hx u v huv hxv hvx => ?_⟩
  set θ := η / (s + 1) with hθ
  have hθ0 : 0 < θ := by positivity
  have hεθ : ε ≤ θ := by
    rw [hε, hθ]; apply div_le_div_of_nonneg_left hη.le (by positivity); linarith
  have hθη : θ ≤ η := by
    rw [hθ, div_le_iff₀ (by positivity)]; nlinarith [show (0 : ℝ) ≤ s by positivity]
  have hF1 : 0 ≤ F (fun _ => 1) := hF.nonneg _ (fun _ => le_rfl)
  -- the least power above `x ^ θ`
  have hex : ∀ p ∈ S, ∃ a : ℕ, x ^ θ < (p : ℝ) ^ a := fun p hp =>
    pow_unbounded_of_one_lt _ (by exact_mod_cast (hS p hp).one_lt)
  set a : ℕ → ℕ := fun p => if hp : p ∈ S then Nat.find (hex p hp) else 0 with ha
  have hcover : (Ioc u v).filter (fun n => x ^ η < smoothPart h S n) ⊆
      S.biUnion (fun p => univ.biUnion (fun i =>
        (Ioc u v).filter (fun n => p ^ a p ∣ n + h i))) := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := mem_filter.1 hn
    have hn0 : 1 ≤ n := by have := (mem_Ioc.1 hn1).1; omega
    by_contra hno
    have hall : ∀ p ∈ S, (p : ℝ) ^ emax h n p ≤ x ^ θ := by
      intro p hp
      by_contra hlt
      push Not at hlt
      apply hno
      refine mem_biUnion.2 ⟨p, hp, mem_biUnion.2 ⟨imax h n p, mem_univ _, mem_filter.2 ⟨hn1, ?_⟩⟩⟩
      have h1 : a p ≤ emax h n p := by
        simp only [ha, dite_eq_left hp]; exact Nat.find_min' (hex p hp) hlt
      rw [emax_eq] at h1
      exact (pow_dvd_pow p h1).trans (Nat.ordProj_dvd _ _)
    have h2 : smoothPart h S n ≤ (x ^ θ) ^ s := by
      unfold smoothPart
      rw [hs, ← prod_const]
      exact prod_le_prod₀ (fun p _ => by positivity) hall
    have h3 : (x ^ θ) ^ s ≤ x ^ η := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      apply Real.rpow_le_rpow_of_exponent_le hx
      rw [hθ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hpt : ∀ n ∈ Ioc u v, F (fun i => f i (n + h i)) ≤ Ccr * x ^ ε * F (fun _ => 1) := by
    intro n hn
    have hn0 : 1 ≤ n := by have := (mem_Ioc.1 hn).1; omega
    refine hcr F D hF hD x hx (fun i => n + h i) (fun i => by omega) (fun i => ?_)
    refine le_trans ?_ (hvx i)
    exact_mod_cast Nat.add_le_add_right (mem_Ioc.1 hn).2 _
  have hcount : ∀ p ∈ S, ∀ i, (((Ioc u v).filter (fun n => p ^ a p ∣ n + h i)).card : ℝ) ≤
      ((v : ℝ) - u) / x ^ θ + 1 := by
    intro p hp i
    have h1 := count_dvd_le (p ^ a p) (h i) (pow_pos (hS p hp).pos _) huv
    have h2 : x ^ θ < (p : ℝ) ^ a p := by
      simp only [ha, dite_eq_left hp]; exact Nat.find_spec (hex p hp)
    have hvu : 0 ≤ (v : ℝ) - u := le_trans (by positivity) hxv
    push_cast at h1
    have h3 : ((v : ℝ) - u) / (p : ℝ) ^ a p ≤ ((v : ℝ) - u) / x ^ θ :=
      div_le_div_of_nonneg_left hvu (by positivity) h2.le
    linarith
  have hcard : (((Ioc u v).filter (fun n => x ^ η < smoothPart h S n)).card : ℝ) ≤
      s * (Fintype.card ι * (((v : ℝ) - u) / x ^ θ + 1)) := by
    have h1 := card_le_card hcover
    have h2 := card_biUnion_le (s := S) (t := fun p => univ.biUnion (fun i =>
        (Ioc u v).filter (fun n => p ^ a p ∣ n + h i)))
    have h3 : ((S.biUnion (fun p => univ.biUnion (fun i =>
        (Ioc u v).filter (fun n => p ^ a p ∣ n + h i)))).card : ℝ) ≤
        ∑ p ∈ S, ∑ i : ι, (((Ioc u v).filter (fun n => p ^ a p ∣ n + h i)).card : ℝ) := by
      refine (Nat.cast_le.2 h2).trans ?_
      push_cast
      exact sum_le_sum fun p _ => by exact_mod_cast card_biUnion_le
    refine (Nat.cast_le.2 h1).trans (h3.trans ?_)
    calc _ ≤ ∑ p ∈ S, ∑ i : ι, (((v : ℝ) - u) / x ^ θ + 1) :=
          sum_le_sum fun p hp => sum_le_sum fun i _ => hcount p hp i
      _ = _ := by simp [hs]; ring
  have hxε : x ^ ε ≤ x ^ θ := Real.rpow_le_rpow_of_exponent_le hx hεθ
  have hxεv : x ^ ε ≤ (v : ℝ) - u :=
    (Real.rpow_le_rpow_of_exponent_le hx (hεθ.trans hθη)).trans hxv
  have hxθ0 : 0 < x ^ θ := by positivity
  calc _ ≤ ∑ n ∈ (Ioc u v).filter (fun n => x ^ η < smoothPart h S n),
        Ccr * x ^ ε * F (fun _ => 1) := sum_le_sum fun n hn => hpt n (mem_filter.1 hn).1
    _ = (((Ioc u v).filter (fun n => x ^ η < smoothPart h S n)).card : ℝ) *
        (Ccr * x ^ ε * F (fun _ => 1)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ s * (Fintype.card ι * (((v : ℝ) - u) / x ^ θ + 1)) * (Ccr * x ^ ε * F (fun _ => 1)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = s * Fintype.card ι * Ccr * F (fun _ => 1) *
        (((v : ℝ) - u) * (x ^ ε / x ^ θ) + x ^ ε) := by ring
    _ ≤ s * Fintype.card ι * Ccr * F (fun _ => 1) * (((v : ℝ) - u) * 1 + ((v : ℝ) - u)) := by
        have hvu : 0 ≤ (v : ℝ) - u := le_trans (by positivity) hxv
        have h1 : x ^ ε / x ^ θ ≤ 1 := by rw [div_le_one hxθ0]; exact hxε
        gcongr
    _ ≤ _ := by
        have hvu : 0 ≤ (v : ℝ) - u := le_trans (by positivity) hxv
        have : (s : ℝ) * Fintype.card ι * Ccr * F (fun _ => 1) * ((v : ℝ) - u) ≤
            (s + 1) * Fintype.card ι * Ccr * F (fun _ => 1) * ((v : ℝ) - u) := by gcongr; linarith
        nlinarith

end HallTenenbaumMinimum

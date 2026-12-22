import Conjectures.Erdos1192QuadraticEnergy.LowerBound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Bounded unions of colours and digit encoding

* `energy_mono`: energy is monotone in the set.
* `energy_lower_bound_union`: part 1 of the theorem for a union of `s` colours.
* `energy_le_digit_energy`: encoding vectors over `ZMod p` by base-`p` digits loses at most the
  factor `r^m` in energy (Section 5 of `PROOF.md`).
* `digit_energy_lower_bound_int`, `digit_energy_lower_bound_zmod`: the lower bound for sets of
  integers, or of residues modulo `p^m`, that contain the encoded points.
-/

namespace Erdos1192QuadraticEnergy

open Finset MvPolynomial

/-- Energy is monotone in the set. -/
lemma energy_mono {G : Type*} [AddCommMonoid G] [DecidableEq G] (r : ℕ) {B B' : Finset G}
    (h : B ⊆ B') : energy r B ≤ energy r B' := by
  unfold energy
  refine card_le_card (filter_subset_filter _ (product_subset_product ?_ ?_)) <;>
  exact Fintype.piFinset_subset _ _ fun _ => h

/-- **Theorem (A), part 1, for a bounded number of colours.** If `B` contains at least `c p^d`
distinct points, each of the form `Q_i(x) + e` with `e ∈ T_i` for one of `s` colours `i`, each
`Q_i` of total degree at most two and `|r T_i| ≤ p^h`, then `E_r(B) ≥ C p^(rd) (1 + p^(δ-h))`,
where `C > 0` depends only on `r, d, s, c`. -/
theorem energy_lower_bound_union (r d s : ℕ) (hr : 3 ≤ r) (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime], r < p →
      ∀ (m h : ℕ) (Q : Fin s → Fin m → MvPolynomial (Fin d) (ZMod p)),
      (∀ i j, (Q i j).totalDegree ≤ 2) →
      ∀ (T : Fin s → Finset (Fin m → ZMod p)) (B : Finset (Fin m → ZMod p)),
      (∀ i, #(sumset r (T i)) ≤ p ^ h) →
      c * (p : ℝ) ^ d ≤ #{y ∈ B | ∃ i, ∃ x : Fin d → ZMod p, ∃ e ∈ T i,
          y = (fun j => eval x (Q i j)) + e} →
      C * (p : ℝ) ^ (r * d) * (1 + (p : ℝ) ^ ((delta r d : ℤ) - h)) ≤ energy r B := by
  classical
  obtain ⟨C, hC, hlow⟩ := energy_lower_bound r d hr (c / (s + 1)) (by positivity)
  refine ⟨C, hC, ?_⟩
  intro p _ hrp m h Q hQ T B hT hP
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  by_contra hcon
  have hsmall : ∀ i, (#{y ∈ B | ∃ x : Fin d → ZMod p, ∃ e ∈ T i,
      y = (fun j => eval x (Q i j)) + e} : ℝ) ≤ c / (s + 1) * (p : ℝ) ^ d := by
    intro i
    by_contra hi
    exact hcon (hlow p hrp m h (Q i) (hQ i) (T i) B (hT i) (not_le.1 hi).le)
  have hsub : #{y ∈ B | ∃ i, ∃ x : Fin d → ZMod p, ∃ e ∈ T i,
      y = (fun j => eval x (Q i j)) + e} ≤
      ∑ i, #{y ∈ B | ∃ x : Fin d → ZMod p, ∃ e ∈ T i, y = (fun j => eval x (Q i j)) + e} := by
    refine (card_le_card ?_).trans card_biUnion_le
    intro y hy
    obtain ⟨hyB, i, hi⟩ := mem_filter.1 hy
    exact mem_biUnion.2 ⟨i, mem_univ i, mem_filter.2 ⟨hyB, hi⟩⟩
  have hsum : c * (p : ℝ) ^ d ≤ s * (c / (s + 1) * (p : ℝ) ^ d) := by
    calc c * (p : ℝ) ^ d ≤ _ := hP
      _ ≤ _ := by exact_mod_cast hsub
      _ ≤ ∑ _i : Fin s, c / (s + 1) * (p : ℝ) ^ d := sum_le_sum fun i _ => hsmall i
      _ = _ := by simp
  have hX : 0 < c / (s + 1) * (p : ℝ) ^ d := by positivity
  have hEq : c * (p : ℝ) ^ d = (s + 1) * (c / (s + 1) * (p : ℝ) ^ d) := by
    field_simp
  linarith

section Collisions

variable {α β γ : Type*} [DecidableEq β] [DecidableEq γ]

/-- If `f = q ∘ g` on `A` and `q` is at most `L`-to-one on `g(A)`, then `f` has at most `L` times
as many collisions as `g`. -/
lemma card_collisions_le_mul (A : Finset α) (g : α → β) (q : β → γ) (L : ℕ)
    (hL : ∀ w, #{v ∈ A.image g | q v = w} ≤ L) :
    #{x ∈ A ×ˢ A | q (g x.1) = q (g x.2)} ≤ L * #{x ∈ A ×ˢ A | g x.1 = g x.2} := by
  rw [card_collisions_eq A g, card_collisions_eq A (fun a => q (g a))]
  have hfib : ∀ w, #{a ∈ A | q (g a) = w} =
      ∑ v ∈ A.image g with q v = w, #{a ∈ A | g a = v} := by
    intro w
    rw [card_eq_sum_card_fiberwise (f := g) (t := {v ∈ A.image g | q v = w})]
    · refine sum_congr rfl fun v hv => ?_
      congr 1
      ext a
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨ha, _⟩, h⟩
        exact ⟨ha, h⟩
      · rintro ⟨ha, rfl⟩
        exact ⟨⟨ha, (mem_filter.1 hv).2⟩, rfl⟩
    · intro a ha
      have ha' := mem_filter.1 (mem_coe.1 ha)
      exact mem_coe.2 (mem_filter.2 ⟨mem_image_of_mem g ha'.1, ha'.2⟩)
  calc ∑ w ∈ A.image (fun a => q (g a)), #{a ∈ A | q (g a) = w} ^ 2
      ≤ ∑ w ∈ A.image (fun a => q (g a)),
          L * ∑ v ∈ A.image g with q v = w, #{a ∈ A | g a = v} ^ 2 := by
        refine sum_le_sum fun w _ => ?_
        rw [hfib w]
        exact sq_sum_le_card_mul_sum_sq.trans (Nat.mul_le_mul_right _ (hL w))
    _ = L * ∑ v ∈ A.image g, #{a ∈ A | g a = v} ^ 2 := by
        rw [← mul_sum]
        congr 1
        refine sum_fiberwise_of_maps_to ?_ _
        intro v hv
        obtain ⟨a, ha, rfl⟩ := mem_image.1 hv
        exact mem_image_of_mem (fun a => q (g a)) ha

end Collisions

section Digits

variable {p m : ℕ} [Fact p.Prime]

/-- The integer with base-`p` digits `v 0, v 1, …`, each digit in `[0, p-1]`. -/
def digitEncode (v : Fin m → ZMod p) : ℕ := ∑ j, (v j).val * p ^ (j : ℕ)

lemma digitEncode_eq (v : Fin m → ZMod p) :
    digitEncode v = (finFunctionFinEquiv fun j => (⟨(v j).val, ZMod.val_lt _⟩ : Fin p) : ℕ) := by
  rw [finFunctionFinEquiv_apply]
  rfl

lemma digitEncode_lt (v : Fin m → ZMod p) : digitEncode v < p ^ m := by
  rw [digitEncode_eq]
  exact Fin.is_lt _

lemma digitEncode_injective : Function.Injective (digitEncode (p := p) (m := m)) := by
  intro v w h
  rw [digitEncode_eq, digitEncode_eq] at h
  have h' := finFunctionFinEquiv.injective (Fin.ext h)
  funext j
  exact ZMod.val_injective p (congrArg Fin.val (congrFun h' j))

/-- **Digit encoding loses at most `r^m`.** Let `χ` be an additive map from the integers `≥ 0`
that is injective on the encodings of `B` (for instance the inclusion in `ℤ`, or reduction modulo
`p^m`). Then `E_r(B) ≤ r^m E_r(χ(encoding of B))`. -/
theorem energy_le_digit_energy {H : Type*} [AddCommMonoid H] [DecidableEq H] {r : ℕ} (hr : 1 ≤ r)
    (B : Finset (Fin m → ZMod p)) (χ : ℕ →+ H)
    (hχ : Set.InjOn (fun v => χ (digitEncode v)) (B : Set (Fin m → ZMod p))) :
    energy r B ≤ r ^ m * energy r (B.image fun v => χ (digitEncode v)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  set A := Fintype.piFinset fun _ : Fin r => B with hA
  let g : (Fin r → Fin m → ZMod p) → Fin m → ℕ := fun u j => ∑ i, (u i j).val
  let q : (Fin m → ℕ) → Fin m → ZMod p := fun n j => (n j : ZMod p)
  have hqg : ∀ u, q (g u) = ∑ i, u i := by
    intro u
    funext j
    simp [q, g]
  have hglt : ∀ u j, g u j < r * p := by
    intro u j
    calc g u j < ∑ _i : Fin r, p :=
          sum_lt_sum_of_nonempty ⟨⟨0, hr⟩, mem_univ _⟩ fun i _ => ZMod.val_lt _
      _ = r * p := by simp
  have hL : ∀ w, #{v ∈ A.image g | q v = w} ≤ r ^ m := by
    intro w
    have hcard : #(Fintype.piFinset fun _ : Fin m => range r) = r ^ m := by simp
    rw [← hcard]
    refine card_le_card_of_injOn (fun n j => n j / p) ?_ ?_
    · intro n hn
      obtain ⟨hn, _⟩ := mem_filter.1 (mem_coe.1 hn)
      obtain ⟨u, _, rfl⟩ := mem_image.1 hn
      exact mem_coe.2 (Fintype.mem_piFinset.2 fun j =>
        mem_range.2 ((Nat.div_lt_iff_lt_mul hp).2 (hglt u j)))
    · intro n hn n' hn' h
      have h1 := (mem_filter.1 (mem_coe.1 hn)).2
      have h2 := (mem_filter.1 (mem_coe.1 hn')).2
      funext j
      have hmod : n j % p = n' j % p :=
        (ZMod.natCast_eq_natCast_iff' _ _ _).1 (congrFun (h1.trans h2.symm) j)
      have hdiv : n j / p = n' j / p := congrFun h j
      rw [← Nat.div_add_mod (n j) p, ← Nat.div_add_mod (n' j) p, hmod, hdiv]
  have hcoll := card_collisions_le_mul A g q (r ^ m) hL
  simp only [hqg] at hcoll
  refine hcoll.trans (Nat.mul_le_mul_left _ ?_)
  have hsum : ∀ u : Fin r → Fin m → ZMod p,
      ∑ i, χ (digitEncode (u i)) = χ (∑ j, g u j * p ^ (j : ℕ)) := by
    intro u
    rw [← map_sum]
    congr 1
    simp only [digitEncode, g, sum_mul]
    exact sum_comm
  unfold energy
  refine card_le_card_of_injOn
    (fun uv => (fun i => χ (digitEncode (uv.1 i)), fun i => χ (digitEncode (uv.2 i)))) ?_ ?_
  · intro uv huv
    obtain ⟨huv, hgg⟩ := mem_filter.1 (mem_coe.1 huv)
    obtain ⟨hu, hv⟩ := mem_product.1 huv
    refine mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨?_, ?_⟩, ?_⟩)
    · exact Fintype.mem_piFinset.2 fun i =>
        mem_image_of_mem (fun v => χ (digitEncode v)) (Fintype.mem_piFinset.1 hu i)
    · exact Fintype.mem_piFinset.2 fun i =>
        mem_image_of_mem (fun v => χ (digitEncode v)) (Fintype.mem_piFinset.1 hv i)
    · simp only [hsum, hgg]
  · intro uv huv uv' huv' h
    obtain ⟨hu, hv⟩ := mem_product.1 (mem_filter.1 (mem_coe.1 huv)).1
    obtain ⟨hu', hv'⟩ := mem_product.1 (mem_filter.1 (mem_coe.1 huv')).1
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · exact hχ (Fintype.mem_piFinset.1 hu i) (Fintype.mem_piFinset.1 hu' i)
        (congrFun (congrArg Prod.fst h) i)
    · exact hχ (Fintype.mem_piFinset.1 hv i) (Fintype.mem_piFinset.1 hv' i)
        (congrFun (congrArg Prod.snd h) i)

end Digits

/-- The lower bound after digit encoding, for any additive map `χ` injective on the encoded
points and any finite set `S` containing their images. -/
theorem digit_energy_lower_bound (r d m s : ℕ) (hr : 3 ≤ r) (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {H : Type*} [AddCommMonoid H] [DecidableEq H]
      (p : ℕ) [Fact p.Prime], r < p →
      ∀ (h : ℕ) (Q : Fin s → Fin m → MvPolynomial (Fin d) (ZMod p)),
      (∀ i j, (Q i j).totalDegree ≤ 2) →
      ∀ (T : Fin s → Finset (Fin m → ZMod p)) (B : Finset (Fin m → ZMod p)),
      (∀ i, #(sumset r (T i)) ≤ p ^ h) →
      c * (p : ℝ) ^ d ≤ #{y ∈ B | ∃ i, ∃ x : Fin d → ZMod p, ∃ e ∈ T i,
          y = (fun j => eval x (Q i j)) + e} →
      ∀ χ : ℕ →+ H, Set.InjOn (fun v => χ (digitEncode v)) (B : Set (Fin m → ZMod p)) →
      ∀ S : Finset H, (∀ v ∈ B, χ (digitEncode v) ∈ S) →
      C * (p : ℝ) ^ (r * d) * (1 + (p : ℝ) ^ ((delta r d : ℤ) - h)) ≤ energy r S := by
  obtain ⟨C, hC, hlow⟩ := energy_lower_bound_union r d s hr c hc
  have hr0 : (0 : ℝ) < (r : ℝ) ^ m := by
    have : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    positivity
  refine ⟨C / (r : ℝ) ^ m, by positivity, ?_⟩
  intro H _ _ p _ hrp h Q hQ T B hT hP χ hχ S hS
  have h1 := hlow p hrp m h Q hQ T B hT hP
  have h2 : energy r B ≤ r ^ m * energy r S :=
    (energy_le_digit_energy (by omega) B χ hχ).trans
      (Nat.mul_le_mul_left _ (energy_mono r (image_subset_iff.2 hS)))
  have h3 : (energy r B : ℝ) ≤ (r : ℝ) ^ m * energy r S := by exact_mod_cast h2
  rw [show C / (r : ℝ) ^ m * (p : ℝ) ^ (r * d) * (1 + (p : ℝ) ^ ((delta r d : ℤ) - h)) =
    (C * (p : ℝ) ^ (r * d) * (1 + (p : ℝ) ^ ((delta r d : ℤ) - h))) / (r : ℝ) ^ m by ring,
    div_le_iff₀ hr0]
  linarith

/-- **The loss survives digit encoding, in the integers.** Any finite `S ⊆ ℤ` containing the
base-`p` encodings of `B` satisfies the lower bound of `energy_lower_bound_union`, with a constant
depending only on `r, d, m, s, c`. -/
theorem digit_energy_lower_bound_int (r d m s : ℕ) (hr : 3 ≤ r) (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime], r < p →
      ∀ (h : ℕ) (Q : Fin s → Fin m → MvPolynomial (Fin d) (ZMod p)),
      (∀ i j, (Q i j).totalDegree ≤ 2) →
      ∀ (T : Fin s → Finset (Fin m → ZMod p)) (B : Finset (Fin m → ZMod p)),
      (∀ i, #(sumset r (T i)) ≤ p ^ h) →
      c * (p : ℝ) ^ d ≤ #{y ∈ B | ∃ i, ∃ x : Fin d → ZMod p, ∃ e ∈ T i,
          y = (fun j => eval x (Q i j)) + e} →
      ∀ S : Finset ℤ, (∀ v ∈ B, (digitEncode v : ℤ) ∈ S) →
      C * (p : ℝ) ^ (r * d) * (1 + (p : ℝ) ^ ((delta r d : ℤ) - h)) ≤ energy r S := by
  obtain ⟨C, hC, hlow⟩ := digit_energy_lower_bound r d m s hr c hc
  refine ⟨C, hC, ?_⟩
  intro p _ hrp h Q hQ T B hT hP S hS
  refine hlow p hrp h Q hQ T B hT hP (Nat.castAddMonoidHom ℤ) ?_ S hS
  intro v _ w _ hvw
  exact digitEncode_injective (Int.ofNat.inj hvw)

/-- **The loss survives digit encoding, modulo `p^m`.** The same for sets of residues modulo
`p^m` containing the reductions of the encodings of `B`. -/
theorem digit_energy_lower_bound_zmod (r d m s : ℕ) (hr : 3 ≤ r) (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime], r < p →
      ∀ (h : ℕ) (Q : Fin s → Fin m → MvPolynomial (Fin d) (ZMod p)),
      (∀ i j, (Q i j).totalDegree ≤ 2) →
      ∀ (T : Fin s → Finset (Fin m → ZMod p)) (B : Finset (Fin m → ZMod p)),
      (∀ i, #(sumset r (T i)) ≤ p ^ h) →
      c * (p : ℝ) ^ d ≤ #{y ∈ B | ∃ i, ∃ x : Fin d → ZMod p, ∃ e ∈ T i,
          y = (fun j => eval x (Q i j)) + e} →
      ∀ S : Finset (ZMod (p ^ m)), (∀ v ∈ B, (digitEncode v : ZMod (p ^ m)) ∈ S) →
      C * (p : ℝ) ^ (r * d) * (1 + (p : ℝ) ^ ((delta r d : ℤ) - h)) ≤ energy r S := by
  obtain ⟨C, hC, hlow⟩ := digit_energy_lower_bound r d m s hr c hc
  refine ⟨C, hC, ?_⟩
  intro p _ hrp h Q hQ T B hT hP S hS
  refine hlow p hrp h Q hQ T B hT hP (Nat.castAddMonoidHom (ZMod (p ^ m))) ?_ S hS
  intro v _ w _ hvw
  have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hvw
  rw [Nat.mod_eq_of_lt (digitEncode_lt v), Nat.mod_eq_of_lt (digitEncode_lt w)] at hmod
  exact digitEncode_injective hmod

end Erdos1192QuadraticEnergy

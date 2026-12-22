import Conjectures.Erdos1192QuadraticEnergy.LowerBound
import Conjectures.Erdos1192QuadraticEnergy.Cubic
import Conjectures.Erdos1192QuadraticEnergy.Encoding
import Mathlib.Tactic

/-!
# Erdős Problem 1192: how many nonquadratic coordinates does a finite construction need?

Formalization of Theorem (A) of `results/erdos-1192-quadratic-energy/PROOF.md`.

Fix `r ≥ 3`, `d`, a prime `p > r`, `k = min(d, r-1)` and `δ = k(r-1) - k(k+1)/2`.
`E_r(B)` (`Erdos1192QuadraticEnergy.energy`) is the number of ordered pairs of `r`-tuples from
`B` with equal sums.

* `energy_lower_bound` (part 1): if `B ⊆ 𝔽_p^m` contains at least `c p^d` distinct points
  `Q(x) + e` with `Q` a family of polynomials of total degree at most two and `e ∈ T`,
  `|rT| ≤ p^h`, then `E_r(B) ≥ C p^(rd) (1 + p^(δ-h))`, with `C > 0` depending only on
  `r, d, c`.
* `graph_energy_lower`: the same lower bound for every graph `{(x, Q₀(x), f(x))}` with `Q₀`
  quadratic and `f` arbitrary with `h` coordinates.
* `graph_energy_upper` (part 2): for every `0 ≤ h ≤ (r-1)d` there are graphs
  `{(x, Q₀(x), f(x))}` with `(r-1)d - h` quadratic coordinates and `h` coordinates of degree at
  most `r` such that `E_r(B) ≤ K p^(rd) (1 + p^(δ-h))`, `K` depending only on `r, d`.
* `graph_threshold_sharp`: both bounds together.
* `graph_energy_upper_cubic`, `graph_threshold_sharp_cubic`: the cubic refinement; for
  `d ≥ 2r - 4` the `h` nonquadratic coordinates can be taken of total degree at most three.

* `delta_le_of_bounded_energy`, `energy_threshold_iff`, `energy_threshold_iff_cubic`: energy
  `O(p^(rd))` uniformly in `p` is possible exactly when `h ≥ δ`.
* `energy_lower_bound_union` (in `Encoding.lean`): part 1 for a bounded number of colours.
* `digit_energy_lower_bound_int`, `digit_energy_lower_bound_zmod` (in `Encoding.lean`): the
  lower bound after digit encoding (Section 5 of `PROOF.md`).

Theorem (B) on signed translates (`SIGNED.md`) is not formalized here.
-/

namespace Erdos1192QuadraticEnergy

open Finset MvPolynomial

/-- The graph `{(x, Q₀(x), f(x)) : x ∈ 𝔽^d}` of a family of polynomials. -/
noncomputable def graphSet {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d b h : ℕ}
    (Q0 : Fin b → MvPolynomial (Fin d) F) (f : Fin h → MvPolynomial (Fin d) F) :
    Finset ((Fin d → F) × (Fin b → F) × (Fin h → F)) :=
  univ.image fun x => (x, fun j => eval x (Q0 j), fun j => eval x (f j))

/-- Real-number packaging of the natural-number averaging bound. -/
lemma real_upper_of_nat {p n d b h D L E : ℕ} (hp : 0 < p) (hbh : b + h = n * d)
    (hE : E * p ^ (n * d) ≤ p ^ ((n + 1) * d) * p ^ (n * d) +
      p ^ b * (D * p ^ ((n + 1) * d + delta (n + 1) d)) + p ^ (n * d) * (L * p ^ ((n + 1) * d))) :
    (E : ℝ) ≤ (1 + L + D) * (p : ℝ) ^ ((n + 1) * d) *
      (1 + (p : ℝ) ^ ((delta (n + 1) d : ℤ) - h)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hR : (E : ℝ) * (p : ℝ) ^ (n * d) ≤
      (p : ℝ) ^ ((n + 1) * d) * (p : ℝ) ^ (n * d) +
        (p : ℝ) ^ b * (D * (p : ℝ) ^ ((n + 1) * d + delta (n + 1) d)) +
        (p : ℝ) ^ (n * d) * (L * (p : ℝ) ^ ((n + 1) * d)) := by
    exact_mod_cast hE
  have hz : (p : ℝ) ^ b * (p : ℝ) ^ ((n + 1) * d + delta (n + 1) d) =
      (p : ℝ) ^ ((n + 1) * d) * (p : ℝ) ^ ((delta (n + 1) d : ℤ) - h) * (p : ℝ) ^ (n * d) := by
    have hp0' : (p : ℝ) ≠ 0 := hp0.ne'
    simp only [← zpow_natCast]
    rw [← zpow_add₀ hp0', ← zpow_add₀ hp0', ← zpow_add₀ hp0']
    congr 1
    push_cast
    have : ((b : ℕ) : ℤ) = (n * d : ℕ) - h := by omega
    push_cast at this
    rw [this]
    ring
  have hpos : (0 : ℝ) < (p : ℝ) ^ (n * d) := by positivity
  have hX : 0 ≤ (p : ℝ) ^ ((n + 1) * d) := by positivity
  have hY : 0 ≤ (p : ℝ) ^ ((n + 1) * d) * (p : ℝ) ^ ((delta (n + 1) d : ℤ) - h) := by
    positivity
  have hE' : (E : ℝ) ≤ (1 + (L : ℝ)) * (p : ℝ) ^ ((n + 1) * d) +
      (D : ℝ) * ((p : ℝ) ^ ((n + 1) * d) * (p : ℝ) ^ ((delta (n + 1) d : ℤ) - h)) := by
    refine le_of_mul_le_mul_right ?_ hpos
    calc (E : ℝ) * (p : ℝ) ^ (n * d) ≤ _ := hR
      _ = _ := by
        rw [show (p : ℝ) ^ b * ((D : ℝ) * (p : ℝ) ^ ((n + 1) * d + delta (n + 1) d)) =
          (D : ℝ) * ((p : ℝ) ^ b * (p : ℝ) ^ ((n + 1) * d + delta (n + 1) d)) by ring, hz]
        ring
  have hD : (0 : ℝ) ≤ D := by positivity
  have hL : (0 : ℝ) ≤ 1 + (L : ℝ) := by positivity
  nlinarith

lemma ne_zero_of_le_prime {p r : ℕ} [Fact p.Prime] (hrp : r < p) :
    ∀ k, 1 ≤ k → k ≤ r → ((k : ℕ) : ZMod p) ≠ 0 := by
  intro k hk1 hk2
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hdvd
  exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)

/-- **Theorem (A), part 2 (matching graphs).** For `r ≥ 3` there is `K > 0` depending only on
`r` and `d` such that for every prime `p > r` and every `0 ≤ h ≤ (r-1)d` there exist
`(r-1)d - h` polynomials `Q₀` of total degree at most two and `h` polynomials `f` of total degree
at most `r` whose graph `B = {(x, Q₀(x), f(x))}` in `𝔽_p^d × 𝔽_p^((r-1)d-h) × 𝔽_p^h ≅ 𝔽_p^(rd)`
satisfies `E_r(B) ≤ K p^(rd) (1 + p^(δ - h))`. -/
theorem graph_energy_upper (r d : ℕ) (hr : 3 ≤ r) :
    ∃ K : ℝ, 0 < K ∧ ∀ (p : ℕ) [Fact p.Prime], r < p → ∀ h ≤ (r - 1) * d,
      ∃ (Q0 : Fin ((r - 1) * d - h) → MvPolynomial (Fin d) (ZMod p))
        (f : Fin h → MvPolynomial (Fin d) (ZMod p)),
        (∀ j, (Q0 j).totalDegree ≤ 2) ∧ (∀ j, (f j).totalDegree ≤ r) ∧
        (energy r (graphSet Q0 f) : ℝ) ≤
          K * (p : ℝ) ^ (r * d) * (1 + (p : ℝ) ^ ((delta r d : ℤ) - h)) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  refine ⟨1 + (((n + 1) ^ (n + 1) : ℕ) : ℝ) + (((d + 1) * 4 ^ d : ℕ) : ℝ), by positivity, ?_⟩
  intro p _ hrp h hh
  have hp := (Fact.out : p.Prime)
  have hk := ne_zero_of_le_prime (p := p) hrp
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast hk 2 (by norm_num) (by omega)
  set b := (n + 1 - 1) * d - h with hb
  have hh' : h ≤ n * d := by simpa using hh
  have hbh : b + h = n * d := by
    simp only [hb, Nat.add_sub_cancel]
    omega
  obtain ⟨A, c, hAc⟩ := exists_graph_nat (F := ZMod p) (d := d) hk h2 b h
  refine ⟨fun j => qPoly (A j), fun j => fPoly (c j), fun j => totalDegree_qPoly _,
    fun j => totalDegree_fPoly _, ?_⟩
  have hB : graphSet (fun j => qPoly (A j)) (fun j => fPoly (c j)) =
      univ.image (graphMap A c) := by
    unfold graphSet
    congr 1
    funext x
    simp [graphMap, eval_qPoly, eval_fPoly]
  rw [hB]
  rw [ZMod.card, hbh] at hAc
  exact real_upper_of_nat hp.pos hbh (hAc.trans (le_of_eq (by ring)))

/-- **Theorem (A), cubic refinement.** If moreover `d ≥ 2r - 4`, the `h` nonquadratic
coordinates of the matching graphs can be taken of total degree at most three. -/
theorem graph_energy_upper_cubic (r d : ℕ) (hr : 3 ≤ r) (hd : 2 * r ≤ d + 4) :
    ∃ K : ℝ, 0 < K ∧ ∀ (p : ℕ) [Fact p.Prime], r < p → ∀ h ≤ (r - 1) * d,
      ∃ (Q0 : Fin ((r - 1) * d - h) → MvPolynomial (Fin d) (ZMod p))
        (f : Fin h → MvPolynomial (Fin d) (ZMod p)),
        (∀ j, (Q0 j).totalDegree ≤ 2) ∧ (∀ j, (f j).totalDegree ≤ 3) ∧
        (energy r (graphSet Q0 f) : ℝ) ≤
          K * (p : ℝ) ^ (r * d) * (1 + (p : ℝ) ^ ((delta r d : ℤ) - h)) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  refine ⟨1 + ((16 ^ (n + 1) * (2 * (n + 1)).factorial : ℕ) : ℝ) +
    (((d + 1) * 4 ^ d : ℕ) : ℝ), by positivity, ?_⟩
  intro p _ hrp h hh
  have hp := (Fact.out : p.Prime)
  have hk := ne_zero_of_le_prime (p := p) hrp
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast hk 2 (by norm_num) (by omega)
  set b := (n + 1 - 1) * d - h with hb
  have hh' : h ≤ n * d := by simpa using hh
  have hbh : b + h = n * d := by
    simp only [hb, Nat.add_sub_cancel]
    omega
  obtain ⟨A, c, hAc⟩ := exists_graph_cubic_nat (F := ZMod p) (d := d)
    (hk (n + 1) (by omega) le_rfl) h2 hd b h
  refine ⟨fun j => qPoly (A j), fun j => fPoly (c j), fun j => totalDegree_qPoly _,
    fun j => totalDegree_fPoly _, ?_⟩
  have hB : graphSet (fun j => qPoly (A j)) (fun j => fPoly (c j)) =
      univ.image (graphMap A c) := by
    unfold graphSet
    congr 1
    funext x
    simp [graphMap, eval_qPoly, eval_fPoly]
  rw [hB]
  rw [ZMod.card, hbh] at hAc
  exact real_upper_of_nat hp.pos hbh (hAc.trans (le_of_eq (by ring)))

section Transfer

variable {F : Type*} [Field F] {d b h : ℕ}

/-- The coordinate reindexing `Fin d ⊕ (Fin b ⊕ Fin h) ≃ Fin (d + (b + h))`. -/
def coordEquiv (d b h : ℕ) : Fin d ⊕ (Fin b ⊕ Fin h) ≃ Fin (d + (b + h)) :=
  (Equiv.sumCongr (Equiv.refl (Fin d)) finSumFinEquiv).trans finSumFinEquiv

/-- `𝔽^d × 𝔽^b × 𝔽^h → 𝔽^(d+b+h)`, concatenation of coordinates. -/
def concatHom (F : Type*) [AddCommMonoid F] (d b h : ℕ) :
    ((Fin d → F) × (Fin b → F) × (Fin h → F)) →+ (Fin (d + (b + h)) → F) where
  toFun v := fun j => Sum.elim v.1 (Sum.elim v.2.1 v.2.2) ((coordEquiv d b h).symm j)
  map_zero' := by
    funext j
    generalize (coordEquiv d b h).symm j = s
    rcases s with a | a | a <;> rfl
  map_add' v w := by
    funext j
    simp only [Pi.add_apply]
    generalize (coordEquiv d b h).symm j = s
    rcases s with a | a | a <;> rfl

lemma concatHom_apply (v : (Fin d → F) × (Fin b → F) × (Fin h → F)) (j : Fin (d + (b + h))) :
    concatHom F d b h v j = Sum.elim v.1 (Sum.elim v.2.1 v.2.2) ((coordEquiv d b h).symm j) :=
  rfl

lemma concatHom_injective : Function.Injective (concatHom F d b h) := by
  intro v w hvw
  have key : ∀ s, Sum.elim v.1 (Sum.elim v.2.1 v.2.2) s = Sum.elim w.1 (Sum.elim w.2.1 w.2.2) s := by
    intro s
    have := congrFun hvw (coordEquiv d b h s)
    simpa [concatHom_apply] using this
  refine Prod.ext (funext fun a => key (Sum.inl a)) (Prod.ext (funext fun a => key (Sum.inr (Sum.inl a)))
    (funext fun a => key (Sum.inr (Sum.inr a))))

end Transfer

/-- **Lower bound for every quadratic graph with `h` arbitrary coordinates.** For `r ≥ 3` there is
`C > 0` depending only on `r, d` such that for every prime `p > r`, every family `Q₀` of `b`
polynomials of total degree at most two and every function `f : 𝔽_p^d → 𝔽_p^h`, the graph
`B = {(x, Q₀(x), f(x))}` satisfies `E_r(B) ≥ C p^(rd) (1 + p^(δ - h))`. -/
theorem graph_energy_lower (r d : ℕ) (hr : 3 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime], r < p → ∀ (b h : ℕ)
      (Q0 : Fin b → MvPolynomial (Fin d) (ZMod p)) (f : (Fin d → ZMod p) → (Fin h → ZMod p)),
      (∀ j, (Q0 j).totalDegree ≤ 2) →
      C * (p : ℝ) ^ (r * d) * (1 + (p : ℝ) ^ ((delta r d : ℤ) - h)) ≤
        energy r (univ.image fun x : Fin d → ZMod p => (x, fun j => eval x (Q0 j), f x)) := by
  obtain ⟨C, hC, hlow⟩ := energy_lower_bound r d hr 1 one_pos
  refine ⟨C, hC, ?_⟩
  intro p _ hrp b h Q0 f hQ0
  classical
  set ψ := concatHom (ZMod p) d b h
  set σ := coordEquiv d b h
  set B := univ.image fun x : Fin d → ZMod p => (x, fun j => eval x (Q0 j), f x) with hBdef
  let Qfull : Fin (d + (b + h)) → MvPolynomial (Fin d) (ZMod p) := fun j =>
    Sum.elim (fun a => X a) (Sum.elim (fun k => Q0 k) (fun _ => 0)) (σ.symm j)
  have hQfull : ∀ j, (Qfull j).totalDegree ≤ 2 := by
    intro j
    simp only [Qfull]
    generalize σ.symm j = s
    rcases s with a | k | k
    · simp [totalDegree_X]
    · exact hQ0 k
    · simp
  set T := (univ : Finset (Fin h → ZMod p)).image fun z => ψ (0, 0, z) with hTdef
  have hT : #(sumset r T) ≤ p ^ h := by
    have hsub : sumset r T ⊆ T := by
      intro y hy
      simp only [sumset, mem_image, Fintype.mem_piFinset, hTdef, mem_univ, true_and] at hy
      obtain ⟨t, ht, rfl⟩ := hy
      choose z hz using ht
      simp only [hTdef, mem_image, mem_univ, true_and]
      refine ⟨∑ i, z i, ?_⟩
      rw [← Finset.sum_congr rfl fun i _ => hz i, ← map_sum]
      congr 1
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [Prod.fst_sum, Prod.snd_sum]
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    simp
  have hrep : ∀ x : Fin d → ZMod p, ψ (x, fun j => eval x (Q0 j), f x) =
      (fun j => eval x (Qfull j)) + ψ (0, 0, f x) := by
    intro x
    funext j
    simp only [Pi.add_apply, ψ, concatHom_apply, Qfull]
    generalize σ.symm j = s
    rcases s with a | k | k <;> simp
  have hcardB : #(B.image ψ) = p ^ d := by
    rw [card_image_of_injective _ concatHom_injective, hBdef,
      card_image_of_injective _ (fun x y hxy => congrArg Prod.fst hxy)]
    simp
  have hP : (1 : ℝ) * (p : ℝ) ^ d ≤ #{y ∈ B.image ψ | ∃ x : Fin d → ZMod p, ∃ e ∈ T,
      y = (fun j => eval x (Qfull j)) + e} := by
    rw [filter_true_of_mem, hcardB]
    · push_cast; ring_nf; exact le_refl _
    · intro y hy
      simp only [hBdef, mem_image, mem_univ, true_and] at hy
      obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := hy
      exact ⟨x, ψ (0, 0, f x), by simp [hTdef], hrep x⟩
  have := hlow p hrp (d + (b + h)) h Qfull hQfull T (B.image ψ) hT hP
  rwa [energy_image_hom r ψ concatHom_injective] at this

/-- **Theorem (A): the threshold `δ` is sharp.** For `r ≥ 3` there are constants `0 < C`, `0 < K`
depending only on `r, d` such that for every prime `p > r` and every `0 ≤ h ≤ (r-1)d` there is a
graph `B = {(x, Q₀(x), f(x))}` of `p^d` points, with `(r-1)d - h` coordinates of total degree at
most two and `h` coordinates of total degree at most `r`, such that
`C p^(rd) (1 + p^(δ-h)) ≤ E_r(B) ≤ K p^(rd) (1 + p^(δ-h))`. -/
theorem graph_threshold_sharp (r d : ℕ) (hr : 3 ≤ r) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ (p : ℕ) [Fact p.Prime], r < p → ∀ h ≤ (r - 1) * d,
      ∃ (Q0 : Fin ((r - 1) * d - h) → MvPolynomial (Fin d) (ZMod p))
        (f : Fin h → MvPolynomial (Fin d) (ZMod p)),
        (∀ j, (Q0 j).totalDegree ≤ 2) ∧ (∀ j, (f j).totalDegree ≤ r) ∧
        #(graphSet Q0 f) = p ^ d ∧
        C * (p : ℝ) ^ (r * d) * (1 + (p : ℝ) ^ ((delta r d : ℤ) - h)) ≤ energy r (graphSet Q0 f) ∧
        (energy r (graphSet Q0 f) : ℝ) ≤
          K * (p : ℝ) ^ (r * d) * (1 + (p : ℝ) ^ ((delta r d : ℤ) - h)) := by
  obtain ⟨C, hC, hlow⟩ := graph_energy_lower r d hr
  obtain ⟨K, hK, hup⟩ := graph_energy_upper r d hr
  refine ⟨C, K, hC, hK, ?_⟩
  intro p _ hrp h hh
  obtain ⟨Q0, f, hQ0, hf, hE⟩ := hup p hrp h hh
  refine ⟨Q0, f, hQ0, hf, ?_, hlow p hrp _ h Q0 (fun x j => eval x (f j)) hQ0, hE⟩
  unfold graphSet
  rw [card_image_of_injective _ (fun x y hxy => congrArg Prod.fst hxy)]
  simp

/-- **Theorem (A), cubic refinement, with both bounds.** For `r ≥ 3` and `d ≥ 2r - 4` the
graphs of `graph_threshold_sharp` can be chosen with all `h` nonquadratic coordinates of total
degree at most three. -/
theorem graph_threshold_sharp_cubic (r d : ℕ) (hr : 3 ≤ r) (hd : 2 * r ≤ d + 4) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ (p : ℕ) [Fact p.Prime], r < p → ∀ h ≤ (r - 1) * d,
      ∃ (Q0 : Fin ((r - 1) * d - h) → MvPolynomial (Fin d) (ZMod p))
        (f : Fin h → MvPolynomial (Fin d) (ZMod p)),
        (∀ j, (Q0 j).totalDegree ≤ 2) ∧ (∀ j, (f j).totalDegree ≤ 3) ∧
        #(graphSet Q0 f) = p ^ d ∧
        C * (p : ℝ) ^ (r * d) * (1 + (p : ℝ) ^ ((delta r d : ℤ) - h)) ≤ energy r (graphSet Q0 f) ∧
        (energy r (graphSet Q0 f) : ℝ) ≤
          K * (p : ℝ) ^ (r * d) * (1 + (p : ℝ) ^ ((delta r d : ℤ) - h)) := by
  obtain ⟨C, hC, hlow⟩ := graph_energy_lower r d hr
  obtain ⟨K, hK, hup⟩ := graph_energy_upper_cubic r d hr hd
  refine ⟨C, K, hC, hK, ?_⟩
  intro p _ hrp h hh
  obtain ⟨Q0, f, hQ0, hf, hE⟩ := hup p hrp h hh
  refine ⟨Q0, f, hQ0, hf, ?_, hlow p hrp _ h Q0 (fun x j => eval x (f j)) hQ0, hE⟩
  unfold graphSet
  rw [card_image_of_injective _ (fun x y hxy => congrArg Prod.fst hxy)]
  simp

/-- `δ ≤ (r-1)d`, so `h = δ` is among the allowed numbers of nonquadratic coordinates. -/
lemma delta_le (r d : ℕ) : delta r d ≤ (r - 1) * d := by
  unfold delta kk
  refine (Nat.sub_le _ _).trans ?_
  rw [mul_comm (r - 1) d]
  exact Nat.mul_le_mul_right _ (min_le_left _ _)

/-- **At least `δ` nonquadratic coordinates are necessary.** Suppose that for one constant `K` and
arbitrarily large primes `p` some graph `{(x, Q₀(x), f(x))}`, with any number of coordinates of
total degree at most two and `h` arbitrary coordinate functions, has `E_r ≤ K p^(rd)`. Then
`h ≥ δ`. -/
theorem delta_le_of_bounded_energy (r d h : ℕ) (hr : 3 ≤ r) (K : ℝ)
    (H : ∀ N : ℕ, ∃ (p : ℕ) (_ : Fact p.Prime), N < p ∧
      ∃ (b : ℕ) (Q0 : Fin b → MvPolynomial (Fin d) (ZMod p))
        (f : (Fin d → ZMod p) → (Fin h → ZMod p)), (∀ j, (Q0 j).totalDegree ≤ 2) ∧
        (energy r (univ.image fun x : Fin d → ZMod p => (x, fun j => eval x (Q0 j), f x)) : ℝ) ≤
          K * (p : ℝ) ^ (r * d)) :
    delta r d ≤ h := by
  obtain ⟨C, hC, hlow⟩ := graph_energy_lower r d hr
  by_contra hlt
  obtain ⟨N, hN⟩ := exists_nat_gt (K / C)
  obtain ⟨p, _, hNp, b, Q0, f, hQ0, hE⟩ := H (max N r)
  have hrp : r < p := (le_max_right _ _).trans_lt hNp
  have hNp' : N < p := (le_max_left _ _).trans_lt hNp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have h1 := (hlow p hrp b h Q0 f hQ0).trans hE
  have hX : (0 : ℝ) < (p : ℝ) ^ (r * d) := by positivity
  have h2 : C * (1 + (p : ℝ) ^ ((delta r d : ℤ) - h)) ≤ K := by
    refine le_of_mul_le_mul_right ?_ hX
    calc _ = _ := by ring
      _ ≤ _ := h1
  have h3 : (p : ℝ) ≤ (p : ℝ) ^ ((delta r d : ℤ) - h) := by
    calc (p : ℝ) = (p : ℝ) ^ (1 : ℤ) := (zpow_one _).symm
      _ ≤ _ := zpow_le_zpow_right₀ hp1 (by omega)
  have h4 : K < p * C := (div_lt_iff₀ hC).1 (hN.trans (by exact_mod_cast hNp'))
  nlinarith

/-- `1 + p^(δ-h) ≤ 2` when `h ≥ δ`. -/
lemma bound_of_delta_le {p r d h : ℕ} (hp : 1 ≤ p) (hh : delta r d ≤ h) {K : ℝ} (hK : 0 < K) :
    K * (p : ℝ) ^ (r * d) * (1 + (p : ℝ) ^ ((delta r d : ℤ) - h)) ≤
      2 * K * (p : ℝ) ^ (r * d) := by
  have h1 : (p : ℝ) ^ ((delta r d : ℤ) - h) ≤ 1 :=
    zpow_le_one_of_nonpos₀ (by exact_mod_cast hp) (by omega)
  have hX : 0 ≤ K * (p : ℝ) ^ (r * d) := by positivity
  nlinarith

/-- **`δ` is the exact threshold for energy `O(p^(rd))`.** For `r ≥ 3` and `h ≤ (r-1)d`, graphs
with `(r-1)d - h` coordinates of total degree at most two and `h` coordinates of total degree at
most `r` can have energy at most `K p^(rd)` for all primes `p > r`, with `K` independent of `p`,
if and only if `h ≥ δ`. -/
theorem energy_threshold_iff (r d h : ℕ) (hr : 3 ≤ r) (hh : h ≤ (r - 1) * d) :
    (∃ K : ℝ, ∀ (p : ℕ) [Fact p.Prime], r < p →
      ∃ (Q0 : Fin ((r - 1) * d - h) → MvPolynomial (Fin d) (ZMod p))
        (f : Fin h → MvPolynomial (Fin d) (ZMod p)),
        (∀ j, (Q0 j).totalDegree ≤ 2) ∧ (∀ j, (f j).totalDegree ≤ r) ∧
        (energy r (graphSet Q0 f) : ℝ) ≤ K * (p : ℝ) ^ (r * d)) ↔ delta r d ≤ h := by
  constructor
  · rintro ⟨K, H⟩
    refine delta_le_of_bounded_energy r d h hr K fun N => ?_
    obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes (max N r + 1)
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨Q0, f, hQ0, _, hE⟩ := H p (by omega)
    exact ⟨p, ⟨hp⟩, by omega, _, Q0, fun x j => eval x (f j), hQ0, hE⟩
  · intro hdel
    obtain ⟨K, hK, hup⟩ := graph_energy_upper r d hr
    refine ⟨2 * K, fun p _ hrp => ?_⟩
    obtain ⟨Q0, f, hQ0, hf, hE⟩ := hup p hrp h hh
    exact ⟨Q0, f, hQ0, hf, hE.trans (bound_of_delta_le (by omega) hdel hK)⟩

/-- **The exact threshold with cubics.** For `r ≥ 3`, `d ≥ 2r - 4` and `h ≤ (r-1)d`, graphs
with `(r-1)d - h` coordinates of total degree at most two and `h` coordinates of total degree at
most three can have energy at most `K p^(rd)` for all primes `p > r`, with `K` independent of `p`,
if and only if `h ≥ δ`. -/
theorem energy_threshold_iff_cubic (r d h : ℕ) (hr : 3 ≤ r) (hd : 2 * r ≤ d + 4)
    (hh : h ≤ (r - 1) * d) :
    (∃ K : ℝ, ∀ (p : ℕ) [Fact p.Prime], r < p →
      ∃ (Q0 : Fin ((r - 1) * d - h) → MvPolynomial (Fin d) (ZMod p))
        (f : Fin h → MvPolynomial (Fin d) (ZMod p)),
        (∀ j, (Q0 j).totalDegree ≤ 2) ∧ (∀ j, (f j).totalDegree ≤ 3) ∧
        (energy r (graphSet Q0 f) : ℝ) ≤ K * (p : ℝ) ^ (r * d)) ↔ delta r d ≤ h := by
  constructor
  · rintro ⟨K, H⟩
    refine delta_le_of_bounded_energy r d h hr K fun N => ?_
    obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes (max N r + 1)
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨Q0, f, hQ0, _, hE⟩ := H p (by omega)
    exact ⟨p, ⟨hp⟩, by omega, _, Q0, fun x j => eval x (f j), hQ0, hE⟩
  · intro hdel
    obtain ⟨K, hK, hup⟩ := graph_energy_upper_cubic r d hr hd
    refine ⟨2 * K, fun p _ hrp => ?_⟩
    obtain ⟨Q0, f, hQ0, hf, hE⟩ := hup p hrp h hh
    exact ⟨Q0, f, hQ0, hf, hE.trans (bound_of_delta_le (by omega) hdel hK)⟩

end Erdos1192QuadraticEnergy

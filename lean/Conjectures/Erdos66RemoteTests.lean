module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteTests.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteProjectionBound
public import Conjectures.Erdos66RemoteWeights
public import Conjectures.Erdos66RemoteHashScale

/-! The old-set tests and the hash refinement of §4.3. The threshold for q
is chosen before the prime, the family of tests, and the accepted digit. -/

@[expose] public section
open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Erdos66.Remote

variable {F : Type*} [Field F] [Fintype F] {q M : ℕ} {C B : ℝ}
    {S : Finset (Finset ℕ)} {D : Finset ℕ}

/-- A retained color class may be subdivided at will. -/
theorem refined_class {K J : Type*} [Nonempty K] [DecidableEq J] {g : ℕ → K} {τ : ℕ → J} {P : Finset ℕ}
    (hr : ∀ x ∈ D, ∀ y ∈ D, τ x = τ y → g x = g y)
    (h : ∀ c, CyclicBound q P (hashClass D g c) B) (u : J) :
    CyclicBound q P (D.filter fun x ↦ τ x = u) B := by
  rcases (D.filter fun x ↦ τ x = u).eq_empty_or_nonempty with he | ⟨x,hx⟩
  · rw [he]
    exact (h (Classical.arbitrary K)).subsets (Subset.refl _) (empty_subset _)
  · obtain ⟨hx',he⟩ := mem_filter.mp hx
    apply (h (g x)).subsets (Subset.refl _)
    intro y hy
    obtain ⟨hy',he'⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy',hr y hy' x hx' (he'.trans he.symm)⟩

def HashAvailable (B : ℝ) (q : ℕ) : Prop :=
  ∀ (D : Finset ℕ) (S : Finset (Finset ℕ)), (S.card : ℝ) ≤ (log q)^5 →
    (∀ P ∈ S, ∀ y ∈ P, y < q) →
    (∀ P ∈ S, CyclicBound q P D (B*(log q)^3 * (1 + P.card / √(q : ℝ)))) →
    ∃ f : ℕ → Fin ((hashSize q)^2), ∀ P ∈ S, ∀ c,
      CyclicBound q P (hashClass D f c)
        (20*(log (log q))^2 + 20*(P.card / √(q : ℝ) / hashSize q))

structure TestScale (C : ℝ) (q p : ℕ) : Prop where
  ready : Ready C p
  pq : p ≤ q
  count : (log q)^5 ≤ (log p)^6
  hash : HashAvailable (2*projectionCoeff C) q

theorem scaled_tests {p : ℕ} (hp : 0 < p) (hl : (33 : ℝ)^5 ≤ log p)
    (hm : M ≤ p) (hq : q ≤ M*p^32) (hpq : p ≤ q) : (log q)^5 ≤ (log p)^6 := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_of_lt (hp.trans_le hpq)
  have h : (q : ℝ) ≤ (p : ℝ)^33 := by
    exact_mod_cast hq.trans ((Nat.mul_le_mul_right _ hm).trans_eq (pow_succ' p 32).symm)
  have h' := log_le_log (zero_lt_one.trans_le hq') h
  rw [log_pow,Nat.cast_ofNat] at h'
  calc
    _ ≤ (33*log p)^5 := pow_le_pow_left₀ (log_nonneg hq') h' _
    _ ≤ _ := by
      rw [mul_pow,pow_succ' _ 5]
      exact mul_le_mul_of_nonneg_right hl (pow_nonneg ((by norm_num : (0:ℝ) ≤ 33^5).trans hl) _)

theorem eventually_test_scale (hc : 1 ≤ C) (M : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℕ, p ≤ q → q ≤ M*p^32 → TestScale C q p := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_ready hc).and
    ((eventually_ge_atTop M).and (log_nat_atTop.eventually_ge_atTop (33^5))))
  filter_upwards [eventually_hash_exists (2*projectionCoeff C),
    eventually_gt_atTop (M*N^32)] with q hh hq
  intro p hpq hqp
  have hn : N ≤ p := by
    by_contra! h
    exact not_lt_of_ge (hqp.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.le _))) hq
  obtain ⟨hp,hm,hl⟩ := hN p hn
  exact ⟨hp,hpq,scaled_tests ((by decide : 0 < 5).trans_le hp.1) hl hm hqp hpq,hh⟩

theorem sqrt_scaled (hm : 0 < M) (hq : q ≤ M*(Fintype.card F)^32) :
    √(q : ℝ) ≤ M * (Fintype.card F : ℝ)^16 := by
  have h : (M : ℝ) ≤ (M : ℝ)^2 := le_self_pow₀ (by exact_mod_cast Nat.one_le_of_lt hm) (by decide)
  calc
    _ ≤ √((M : ℝ)*(Fintype.card F : ℝ)^32) := Real.sqrt_le_sqrt (by exact_mod_cast hq)
    _ ≤ √(((M:ℝ)*(Fintype.card F : ℝ)^16)^2) := by
      rw [mul_pow,← pow_mul]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h (by positivity))
    _ = _ := Real.sqrt_sq (by positivity)

theorem Decoder.weightBound (R : Decoder F q)
    (hpoint : (R.H.card : ℝ) * R.K ≤ C)
    (htotal : (R.H.card : ℝ) * √(q : ℝ) ≤ C * (Fintype.card F : ℝ)^16)
    {P : Finset ℕ} (hp : P ⊆ range q) : WeightBound (R.weight P) C :=
  ⟨R.weight_nonneg P, fun x ↦ (R.weight_le (fun _ hy ↦ mem_range.mp (hp hy)) x).trans hpoint,
    (R.weight_total P).trans htotal⟩

/-- A single realization of U and f works for all supplied tests. The
optional hash is chosen only after the slope restrictions have been imposed. -/
theorem Decoder.choose (R : Decoder F q) (hc : 1 ≤ C)
    (hscale : TestScale C q (Fintype.card F))
    (hpoint : (R.H.card : ℝ) * R.K ≤ C)
    (htotal : (R.H.card : ℝ) * √(q : ℝ) ≤ C * (Fintype.card F : ℝ)^16)
    {A : Tests F} (ha : ∀ i, ((A i).card : ℝ) ≤ C * Fintype.card F)
    (hl : SparseLines A C) (hs : (S.card : ℝ) ≤ (log q)^5)
    (hp : ∀ P ∈ S, P ⊆ range q) :
    ∃ (U : Planes F ≃ₗ[F] Planes F) (f : Shifts F), PrefixShift f ∧
      ∀ D : Finset ℕ, (∀ x ∈ D, x < q) → (∀ x ∈ D, accepts A f (U (R.π x))) →
      ∃ g : ℕ → Fin ((hashSize q)^2),
        (∀ P ∈ S, CyclicBound q P D (2*projectionCoeff C*(log q)^3*(1 + P.card/√(q:ℝ)))) ∧
        ∀ P ∈ S, ∀ c, CyclicBound q P (hashClass D g c)
          (20*(log (log q))^2 + 20*(P.card/√(q:ℝ)/hashSize q)) := by
  obtain ⟨U,f,hf,h⟩ := projection_estimate hc hscale.ready (hs.trans hscale.count)
    (fun P hP ↦ R.weightBound hpoint htotal (hp P hP)) ha hl
  refine ⟨U,f,hf,?_⟩
  intro D hd hx
  have hq := Fintype.card_pos.trans_le hscale.pq
  have hp' : ∀ P ∈ S, ∀ y ∈ P, y < q := fun P hP _ hy ↦ mem_range.mp (hp P hP hy)
  have ha' := projectionCoeff_nonneg hc
  have hl' := zero_le_one.trans hscale.ready.2.1
  have hold : ∀ P ∈ S, CyclicBound q P D (2*projectionCoeff C*(log q)^3*(1+P.card/√(q:ℝ))) := by
    intro P hP
    refine (R.cyclic_of_weights hq hd (hp' P hP)
      (A := fun z ↦ accepts A f (U z)) hx (by positivity) (h P hP)).weaken ?_
    rw [← mul_assoc]
    have hlog := log_le_log (Nat.cast_pos.mpr (Fintype.card_pos (α := F)))
      (Nat.cast_le.mpr hscale.pq)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hl' hlog _) (by positivity)) (by positivity)
  obtain ⟨g,hg⟩ := hscale.hash D S hs hp' hold
  exact ⟨g,hold,hg⟩

end Erdos66.Remote

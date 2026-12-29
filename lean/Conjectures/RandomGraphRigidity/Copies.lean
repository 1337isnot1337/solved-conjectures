import Conjectures.RandomGraphRigidity.Tensor

/-!
# Closures of random patterns

The finite inequality behind Proposition 7.  Let `F` be a random pattern on `(Fin m × R) × (Fin m × C)`
with density `q`.  A pair that is often spanned by the other elements of `F` is also spanned by the
elements outside a fixed block (`psi_ge`).  So independent copies of the closure, restricted to the
block, cover almost the whole block, and submodularity bounds the full rank (`core`).
This replaces the limit argument with exchangeable arrays in the text.
-/

open Finset

namespace RandomGraphRigidity

set_option linter.unusedSectionVars false

variable {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] {k k' m : ℕ} {q : ℝ}

/-- The expected rank of a random pattern. -/
noncomputable def mean (R C : Type*) [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
    (k : ℕ) (q : ℝ) : ℝ := Ex q fun F : Finset (R × C) => (s k F : ℝ)

theorem Ex_image {α : Type*} [Fintype α] [DecidableEq α] (q : ℝ) {g : α → α}
    (hg : Function.Injective g) (f : Finset α → ℝ) :
    Ex q (fun F => f (F.image g)) = Ex q f := by
  rw [← Ex_preimage q hg fun F => f (F.image g)]
  congr 1
  funext F
  congr 1
  ext e
  obtain ⟨b, rfl⟩ := (Finite.injective_iff_surjective.1 hg) e
  simp [hg.eq_iff]

theorem Ex_disjoint {α : Type*} [Fintype α] [DecidableEq α] (q : ℝ) (A : Finset α) :
    Ex q (fun F => ind (Disjoint F A)) = (1 - q) ^ #A := by
  have h := Ex_avoid q A fun _ => 1
  simp only [one_mul, Ex_const, mul_one] at h
  exact h

/-- The probability that `e` is not spanned by the other elements is at most the expected rank
divided by the expected size. -/
theorem coloop_le (h0 : 0 ≤ q) (h1 : q ≤ 1) (e : R × C) :
    q * (Fintype.card R * Fintype.card C) * Ex q (fun F => ind (e ∉ cl k (F \ {e}))) ≤
      mean R C k q := by
  have hsym : ∀ e' : R × C, Ex q (fun F => ind (e' ∉ cl k (F \ {e'}))) =
      Ex q (fun F => ind (e ∉ cl k (F \ {e}))) := by
    intro e'
    obtain ⟨σ, τ, hσ, hτ, rfl⟩ : ∃ (σ : R → R) (τ : C → C), Function.Injective σ ∧
        Function.Injective τ ∧ Prod.map σ τ e = e' :=
      ⟨_, _, (Equiv.swap e.1 e'.1).injective, (Equiv.swap e.2 e'.2).injective, by simp [Prod.map]⟩
    rw [← Ex_image q (hσ.prodMap hτ)]
    congr 1; funext F
    refine ind_congr (not_congr ?_)
    rw [← image_singleton, ← image_sdiff _ _ (hσ.prodMap hτ), mem_cl_image hσ hτ]
  have h2 : ∑ e' : R × C, q * Ex q (fun F => ind (e' ∉ cl k (F \ {e'}))) ≤ mean R C k q := by
    have h3 : ∀ e' : R × C, q * Ex q (fun F => ind (e' ∉ cl k (F \ {e'}))) =
        Ex q fun F => ind (e' ∈ F) * ind (e' ∉ cl k (F \ {e'})) := fun e' =>
      (Ex_mem q e' fun F => ind (e' ∉ cl k F)).symm
    simp only [h3]
    rw [← Ex_sum]
    refine Ex_mono h0 h1 fun F => ?_
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 (card_coloops_le (k := k) F))
    rw [card_filter, Nat.cast_sum, ← Finset.sum_subset (subset_univ F)]
    · refine Finset.sum_congr rfl fun e' he' => ?_
      rw [ind_true he', one_mul]
      by_cases h : e' ∈ cl k (F \ {e'}) <;> simp [h, ind]
    · intro e' _ he'
      rw [ind_false he', zero_mul]
  simp only [hsym, sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul] at h2
  linarith

/-! ## Removing a block -/

/-- The position `e` in the block number `(o, o)`. -/
def pos (o : Fin m) (e : R × C) : (Fin m × R) × (Fin m × C) := ((o, e.1), (o, e.2))

theorem pos_injective (o : Fin m) : Function.Injective (pos (R := R) (C := C) o) := by
  intro e e' h
  simp only [pos, Prod.mk.injEq, true_and] at h
  exact Prod.ext h.1 h.2

/-- The block number `(o, o)`. -/
def block (R C : Type*) [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] (o : Fin m) :
    Finset ((Fin m × R) × (Fin m × C)) := univ.image (pos o)

/-- The map that moves the rows `(o, r)`, `r ≠ r₀`, to the class `t`. -/
def mv (o t : Fin m) (r₀ : R) (x : Fin m × R) : Fin m × R :=
  if x.2 = r₀ then x else (Equiv.swap o t x.1, x.2)

theorem mv_injective (o t : Fin m) (r₀ : R) : Function.Injective (mv o t r₀) := by
  refine Function.Involutive.injective fun x => ?_
  by_cases h : x.2 = r₀ <;> simp [mv, h]

theorem mv_base (o t : Fin m) (r₀ r : R) : mv o t r₀ (o, r) = (if r = r₀ then o else t, r) := by
  by_cases h : r = r₀ <;> simp [mv, h]

/-- The probability that a position of the block is spanned by the random elements outside the
block is almost as large as the probability that it is spanned by all other random elements. -/
theorem psi_ge (h0 : 0 ≤ q) (h1 : q ≤ 1) (o : Fin m) (e : R × C) :
    (m : ℝ) * (1 - q) ^ (Fintype.card R * Fintype.card C - 1) *
      (Ex q (fun F => ind (pos o e ∈ cl k (F \ {pos o e}))) -
        Ex q (fun F => ind (pos o e ∈ cl k (F \ block R C o)))) ^ 2 ≤ 1 := by
  set w := Fintype.card R * Fintype.card C - 1 with hw
  set p := (1 - q) ^ w with hp
  have hp0 : 0 ≤ p := pow_nonneg (by linarith) _
  have hp1 : p ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  set χ := Ex q (fun F => ind (pos o e ∈ cl k (F \ {pos o e}))) with hχ
  set ψ := Ex q (fun F => ind (pos o e ∈ cl k (F \ block R C o))) with hψ
  let g : Fin m → (Fin m × R) × (Fin m × C) → (Fin m × R) × (Fin m × C) :=
    fun t => Prod.map (mv o t e.1) (mv o t e.2)
  have hg : ∀ t, Function.Injective (g t) := fun t =>
    (mv_injective o t e.1).prodMap (mv_injective o t e.2)
  have hge : ∀ t, g t (pos o e) = pos o e := fun t => by simp [g, pos, mv_base]
  let A : Fin m → Finset ((Fin m × R) × (Fin m × C)) := fun t =>
    (block R C o).image (g t) \ {pos o e}
  have hmem : ∀ t, pos o e ∈ (block R C o).image (g t) := fun t =>
    mem_image.2 ⟨pos o e, mem_image_of_mem _ (mem_univ _), hge t⟩
  have hAc : ∀ t, #(A t) = w := by
    intro t
    rw [card_sdiff_of_subset (singleton_subset_iff.2 (hmem t)), card_image_of_injective _ (hg t),
      block, card_image_of_injective _ (pos_injective o), card_univ, Fintype.card_prod,
      card_singleton]
  have hAd : ∀ t u, t ≠ u → Disjoint (A t) (A u) := by
    intro t u htu
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
    obtain ⟨hy1, -⟩ := mem_sdiff.1 hx'
    simp only [block, image_image, mem_image, mem_univ, true_and, Function.comp] at hx1 hy1
    obtain ⟨a, rfl⟩ := hx1
    obtain ⟨b, hb⟩ := hy1
    simp only [g, pos, Prod.map, mv_base, Prod.mk.injEq] at hb
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hb
    rw [b2] at b1
    rw [b4] at b3
    apply hx2
    rw [mem_singleton]
    simp only [g, pos, Prod.map, mv_base]
    by_cases h1 : a.1 = e.1
    · by_cases h2 : a.2 = e.2
      · simp [h1, h2]
      · simp only [h2, ite_false] at b3; exact absurd b3.symm htu
    · simp only [h1, ite_false] at b1; exact absurd b1.symm htu
  let f : Finset ((Fin m × R) × (Fin m × C)) → ℝ := fun F =>
    ind (pos o e ∈ cl k (F \ {pos o e}))
  have hf1 : ∀ F, f F ^ 2 ≤ 1 := fun F =>
    pow_le_one₀ (ind_nonneg _) (ind_le_one _)
  have hfZ : ∀ t, Ex q (fun F => f F * ind (Disjoint F (A t))) = p * ψ := by
    intro t
    rw [Ex_avoid, hAc]
    congr 1
    have h2 : ∀ F, f (F \ A t) = ind (pos o e ∈ cl k (F \ (block R C o).image (g t))) := by
      intro F
      simp only [f, A]
      rw [sdiff_sdiff_left, sup_eq_union, sdiff_union_of_subset (singleton_subset_iff.2 (hmem t))]
    simp only [h2]
    rw [← Ex_image q (hg t)]
    congr 1; funext F
    refine ind_congr ?_
    rw [← image_sdiff _ _ (hg t)]
    conv_lhs => rw [← hge t]
    exact mem_cl_image (mv_injective o t e.1) (mv_injective o t e.2) _ _
  let Y : Finset ((Fin m × R) × (Fin m × C)) → ℝ := fun F =>
    ∑ t, (ind (Disjoint F (A t)) - p)
  have hfY : Ex q (fun F => f F * Y F) = m * p * (ψ - χ) := by
    have : ∀ F, f F * Y F = ∑ t, (f F * ind (Disjoint F (A t)) - p * f F) := fun F => by
      simp only [Y, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    simp only [this]
    rw [Ex_sum]
    simp only [Ex_sub, hfZ, Ex_mul_left]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    change _ * (p * ψ - p * χ) = _
    ring
  have hZ : ∀ t, Ex q (fun F => ind (Disjoint F (A t))) = p := fun t => by
    rw [Ex_disjoint, hAc]
  have hYY : Ex q (fun F => Y F ^ 2) ≤ m * p := by
    have h2 : ∀ F, Y F ^ 2 = ∑ t, ∑ u, (ind (Disjoint F (A t)) * ind (Disjoint F (A u)) -
        p * ind (Disjoint F (A t)) - p * ind (Disjoint F (A u)) + p * p) := fun F => by
      simp only [Y]
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => by ring
    simp only [h2]
    rw [Ex_sum]
    simp only [Ex_sum, Ex_add, Ex_sub, Ex_mul_left, hZ, Ex_const]
    have h3 : ∀ t u, Ex q (fun F => ind (Disjoint F (A t)) * ind (Disjoint F (A u))) - p * p -
        p * p + p * p ≤ if t = u then p else 0 := by
      intro t u
      split_ifs with h
      · subst h
        have : Ex q (fun F => ind (Disjoint F (A t)) * ind (Disjoint F (A t))) = p := by
          rw [← hZ t]; congr 1; funext F
          by_cases h : Disjoint F (A t) <;> simp [ind, h]
        rw [this]; nlinarith
      · have : Ex q (fun F => ind (Disjoint F (A t)) * ind (Disjoint F (A u))) = p * p := by
          have h4 : ∀ F, ind (Disjoint F (A t)) * ind (Disjoint F (A u)) =
              ind (Disjoint F (A t ∪ A u)) := fun F => by
            rw [show Disjoint F (A t ∪ A u) ↔ Disjoint F (A t) ∧ Disjoint F (A u) from
              disjoint_union_right]
            by_cases h : Disjoint F (A t) <;> by_cases h' : Disjoint F (A u) <;> simp [ind, h, h']
          simp only [h4]
          rw [Ex_disjoint, card_union_of_disjoint (hAd t u h), hAc, hAc, pow_add]
        rw [this]; linarith
    refine (Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun u _ => h3 t u).trans ?_
    simp
  have hcs := Ex_mul_sq_le h0 h1 f Y
  have hff : Ex q (fun F => f F ^ 2) ≤ 1 := (Ex_mono h0 h1 hf1).trans_eq (Ex_const q 1)
  have hY0 : 0 ≤ Ex q (fun F => Y F ^ 2) := Ex_nonneg h0 h1 fun F => sq_nonneg _
  rw [hfY] at hcs
  have h5 : (m * p * (ψ - χ)) ^ 2 ≤ m * p :=
    hcs.trans ((mul_le_of_le_one_left hY0 hff).trans hYY)
  have hmp : 0 ≤ (m : ℝ) * p := by positivity
  rcases hmp.eq_or_lt with h6 | h6
  · rw [← h6]; norm_num
  · have h7 : m * p * (m * p * (χ - ψ) ^ 2) ≤ m * p * 1 := by nlinarith
    exact le_of_mul_le_mul_left h7 h6

/-! ## Many copies -/

/-- If a random pattern covers each position with probability at least `φ`, then `J` independent
copies cover almost everything, and submodularity bounds the full rank. -/
theorem copies {β : Type*} [Fintype β] [DecidableEq β] (h0 : 0 ≤ q) (h1 : q ≤ 1)
    (hR : k ≤ Fintype.card R) (hC : k ≤ Fintype.card C) (T : Finset β → Finset (R × C))
    {φ : ℝ} (hφ1 : φ ≤ 1) (hφ : ∀ e, φ ≤ Ex q fun G => ind (e ∈ T G)) (J : ℕ) :
    ∀ X : Finset (R × C), (k * k : ℝ) - (1 - φ) ^ J * #(univ \ X) ≤
      s k X + J * (Ex q (fun G => (s k (X ∪ T G) : ℝ)) - s k X) := by
  induction J with
  | zero =>
    intro X
    have : ((k * k : ℕ) : ℝ) ≤ ((s k X + #(univ \ X) : ℕ) : ℝ) :=
      Nat.cast_le.2 (le_s_add_card hR hC X)
    push_cast at this
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero]
    linarith
  | succ J ih =>
    intro X
    set D := Ex q (fun G => (s k (X ∪ T G) : ℝ)) - s k X with hD
    have h2 : ∀ G, (k * k : ℝ) - (1 - φ) ^ J * #(univ \ (X ∪ T G)) ≤ s k (X ∪ T G) + J * D := by
      intro G
      refine (ih (X ∪ T G)).trans ?_
      have : Ex q (fun G' => (s k (X ∪ T G ∪ T G') : ℝ)) - s k (X ∪ T G) ≤ D := by
        rw [hD, ← Ex_const (α := β) q (s k (X ∪ T G) : ℝ), ← Ex_const (α := β) q (s k X : ℝ),
          ← Ex_sub, ← Ex_sub]
        refine Ex_mono h0 h1 fun G' => ?_
        have := s_gain (k := k) (subset_union_left : X ⊆ X ∪ T G) (T G')
        have : ((s k (X ∪ T G ∪ T G') + s k X : ℕ) : ℝ) ≤ ((s k (X ∪ T G') + s k (X ∪ T G) : ℕ) : ℝ) :=
          Nat.cast_le.2 this
        push_cast at this
        linarith
      have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
      nlinarith
    have h3 := Ex_mono h0 h1 h2
    rw [Ex_sub, Ex_const, Ex_mul_left, Ex_add, Ex_const] at h3
    have h4 : Ex q (fun G => (#(univ \ (X ∪ T G)) : ℝ)) ≤ (1 - φ) * #(univ \ X) := by
      have h5 : ∀ G, (#(univ \ (X ∪ T G)) : ℝ) = ∑ e ∈ univ \ X, (1 - ind (e ∈ T G)) := by
        intro G
        have : univ \ (X ∪ T G) = (univ \ X).filter fun e => e ∉ T G := by
          ext e; simp
        rw [this, card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun e _ => by by_cases h : e ∈ T G <;> simp [h, ind]
      simp only [h5]
      rw [Ex_sum]
      simp only [Ex_sub, Ex_const]
      calc _ ≤ ∑ e ∈ univ \ X, (1 - φ) := Finset.sum_le_sum fun e _ => by linarith [hφ e]
        _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
    have h6 : 0 ≤ (1 - φ) ^ J := pow_nonneg (by linarith) J
    have h7 := mul_le_mul_of_nonneg_left h4 h6
    push_cast
    rw [pow_succ]
    nlinarith

/-- All blocks of the closure have the same expected rank, so the rank of one of them is at most
the average. -/
theorem blk_cl_le (h0 : 0 ≤ q) (h1 : q ≤ 1) (hk : m * k' ≤ k) (o : Fin m) :
    (m * m : ℝ) * Ex q (fun F => (s k' (blk (R := R) (C := C) (o, o) (cl k F)) : ℝ)) ≤
      mean (Fin m × R) (Fin m × C) k q := by
  have hsym : ∀ x : Fin m × Fin m, Ex q (fun F => (s k' (blk (R := R) (C := C) x (cl k F)) : ℝ)) =
      Ex q (fun F => (s k' (blk (R := R) (C := C) (o, o) (cl k F)) : ℝ)) := by
    intro x
    have hσ : Function.Injective (Prod.map (Equiv.swap o x.1) id : Fin m × R → Fin m × R) :=
      (Equiv.injective _).prodMap Function.injective_id
    have hτ : Function.Injective (Prod.map (Equiv.swap o x.2) id : Fin m × C → Fin m × C) :=
      (Equiv.injective _).prodMap Function.injective_id
    rw [← Ex_image q (hσ.prodMap hτ)]
    congr 1; funext F
    congr 2
    ext e
    simp only [blk, mem_filter, mem_univ, true_and]
    rw [← mem_cl_image hσ hτ F ((o, e.1), (o, e.2))]
    simp
  have h2 : Ex q (fun F => ((∑ x : Fin m × Fin m, s k' (blk (R := R) (C := C) x (cl k F)) : ℕ) : ℝ)) ≤
      mean (Fin m × R) (Fin m × C) k q := by
    refine Ex_mono h0 h1 fun F => Nat.cast_le.2 ?_
    rw [← s_cl F]
    exact sum_blk_le hk _
  simp only [Nat.cast_sum] at h2
  rw [Ex_sum] at h2
  simp only [hsym, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul] at h2
  exact h2

/-- The finite inequality behind Proposition 7. -/
theorem core (h0 : 0 ≤ q) (h1 : q ≤ 1) (hk : m * k' ≤ k)
    (hR : k' ≤ Fintype.card R) (hC : k' ≤ Fintype.card C) (o : Fin m) {φ : ℝ} (hφ1 : φ ≤ 1)
    (hφ : ∀ e : R × C, φ ≤ Ex q fun F => ind (pos o e ∈ cl k (F \ block R C o))) (J : ℕ) :
    (k' * k' : ℝ) - (1 - φ) ^ J * (Fintype.card R * Fintype.card C) ≤
      mean R C k' q + J * (mean (Fin m × R) (Fin m × C) k q / (m * m) - mean R C k' q) := by
  let T : Finset ((Fin m × R) × (Fin m × C)) → Finset (R × C) := fun G =>
    blk (o, o) (cl k (G \ block R C o))
  have hT : ∀ e : R × C, φ ≤ Ex q fun G => ind (e ∈ T G) := by
    intro e
    refine (hφ e).trans_eq ?_
    congr 1; funext F
    refine ind_congr ?_
    simp [T, blk, pos]
  have h2 : ∀ X : Finset (R × C), (k' * k' : ℝ) - (1 - φ) ^ J * (Fintype.card R * Fintype.card C) ≤
      s k' X + J * (Ex q (fun G => (s k' (X ∪ T G) : ℝ)) - s k' X) := by
    intro X
    refine le_trans ?_ (copies h0 h1 hR hC T hφ1 hT J X)
    have h3 : 0 ≤ (1 - φ) ^ J := pow_nonneg (by linarith) J
    have h4 : (#(univ \ X) : ℝ) ≤ Fintype.card R * Fintype.card C := by
      rw [← Nat.cast_mul, ← Fintype.card_prod]
      exact Nat.cast_le.2 (card_le_univ _)
    nlinarith
  have h3 := Ex_mono (q := q) h0 h1 h2
  rw [Ex_const, Ex_add, Ex_mul_left, Ex_sub] at h3
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (Fin.pos o)
  have h4 : Ex q (fun X : Finset (R × C) => Ex q fun G => (s k' (X ∪ T G) : ℝ)) ≤
      mean (Fin m × R) (Fin m × C) k q / (m * m) := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (blk_cl_le h0 h1 hk o)
    have h5 : ∀ F G : Finset ((Fin m × R) × (Fin m × C)),
        (s k' ((univ.filter fun e : R × C => pos o e ∈ F) ∪ T G) : ℝ) ≤
          s k' (blk (R := R) (C := C) (o, o)
            (cl k ((F ∩ block R C o) ∪ (G \ block R C o)))) := by
      intro F G
      refine Nat.cast_le.2 (s_mono (union_subset (fun e he => ?_) fun e he => ?_))
      · simp only [mem_filter, mem_univ, true_and] at he
        simp only [blk, mem_filter, mem_univ, true_and]
        exact subset_cl _ (mem_union_left _ (mem_inter.2 ⟨he, mem_image_of_mem _ (mem_univ _)⟩))
      · simp only [T, blk, mem_filter, mem_univ, true_and] at he ⊢
        exact cl_mono subset_union_right he
    have h6 := Ex_preimage q (pos_injective (R := R) (C := C) o) fun X => Ex q fun G =>
      (s k' (X ∪ T G) : ℝ)
    have h7 := Ex_split q (block R C o) fun F =>
      (s k' (blk (R := R) (C := C) (o, o) (cl k F)) : ℝ)
    rw [← h6, ← h7]
    exact Ex_mono h0 h1 fun F => Ex_mono h0 h1 fun G => h5 F G
  have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have h5 := mul_le_mul_of_nonneg_left (sub_le_sub_right h4 (mean R C k' q)) hJ
  unfold mean at *
  linarith

end RandomGraphRigidity

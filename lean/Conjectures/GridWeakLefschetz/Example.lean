import Conjectures.GridWeakLefschetz.Restrict

/-!
# Grids exist

The points `(1, x i, y j, x i * y j)` with distinct `x i` and distinct `y j` form a grid on the
quadric `z 0 * z 3 = z 1 * z 2`.
-/

namespace GridWeakLefschetz

open Module

variable {K : Type*} [Field K]

theorem finrank_span_pair_eq_two {v w : Fin 4 → K}
    (h : ∀ s t : K, s • v + t • w = 0 → s = 0 ∧ t = 0) :
    finrank K (Submodule.span K {v, w}) = 2 := by
  have := finrank_span_eq_card (LinearIndependent.pair_iff.2 h)
  rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Fintype.card_fin] at this

/-- The points `(1, x i, y j, x i * y j)` form a grid. -/
theorem isGrid_gridPt {a b : ℕ} {x : Fin a → K} {y : Fin b → K} (hx : Function.Injective x)
    (hy : Function.Injective y) : IsGrid (gridPt x y) := by
  set L : K → Submodule K (Fin 4 → K) := fun s => Submodule.span K {![1, s, 0, 0], ![0, 0, 1, s]}
    with hL
  set M : K → Submodule K (Fin 4 → K) := fun s => Submodule.span K {![1, 0, s, 0], ![0, 1, 0, s]}
    with hM
  have memL : ∀ s z, z ∈ L s ↔ z 1 = s * z 0 ∧ z 3 = s * z 2 := by
    intro s z
    rw [hL, Submodule.mem_span_pair]
    constructor
    · rintro ⟨r, t, rfl⟩
      constructor <;> simp [mul_comm]
    · rintro ⟨h1, h2⟩
      refine ⟨z 0, z 2, ?_⟩
      funext i
      fin_cases i <;> simp [h1, h2, mul_comm]
  have memM : ∀ s z, z ∈ M s ↔ z 2 = s * z 0 ∧ z 3 = s * z 1 := by
    intro s z
    rw [hM, Submodule.mem_span_pair]
    constructor
    · rintro ⟨r, t, rfl⟩
      constructor <;> simp [mul_comm]
    · rintro ⟨h1, h2⟩
      refine ⟨z 0, z 1, ?_⟩
      funext i
      fin_cases i <;> simp [h1, h2, mul_comm]
  let e : Fin 4 → (Fin 4 → K) →ₗ[K] K := fun i => LinearMap.proj i
  let Q : QuadraticForm K (Fin 4 → K) :=
    QuadraticMap.linMulLin (e 0) (e 3) - QuadraticMap.linMulLin (e 1) (e 2)
  have hQ : ∀ z, Q z = z 0 * z 3 - z 1 * z 2 := fun z => rfl
  have hB : ∀ z w, Q.polarBilin z w = z 0 * w 3 + z 3 * w 0 - z 1 * w 2 - z 2 * w 1 := by
    intro z w
    change Q (z + w) - Q z - Q w = _
    simp only [hQ, Pi.add_apply]
    ring
  have zero : ∀ z : Fin 4 → K, z 0 = 0 → z 1 = 0 → z 2 = 0 → z 3 = 0 → z = 0 := by
    intro z h0 h1 h2 h3
    funext i
    fin_cases i
    exacts [h0, h1, h2, h3]
  refine ⟨Q, fun i => L (x i), fun j => M (y j), ⟨?_, ?_⟩, fun i => ⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩,
    ?_, ?_, ?_⟩
  · intro z hz
    have h3 := hz ![0, 0, 0, 1]
    have h2 := hz ![0, 0, 1, 0]
    have h1 := hz ![0, 1, 0, 0]
    have h0 := hz ![1, 0, 0, 0]
    rw [hB] at h0 h1 h2 h3
    exact zero z (by simpa using h3) (by simpa using h2) (by simpa using h1) (by simpa using h0)
  · intro z hz
    have h3 := hz ![0, 0, 0, 1]
    have h2 := hz ![0, 0, 1, 0]
    have h1 := hz ![0, 1, 0, 0]
    have h0 := hz ![1, 0, 0, 0]
    rw [hB] at h0 h1 h2 h3
    exact zero z (by simpa using h3) (by simpa using h2) (by simpa using h1) (by simpa using h0)
  · refine finrank_span_pair_eq_two fun s t h => ⟨?_, ?_⟩
    · simpa using congrFun h 0
    · simpa using congrFun h 2
  · intro z hz
    obtain ⟨h1, h2⟩ := (memL _ _).1 hz
    rw [hQ, h1, h2]
    ring
  · refine finrank_span_pair_eq_two fun s t h => ⟨?_, ?_⟩
    · simpa using congrFun h 0
    · simpa using congrFun h 1
  · intro z hz
    obtain ⟨h1, h2⟩ := (memM _ _).1 hz
    rw [hQ, h1, h2]
    ring
  · intro i i' hi
    refine (Submodule.eq_bot_iff _).2 fun z hz => ?_
    obtain ⟨h1, h2⟩ := (memL _ _).1 hz.1
    obtain ⟨h3, h4⟩ := (memL _ _).1 hz.2
    have hne : x i - x i' ≠ 0 := sub_ne_zero.2 fun h => hi (hx h)
    have h5 : z 0 = 0 := (mul_eq_zero.1 (show (x i - x i') * z 0 = 0 by
      linear_combination h3 - h1)).resolve_left hne
    have h6 : z 2 = 0 := (mul_eq_zero.1 (show (x i - x i') * z 2 = 0 by
      linear_combination h4 - h2)).resolve_left hne
    exact zero z h5 (by rw [h1, h5, mul_zero]) h6 (by rw [h2, h6, mul_zero])
  · intro j j' hj
    refine (Submodule.eq_bot_iff _).2 fun z hz => ?_
    obtain ⟨h1, h2⟩ := (memM _ _).1 hz.1
    obtain ⟨h3, h4⟩ := (memM _ _).1 hz.2
    have hne : y j - y j' ≠ 0 := sub_ne_zero.2 fun h => hj (hy h)
    have h5 : z 0 = 0 := (mul_eq_zero.1 (show (y j - y j') * z 0 = 0 by
      linear_combination h3 - h1)).resolve_left hne
    have h6 : z 1 = 0 := (mul_eq_zero.1 (show (y j - y j') * z 1 = 0 by
      linear_combination h4 - h2)).resolve_left hne
    exact zero z h5 h6 (by rw [h1, h5, mul_zero]) (by rw [h2, h6, mul_zero])
  · intro i j
    constructor
    · intro h
      have := congrFun h 0
      simp [gridPt, pt] at this
    · ext z
      rw [Submodule.mem_inf, memL, memM, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, -⟩
        refine ⟨z 0, ?_⟩
        funext k
        fin_cases k
        · simp [gridPt, pt]
        · simp [gridPt, pt, h1, mul_comm]
        · simp [gridPt, pt, h3, mul_comm]
        · simp only [gridPt, pt, h2, h3, Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul,
            Matrix.cons_val]
          ring
      · rintro ⟨t, rfl⟩
        simp only [gridPt, pt, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring

end GridWeakLefschetz

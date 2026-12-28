import Conjectures.GridWeakLefschetz.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The normal form of a grid and a general linear form
-/

namespace GridWeakLefschetz

open Module

variable {K : Type*} [Field K]

/-- The Segre map. -/
def tens (u v : Fin 2 → K) : Fin 4 → K := ![u 0 * v 0, u 1 * v 0, u 0 * v 1, u 1 * v 1]

theorem exists_smul_of_det {u w : Fin 2 → K} (hu : u ≠ 0) (h : u 0 * w 1 = u 1 * w 0) :
    ∃ t : K, w = t • u := by
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := fun h1 => hu (by funext i; fin_cases i <;> simp [h0, h1])
    refine ⟨w 1 / u 1, ?_⟩
    funext i
    fin_cases i
    · rw [h0, zero_mul, eq_comm, mul_eq_zero, or_iff_right h1] at h
      simp [h0, h]
    · simp [h1]
  · refine ⟨w 0 / u 0, ?_⟩
    funext i
    fin_cases i
    · simp [h0]
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination h

theorem tens_ne_zero {u v : Fin 2 → K} (hu : u ≠ 0) (hv : v ≠ 0) : tens u v ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp only [tens, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply]
    at h0 h1 h2 h3
  apply hu
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := fun h1 => hv (by funext i; fin_cases i <;> simp [hv0, h1])
    funext i
    fin_cases i
    · exact (mul_eq_zero.1 h2).resolve_right hv1
    · exact (mul_eq_zero.1 h3).resolve_right hv1
  · funext i
    fin_cases i
    · exact (mul_eq_zero.1 h0).resolve_right hv0
    · exact (mul_eq_zero.1 h1).resolve_right hv0

/-- The linear map with the given values on the standard basis. -/
def frame (e0 e1 e2 e3 : Fin 4 → K) : (Fin 4 → K) →ₗ[K] (Fin 4 → K) where
  toFun z := z 0 • e0 + z 1 • e1 + z 2 • e2 + z 3 • e3
  map_add' z w := by simp only [Pi.add_apply, add_smul]; abel
  map_smul' c z := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply]

theorem frame_apply (e0 e1 e2 e3 z : Fin 4 → K) :
    frame e0 e1 e2 e3 z = z 0 • e0 + z 1 • e1 + z 2 • e2 + z 3 • e3 := rfl

theorem frame_injective {l0 l1 m0 m1 : Submodule K (Fin 4 → K)} {e0 e1 e2 e3 : Fin 4 → K}
    (hl : l0 ⊓ l1 = ⊥) (hm : m0 ⊓ m1 = ⊥) (h0 : e0 ∈ l0 ⊓ m0) (h1 : e1 ∈ l1 ⊓ m0)
    (h2 : e2 ∈ l0 ⊓ m1) (h3 : e3 ∈ l1 ⊓ m1) (n0 : e0 ≠ 0) (n1 : e1 ≠ 0) (n2 : e2 ≠ 0)
    (n3 : e3 ≠ 0) : Function.Injective (frame e0 e1 e2 e3) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  rw [frame_apply] at hz
  have a1 : z 0 • e0 + z 2 • e2 ∈ l0 ⊓ l1 := by
    refine ⟨l0.add_mem (l0.smul_mem _ h0.1) (l0.smul_mem _ h2.1), ?_⟩
    have : z 0 • e0 + z 2 • e2 = -(z 1 • e1 + z 3 • e3) := by
      rw [eq_neg_iff_add_eq_zero, ← hz]; abel
    rw [this]
    exact l1.neg_mem (l1.add_mem (l1.smul_mem _ h1.1) (l1.smul_mem _ h3.1))
  rw [hl, Submodule.mem_bot] at a1
  have a2 : z 1 • e1 + z 3 • e3 = 0 := by
    rw [← hz, ← add_zero (z 1 • e1 + z 3 • e3), ← a1]; abel
  have key : ∀ {r s : K} {e f : Fin 4 → K}, e ∈ m0 → f ∈ m1 → e ≠ 0 → f ≠ 0 →
      r • e + s • f = 0 → r = 0 ∧ s = 0 := by
    intro r s e f he hf ne nf h
    have h' : r • e ∈ m0 ⊓ m1 := by
      refine ⟨m0.smul_mem _ he, ?_⟩
      rw [eq_neg_of_add_eq_zero_left h]
      exact m1.neg_mem (m1.smul_mem _ hf)
    rw [hm, Submodule.mem_bot] at h'
    rw [h', zero_add] at h
    exact ⟨(smul_eq_zero.1 h').resolve_right ne, (smul_eq_zero.1 h).resolve_right nf⟩
  obtain ⟨b0, b2⟩ := key h0.2 h2.2 n0 n2 a1
  obtain ⟨b1, b3⟩ := key h1.2 h3.2 n1 n3 a2
  funext i
  fin_cases i
  · exact b0
  · exact b1
  · exact b2
  · exact b3

/-- A grid on a smooth quadric is the image of a product of two sets of points of the projective
line under the Segre map, up to scaling and a linear change of coordinates. -/
theorem exists_segre {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) {p : Fin a × Fin b → Fin 4 → K}
    (h : IsGrid p) :
    ∃ (S : (Fin 4 → K) ≃ₗ[K] (Fin 4 → K)) (u : Fin a → Fin 2 → K) (v : Fin b → Fin 2 → K)
      (c : Fin a × Fin b → K), (∀ i, c i ≠ 0) ∧ (∀ i, u i ≠ 0) ∧ (∀ j, v j ≠ 0) ∧
      (∀ i i', i ≠ i' → u i 0 * u i' 1 ≠ u i 1 * u i' 0) ∧
      (∀ j j', j ≠ j' → v j 0 * v j' 1 ≠ v j 1 * v j' 0) ∧
      ∀ i j, p (i, j) = c (i, j) • S (tens (u i) (v j)) := by
  obtain ⟨Q, l, m, hQ, hl, hm, hll, hmm, hp⟩ := h
  set i0 : Fin a := ⟨0, by omega⟩ with hi0
  set i1 : Fin a := ⟨1, by omega⟩ with hi1
  set j0 : Fin b := ⟨0, by omega⟩ with hj0
  set j1 : Fin b := ⟨1, by omega⟩ with hj1
  have hi : i0 ≠ i1 := by simp [hi0, hi1]
  have hj : j0 ≠ j1 := by simp [hj0, hj1]
  have mem : ∀ i j, p (i, j) ∈ l i ⊓ m j := fun i j => by
    rw [(hp i j).2]; exact Submodule.mem_span_singleton_self _
  have ne : ∀ i j, p (i, j) ≠ 0 := fun i j => (hp i j).1
  -- the polar form vanishes on every line
  set B := Q.polarBilin with hB
  have polar0 : ∀ (L : Submodule K (Fin 4 → K)), (∀ v ∈ L, Q v = 0) → ∀ v ∈ L, ∀ w ∈ L,
      B v w = 0 := by
    intro L hL v hv w hw
    change Q (v + w) - Q v - Q w = 0
    rw [hL _ (L.add_mem hv hw), hL v hv, hL w hw]
    simp
  have Bl : ∀ i, ∀ v ∈ l i, ∀ w ∈ l i, B v w = 0 := fun i => polar0 _ (hl i).2
  have Bm : ∀ j, ∀ v ∈ m j, ∀ w ∈ m j, B v w = 0 := fun j => polar0 _ (hm j).2
  have Bself : ∀ i j, B (p (i, j)) (p (i, j)) = 0 := fun i j =>
    Bl i _ (mem i j).1 _ (mem i j).1
  have Bsymm : ∀ v w, B v w = B w v := fun v w => by
    change QuadraticMap.polar Q v w = QuadraticMap.polar Q w v
    exact QuadraticMap.polar_comm Q v w
  -- the two products of opposite points are nonzero
  have hsurj : Function.Surjective (frame (p (i0, j0)) (p (i1, j0)) (p (i0, j1)) (p (i1, j1))) :=
    LinearMap.injective_iff_surjective.1 (frame_injective (hll _ _ hi) (hmm _ _ hj) (mem _ _)
      (mem _ _) (mem _ _) (mem _ _) (ne _ _) (ne _ _) (ne _ _) (ne _ _))
  have hα : B (p (i0, j0)) (p (i1, j1)) ≠ 0 := by
    intro h0
    refine ne i0 j0 (hQ.1 _ fun w => ?_)
    obtain ⟨z, rfl⟩ := hsurj w
    rw [frame_apply, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h0,
      Bself, Bm j0 _ (mem i0 j0).2 _ (mem i1 j0).2, Bl i0 _ (mem i0 j0).1 _ (mem i0 j1).1]
    simp
  have hβ : B (p (i1, j0)) (p (i0, j1)) ≠ 0 := by
    intro h0
    refine ne i1 j0 (hQ.1 _ fun w => ?_)
    obtain ⟨z, rfl⟩ := hsurj w
    rw [frame_apply, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h0,
      Bself, Bm j0 _ (mem i1 j0).2 _ (mem i0 j0).2, Bl i1 _ (mem i1 j0).1 _ (mem i1 j1).1]
    simp
  set α := B (p (i0, j0)) (p (i1, j1)) with hαd
  set β := B (p (i1, j0)) (p (i0, j1)) with hβd
  set e0 := p (i0, j0)
  set e1 := p (i1, j0)
  set e2 := p (i0, j1)
  set e3 := (-(β / α)) • p (i1, j1) with he3
  have hκ : -(β / α) ≠ 0 := neg_ne_zero.2 (div_ne_zero hβ hα)
  have m3 : e3 ∈ l i1 ⊓ m j1 := Submodule.smul_mem _ _ (mem i1 j1)
  have n3 : e3 ≠ 0 := smul_ne_zero hκ (ne i1 j1)
  have hinj : Function.Injective (frame e0 e1 e2 e3) :=
    frame_injective (hll _ _ hi) (hmm _ _ hj) (mem _ _)
      (mem _ _) (mem _ _) m3 (ne _ _) (ne _ _) (ne _ _) n3
  set S := LinearEquiv.ofInjectiveEndo _ hinj with hS
  have hSa : ∀ z, S z = z 0 • e0 + z 1 • e1 + z 2 • e2 + z 3 • e3 := fun z => rfl
  have B03 : B e0 e3 = -β := by
    rw [he3, map_smul, smul_eq_mul, ← hαd]; field_simp
  have B02 : B e0 e2 = 0 := Bl i0 _ (mem i0 j0).1 _ (mem i0 j1).1
  have B13 : B e1 e3 = 0 := Bl i1 _ (mem i1 j0).1 _ m3.1
  have B01 : B e0 e1 = 0 := Bm j0 _ (mem i0 j0).2 _ (mem i1 j0).2
  have B23 : B e2 e3 = 0 := Bm j1 _ (mem i0 j1).2 _ m3.2
  have B21 : B e2 e1 = β := Bsymm e2 e1
  -- coordinates of vectors on the four special lines
  have cm0 : ∀ w ∈ m j0, ∃ r s, w = S ![r, s, 0, 0] := by
    intro w hw
    obtain ⟨z, rfl⟩ := S.surjective w
    refine ⟨z 0, z 1, ?_⟩
    have h1 : z 2 • e2 + z 3 • e3 ∈ m j0 ⊓ m j1 := by
      refine ⟨?_, (m j1).add_mem ((m j1).smul_mem _ (mem i0 j1).2) ((m j1).smul_mem _ m3.2)⟩
      have : z 2 • e2 + z 3 • e3 = S z - (z 0 • e0 + z 1 • e1) := by rw [hSa]; abel
      rw [this]
      exact (m j0).sub_mem hw ((m j0).add_mem ((m j0).smul_mem _ (mem i0 j0).2)
        ((m j0).smul_mem _ (mem i1 j0).2))
    rw [hmm _ _ hj, Submodule.mem_bot] at h1
    rw [hSa, hSa, add_assoc, h1]
    simp
  have cm1 : ∀ w ∈ m j1, ∃ r s, w = S ![0, 0, r, s] := by
    intro w hw
    obtain ⟨z, rfl⟩ := S.surjective w
    refine ⟨z 2, z 3, ?_⟩
    have h1 : z 0 • e0 + z 1 • e1 ∈ m j0 ⊓ m j1 := by
      refine ⟨(m j0).add_mem ((m j0).smul_mem _ (mem i0 j0).2)
        ((m j0).smul_mem _ (mem i1 j0).2), ?_⟩
      have : z 0 • e0 + z 1 • e1 = S z - (z 2 • e2 + z 3 • e3) := by rw [hSa]; abel
      rw [this]
      exact (m j1).sub_mem hw
        ((m j1).add_mem ((m j1).smul_mem _ (mem i0 j1).2) ((m j1).smul_mem _ m3.2))
    rw [hmm _ _ hj, Submodule.mem_bot] at h1
    rw [hSa, hSa, h1]
    simp
  have cl0 : ∀ w ∈ l i0, ∃ r s, w = S ![r, 0, s, 0] := by
    intro w hw
    obtain ⟨z, rfl⟩ := S.surjective w
    refine ⟨z 0, z 2, ?_⟩
    have h1 : z 1 • e1 + z 3 • e3 ∈ l i0 ⊓ l i1 := by
      refine ⟨?_, (l i1).add_mem ((l i1).smul_mem _ (mem i1 j0).1) ((l i1).smul_mem _ m3.1)⟩
      have : z 1 • e1 + z 3 • e3 = S z - (z 0 • e0 + z 2 • e2) := by rw [hSa]; abel
      rw [this]
      exact (l i0).sub_mem hw ((l i0).add_mem ((l i0).smul_mem _ (mem i0 j0).1)
        ((l i0).smul_mem _ (mem i0 j1).1))
    rw [hll _ _ hi, Submodule.mem_bot] at h1
    have : S z = z 0 • e0 + z 2 • e2 + (z 1 • e1 + z 3 • e3) := by rw [hSa]; abel
    rw [this, h1, hSa]
    simp
  have cl1 : ∀ w ∈ l i1, ∃ r s, w = S ![0, r, 0, s] := by
    intro w hw
    obtain ⟨z, rfl⟩ := S.surjective w
    refine ⟨z 1, z 3, ?_⟩
    have h1 : z 0 • e0 + z 2 • e2 ∈ l i0 ⊓ l i1 := by
      refine ⟨(l i0).add_mem ((l i0).smul_mem _ (mem i0 j0).1)
        ((l i0).smul_mem _ (mem i0 j1).1), ?_⟩
      have : z 0 • e0 + z 2 • e2 = S z - (z 1 • e1 + z 3 • e3) := by rw [hSa]; abel
      rw [this]
      exact (l i1).sub_mem hw
        ((l i1).add_mem ((l i1).smul_mem _ (mem i1 j0).1) ((l i1).smul_mem _ m3.1))
    rw [hll _ _ hi, Submodule.mem_bot] at h1
    have : S z = z 1 • e1 + z 3 • e3 + (z 0 • e0 + z 2 • e2) := by rw [hSa]; abel
    rw [this, h1, hSa]
    simp
  -- the parameters of the lines
  have hu : ∀ i, ∃ u : Fin 2 → K, u ≠ 0 ∧ p (i, j0) = S (tens u ![1, 0]) ∧
      ∃ t : K, t ≠ 0 ∧ p (i, j1) = t • S (tens u ![0, 1]) := by
    intro i
    obtain ⟨r, s, h1⟩ := cm0 _ (mem i j0).2
    obtain ⟨r', s', h2⟩ := cm1 _ (mem i j1).2
    have hrs : (![r, s] : Fin 2 → K) ≠ 0 := by
      intro h0
      apply ne i j0
      have e0 : r = 0 := congrFun h0 0
      have e1 : s = 0 := congrFun h0 1
      rw [h1, e0, e1, hSa]
      simp
    have h3 := Bl i _ (mem i j0).1 _ (mem i j1).1
    rw [h1, h2, hSa, hSa] at h3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_smul, add_zero,
      zero_add, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, B03,
      B02, B13, ← hβd] at h3
    have h4 : (s * r' - r * s') * β = 0 := by linear_combination h3
    have h5 := (mul_eq_zero.1 h4).resolve_right hβ
    obtain ⟨t, ht⟩ := exists_smul_of_det (w := ![r', s']) hrs (by simp; linear_combination -h5)
    have t0 : r' = t * r := congrFun ht 0
    have t1 : s' = t * s := congrFun ht 1
    have h6 : p (i, j1) = t • S (tens ![r, s] ![0, 1]) := by
      rw [h2, t0, t1, ← map_smul]
      congr 1
      funext k
      fin_cases k <;> simp [tens]
    refine ⟨![r, s], hrs, ?_, t, ?_, h6⟩
    · rw [h1]
      congr 1
      funext k
      fin_cases k <;> simp [tens]
    · rintro rfl
      rw [zero_smul] at h6
      exact ne _ _ h6
  have hv : ∀ j, ∃ v : Fin 2 → K, v ≠ 0 ∧ p (i0, j) = S (tens ![1, 0] v) ∧
      ∃ t : K, t ≠ 0 ∧ p (i1, j) = t • S (tens ![0, 1] v) := by
    intro j
    obtain ⟨r, s, h1⟩ := cl0 _ (mem i0 j).1
    obtain ⟨r', s', h2⟩ := cl1 _ (mem i1 j).1
    have hrs : (![r, s] : Fin 2 → K) ≠ 0 := by
      intro h0
      apply ne i0 j
      have e0 : r = 0 := congrFun h0 0
      have e1 : s = 0 := congrFun h0 1
      rw [h1, e0, e1, hSa]
      simp
    have h3 := Bm j _ (mem i0 j).2 _ (mem i1 j).2
    rw [h1, h2, hSa, hSa] at h3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_smul, add_zero,
      zero_add, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, B03,
      B01, B23, B21] at h3
    have h4 : (s * r' - r * s') * β = 0 := by linear_combination h3
    have h5 := (mul_eq_zero.1 h4).resolve_right hβ
    obtain ⟨t, ht⟩ := exists_smul_of_det (w := ![r', s']) hrs (by simp; linear_combination -h5)
    have t0 : r' = t * r := congrFun ht 0
    have t1 : s' = t * s := congrFun ht 1
    have h6 : p (i1, j) = t • S (tens ![0, 1] ![r, s]) := by
      rw [h2, t0, t1, ← map_smul]
      congr 1
      funext k
      fin_cases k <;> simp [tens]
    refine ⟨![r, s], hrs, ?_, t, ?_, h6⟩
    · rw [h1]
      congr 1
      funext k
      fin_cases k <;> simp [tens]
    · rintro rfl
      rw [zero_smul] at h6
      exact ne _ _ h6
  choose u hu0 hu1 tu htu hu2 using hu
  choose v hv0 hv1 tv htv hv2 using hv
  have hSt : ∀ i j, S (tens (u i) (v j)) ∈ l i ⊓ m j := by
    intro i j
    constructor
    · have : tens (u i) (v j) = v j 0 • tens (u i) ![1, 0] + v j 1 • tens (u i) ![0, 1] := by
        funext k
        fin_cases k <;> simp [tens, mul_comm]
      rw [this, map_add, map_smul, map_smul, ← hu1]
      refine (l i).add_mem ((l i).smul_mem _ (mem i j0).1) ((l i).smul_mem _ ?_)
      rw [← inv_smul_smul₀ (htu i) (S (tens (u i) ![0, 1])), ← hu2]
      exact (l i).smul_mem _ (mem i j1).1
    · have : tens (u i) (v j) = u i 0 • tens ![1, 0] (v j) + u i 1 • tens ![0, 1] (v j) := by
        funext k
        fin_cases k <;> simp [tens]
      rw [this, map_add, map_smul, map_smul, ← hv1]
      refine (m j).add_mem ((m j).smul_mem _ (mem i0 j).2) ((m j).smul_mem _ ?_)
      rw [← inv_smul_smul₀ (htv j) (S (tens ![0, 1] (v j))), ← hv2]
      exact (m j).smul_mem _ (mem i1 j).2
  have hc : ∀ ij : Fin a × Fin b, ∃ c : K, c ≠ 0 ∧ p ij = c • S (tens (u ij.1) (v ij.2)) := by
    rintro ⟨i, j⟩
    have h1 := hSt i j
    rw [(hp i j).2, Submodule.mem_span_singleton] at h1
    obtain ⟨c, hc⟩ := h1
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_smul, eq_comm, LinearEquiv.map_eq_zero_iff] at hc
      exact tens_ne_zero (hu0 i) (hv0 j) hc
    exact ⟨c⁻¹, inv_ne_zero hc0, by rw [← hc, inv_smul_smul₀ hc0]⟩
  choose c hc0 hc1 using hc
  refine ⟨S, u, v, c, hc0, hu0, hv0, ?_, ?_, fun i j => hc1 (i, j)⟩
  · intro i i' hii h0
    obtain ⟨t, ht⟩ := exists_smul_of_det (hu0 i) h0
    refine ne i' j0 ?_
    have h1 : p (i', j0) ∈ l i ⊓ l i' := by
      refine ⟨?_, (mem i' j0).1⟩
      have : tens (t • u i) ![1, 0] = t • tens (u i) ![1, 0] := by
        funext k
        fin_cases k <;> simp [tens]
      rw [hu1, ht, this, map_smul, ← hu1]
      exact (l i).smul_mem _ (mem i j0).1
    rwa [hll _ _ hii, Submodule.mem_bot] at h1
  · intro j j' hjj h0
    obtain ⟨t, ht⟩ := exists_smul_of_det (hv0 j) h0
    refine ne i0 j' ?_
    have h1 : p (i0, j') ∈ m j ⊓ m j' := by
      refine ⟨?_, (mem i0 j').2⟩
      have : tens ![1, 0] (t • v j) = t • tens ![1, 0] (v j) := by
        funext k
        fin_cases k <;> simp [tens]
      rw [hv1, ht, this, map_smul, ← hv1]
      exact (m j).smul_mem _ (mem i0 j).2
    rwa [hmm _ _ hjj, Submodule.mem_bot] at h1

end GridWeakLefschetz

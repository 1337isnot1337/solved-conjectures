import Conjectures.GorensteinFourSI.Compare
import Conjectures.GorensteinFourSI.Swap

/-!
# No long row

The comparison of the quotients on the surface of the long row contradicts the number of relations
that a failure of the growth bound requires.
-/

namespace GorensteinFourSI

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Pol Fun Form con con_mem hilbertFunction)
open ZanelloLevelFirstHalf (quo finrank_quo_add finrank_map_add mul_mem_pol)

/-- Comparison of two fractions after multiplication by the denominators. -/
theorem mul_le_of_fractions {c q u v x s : ℤ} (hv : 0 < v) (hs : 0 ≤ s) (hq : 0 ≤ q)
    (h : u * s ≤ v * x) (hc : c * v ≤ q * u) : c * s ≤ q * x := by
  refine le_of_mul_le_mul_left ?_ hv
  calc v * (c * s) = c * v * s := by ring
    _ ≤ q * u * s := mul_le_mul_of_nonneg_right hc hs
    _ = q * (u * s) := by ring
    _ ≤ q * (v * x) := mul_le_mul_of_nonneg_left h hq
    _ = v * (q * x) := by ring

theorem first_fraction {q a m s x : ℕ} (hk : q ≤ m + a)
    (h : tri (m + 1) * s ≤ tri (m + a + 1) * x) : ((q : ℤ) - 2 * a) * s ≤ q * x := by
  have t1 := two_mul_tri (m + 1)
  have t2 := two_mul_tri (m + a + 1)
  have h4 : 2 * tri (m + 1) * s ≤ 2 * tri (m + a + 1) * x := by
    rw [mul_assoc, mul_assoc]
    exact Nat.mul_le_mul_left 2 h
  rw [t1, t2] at h4
  refine mul_le_of_fractions (u := (m + 1) * (m + 1 + 1)) (v := (m + a + 1) * (m + a + 1 + 1))
    (by positivity) (by positivity) (by positivity) (by exact_mod_cast h4) ?_
  obtain ⟨c, hc⟩ : ∃ c, m + a = q + c := Nat.exists_eq_add_of_le hk
  have hm : (m : ℤ) = q + c - a := by
    have : (m : ℤ) + a = q + c := by exact_mod_cast hc
    linarith
  have h6 : (0 : ℤ) ≤ a * (2 * (q + c + 1) * (c + 1) + (q + 2 * c + 2) + q * a) := by positivity
  rw [hm]
  linarith [show (q : ℤ) * ((q + c - a + 1) * (q + c - a + 1 + 1)) -
    (q - 2 * a) * ((q + c - a + a + 1) * (q + c - a + a + 1 + 1)) =
      a * (2 * (q + c + 1) * (c + 1) + (q + 2 * c + 2) + q * a) by ring]

theorem second_fraction {q a z ρ : ℕ} (hq : 0 < q) (h : tri q * z ≤ tri (q + a) * ρ) :
    ((q : ℤ) - 2 * a) * z ≤ q * ρ := by
  have t1 := two_mul_tri q
  have t2 := two_mul_tri (q + a)
  have h4 : 2 * tri q * z ≤ 2 * tri (q + a) * ρ := by
    rw [mul_assoc, mul_assoc]
    exact Nat.mul_le_mul_left 2 h
  rw [t1, t2] at h4
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  refine mul_le_of_fractions (u := q * (q + 1)) (v := (q + a) * (q + a + 1))
    (by positivity) (by positivity) (by positivity) (by exact_mod_cast h4) ?_
  have h6 : (0 : ℤ) ≤ 3 * a ^ 2 * q + a * q + 2 * a ^ 3 + 2 * a ^ 2 := by positivity
  linarith [show (q : ℤ) * (q * (q + 1)) - (q - 2 * a) * ((q + a) * (q + a + 1)) =
    3 * a ^ 2 * q + a * q + 2 * a ^ 3 + 2 * a ^ 2 by ring]

/-- The combination of the four estimates. -/
theorem combine_estimates {q β a s x y z ρ : ℤ} (hq : 0 < q) (hβ : 0 ≤ β) (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hy : 0 ≤ y) (hqβ : 2 * β ≤ q) (haβ : 3 * a ≤ β) (hA : (q - 2 * a) * s ≤ q * x)
    (hB : (q - 2 * a) * z ≤ q * ρ) (h2 : x ≤ y + z) (hS : 2 * s ≤ q ^ 2 - q * β + β ^ 2)
    (hY : 2 * y ≤ β * β) : s + y ≤ ρ + q * β := by
  have hqa : 0 ≤ q - 2 * a := by linarith
  have hC : (q - 4 * a) * s ≤ q * ρ + q * y := by
    refine le_of_mul_le_mul_left ?_ hq
    have h4 := mul_le_mul_of_nonneg_left hA hqa
    have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hqa) hq.le
    have h6 := mul_le_mul_of_nonneg_left hB hq.le
    have h7 : 0 ≤ a * (q * y) := by positivity
    have h8 : 0 ≤ a ^ 2 * s := by positivity
    linarith [show (q - 2 * a) * ((q - 2 * a) * s) = q * ((q - 4 * a) * s) + 4 * (a ^ 2 * s) by ring,
      show q * ((q - 2 * a) * (y + z)) = q * (q * y) - 2 * (a * (q * y)) + q * ((q - 2 * a) * z) by
        ring, show (q - 2 * a) * (q * x) = q * ((q - 2 * a) * x) by ring,
      show q * (q * ρ + q * y) = q * (q * ρ) + q * (q * y) by ring]
  have hD : 4 * a * s ≤ q * (q * β) - q * (β * β) := by
    have h5 : 3 * (4 * a * s) ≤ 2 * β * (q ^ 2 - q * β + β ^ 2) := by
      calc 3 * (4 * a * s) = 2 * (3 * a) * (2 * s) := by ring
        _ ≤ 2 * β * (2 * s) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left hS (by positivity)
    have h6 : 0 ≤ β * ((q - 2 * β) * (q + β)) :=
      mul_nonneg hβ (mul_nonneg (by linarith) (by linarith))
    linarith [show 3 * (q * (q * β) - q * (β * β)) - 2 * β * (q ^ 2 - q * β + β ^ 2) =
      β * ((q - 2 * β) * (q + β)) by ring]
  refine le_of_mul_le_mul_left ?_ hq
  have h4 := mul_le_mul_of_nonneg_left hY hq.le
  linarith [show q * (s + y) = (q - 4 * a) * s + 4 * a * s + q * y by ring,
    show q * (2 * y) = 2 * (q * y) by ring, show q * (ρ + q * β) = q * ρ + q * (q * β) by ring]

/-- The numerical estimate at the end of the comparison. -/
theorem compare_numerics {q β a k s x y z ρ : ℕ} (ha : a = β / 3) (hq : 2 * β < q) (hk : q + β ≤ k)
    (hs : 2 * ((k + 3) * s) ≤ q ^ 3 + β ^ 3) (h1 : tri (k - a + 1) * s ≤ tri (k + 1) * x)
    (h2 : x ≤ y + z) (h3 : tri q * z ≤ tri (q + a) * ρ) (hy : (a + 1) * y ≤ tet β) :
    s + y ≤ ρ + q * β := by
  have hS : 2 * (s : ℤ) ≤ q ^ 2 - q * β + β ^ 2 := by
    have h4 : 2 * ((q + β) * s) ≤ q ^ 3 + β ^ 3 :=
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right s (by omega))).trans hs
    have h5 : (0 : ℤ) < q + β := by exact_mod_cast (show 0 < q + β by omega)
    refine le_of_mul_le_mul_left ?_ h5
    have h7 : 2 * (((q : ℤ) + β) * s) ≤ q ^ 3 + β ^ 3 := by exact_mod_cast h4
    linarith [show ((q : ℤ) + β) * (q ^ 2 - q * β + β ^ 2) = q ^ 3 + β ^ 3 by ring]
  have hY : 2 * (y : ℤ) ≤ β * β := by
    have h4 : 2 * ((β + 1) * y) ≤ β ^ 3 := by
      have h5 : (β + 1) * y ≤ 3 * (a + 1) * y := Nat.mul_le_mul_right y (by omega)
      have h6 := six_mul_tet β
      rw [mul_assoc] at h5
      omega
    have h5 : (0 : ℤ) < β + 1 := by positivity
    refine le_of_mul_le_mul_left ?_ h5
    have h7 : 2 * (((β : ℤ) + 1) * y) ≤ β ^ 3 := by exact_mod_cast h4
    have h8 : (0 : ℤ) ≤ β * β := by positivity
    linarith [show ((β : ℤ) + 1) * (β * β) = β ^ 3 + β * β by ring]
  have := combine_estimates (q := q) (β := β) (a := a) (s := s) (x := x) (y := y) (z := z) (ρ := ρ)
    (by omega) (by positivity) (by positivity) (by positivity) (by positivity) (by omega) (by omega)
    (first_fraction (m := k - a) (by omega) (by rwa [Nat.sub_add_cancel (by omega : a ≤ k)]))
    (second_fraction (by omega) h3) (by exact_mod_cast h2) hS hY
  exact_mod_cast this

/-- The rank of a power of a general linear form in terms of the dimension of the space. -/
theorem rank_fraction {F : Type*} [Field F] [CharZero F] {Φ : Fun (Fin 4) F} {e n k : ℕ}
    {α β μ : Fin 4} (hαβ : α ≠ β) (hall : ∀ i, i = α ∨ i = β ∨ i = μ ∨ i = 3)
    (hΦ : Φ ∈ Form (Fin 4) F e) (h : n + k = e)
    {Dα Dβ : Derivation ℤ (MvPolynomial (Fin 4) F) (MvPolynomial (Fin 4) F)}
    (hα : Dα (X μ) = X α) (hβ : Dβ (X μ) = X β) (hαI : ∀ f ∈ kerIdeal Φ, Dα f ∈ kerIdeal Φ)
    (hβI : ∀ f ∈ kerIdeal Φ, Dβ f ∈ kerIdeal Φ) {W : Submodule F (MvPolynomial (Fin 4) F)}
    (hW : W ≤ Pol (Fin 4) F n) (hαW : ∀ f ∈ W, Dα f ∈ W) (hβW : ∀ f ∈ W, Dβ f ∈ W)
    (h3 : ∀ f ∈ W, X 3 * f ∈ kerIdeal Φ) {a : ℕ} (ha : a ≤ k) :
    tri (k - a + 1) * finrank F (W.map (quo (kerIdeal Φ))) ≤ tri (k + 1) *
      finrank F ((W.map (LinearMap.mulLeft F (X μ ^ a))).map (quo (kerIdeal Φ))) := by
  obtain ⟨δ, hδ, hδ1, hδ2⟩ := exists_contraction hαβ hall hΦ h hα hβ hαI hβI hW hαW hβW h3
  have h1 := hδ k le_rfl
  have h2 := hδ (k - a) (Nat.sub_le _ _)
  rw [Nat.sub_self, pow_zero, map_mulLeft_one] at h1
  rw [show k - (k - a) = a by omega] at h2
  rw [h1, h2]
  exact partial_sum_le (x := fun l => ∑ v ∈ Finset.range (l + 1), δ v)
    (fun l hl => partial_sum_step hδ2 hδ1 hl) (Nat.sub_le _ _) le_rfl

variable {K : Type*} [Field K] {Φ : Fun (Fin 4) K} {e i q b r : ℕ} {R : Multiset ℕ}

theorem move_mem_mul_map {j m : Fin 4} {H : Sf K} (hH : move j m H = 0)
    {A : Submodule (Fr K) (Sf K)} (hA : ∀ f ∈ A, move j m f ∈ A) :
    ∀ f ∈ A.map (LinearMap.mulLeft (Fr K) H), move j m f ∈ A.map (LinearMap.mulLeft (Fr K) H) := by
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨move j m w, hA w hw, ?_⟩
  change H * move j m w = move j m (H * w)
  rw [Derivation.leibniz, hH, smul_zero, add_zero, smul_eq_mul]

theorem move_mem_divided {j m : Fin 4} {P : MvPolynomial (Fin 4) K} {A : Submodule (Fr K) (Sf K)}
    (hA : ∀ f ∈ A, move j m f ∈ A) {l : ℕ} :
    ∀ f ∈ divided (gen Φ) (phi K P) A l, move j m f ∈ divided (gen Φ) (phi K P) A l := by
  intro f hf
  refine ⟨move_preserves j m l f hf.1, ?_⟩
  obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.1 hf.2
  refine Submodule.mem_sup.2 ⟨move j m a, hA a ha, move j m c, move_mem_gen j m hc, ?_⟩
  change _ = phi K P * move j m f
  change a + c = phi K P * f at hac
  rw [← map_add, hac, Derivation.leibniz, move_phi, smul_zero, add_zero, smul_eq_mul]

/-- The rank of a power of `X 2` on the first kernel of the surface. -/
theorem LongRow.mul_rank_surface_le [CharZero K] (hΦ : Φ ∈ Form (Fin 4) K e)
    (hL : LongRow Φ e i q b r R) (hie : i ≤ e) {P : MvPolynomial (Fin 4) K}
    (hP : P ∈ Pol (Fin 4) K (i + 1 - q)) (hP0 : P ≠ 0)
    (hU : ∀ y ∈ Pol (Fin 2) (Fr K) (q - 1), y * lineMap K P ∈ lineForms (gen Φ) i) (a : ℕ) :
    (a + 1) * finrank (Fr K) (((killed (gen Φ ⊔ Ideal.span {phi K P}) (X 3) (i - 1)).map
      (LinearMap.mulLeft (Fr K) (X 2 ^ a))).map (quo (gen Φ ⊔ Ideal.span {phi K P}))) ≤ tet R.sum := by
  set WD := killed (gen Φ ⊔ Ideal.span {phi K P}) (X 3) (i - 1)
  set Y := finrank (Fr K) ((WD.map (LinearMap.mulLeft (Fr K) (X 2 ^ a))).map
    (quo (gen Φ ⊔ Ideal.span {phi K P}))) with hY
  have hWDfd : FiniteDimensional (Fr K) WD := finite_of_le_pol (killed_le _ _ _)
  refine le_trans ?_ (hL.sum_rank_surface hΦ hP hP0 hU hie (a + 1))
  have h8 : (a + 1) * Y = ∑ _u ∈ Finset.range (a + 1), Y := by
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [h8]
  refine Finset.sum_le_sum fun u hu => ?_
  have hu' := Finset.mem_range.1 hu
  rw [hY, ← Submodule.map_comp, ← Submodule.map_comp]
  refine finrank_map_le_of_ker fun x _ hx => ?_
  refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
  have hx' : X 2 ^ u * x ∈ gen Φ ⊔ Ideal.span {phi K P} := Ideal.Quotient.eq_zero_iff_mem.1 hx
  change X 2 ^ a * x ∈ _
  rw [show a = a - u + u by omega, pow_add, mul_assoc]
  exact Ideal.mul_mem_left _ _ hx'

/-- **Transport of a space killed by `X 3`** to the dual of the section of the quotient by `P`. -/
theorem exists_transport [CharZero K] (hK : TwoSection K) (hΦ : Φ ∈ Form (Fin 4) K e)
    (hie : 2 * (i + 1) ≤ e) {P : MvPolynomial (Fin 4) K} (hP : P ∈ Pol (Fin 4) K (i + 1 - q))
    (hq : 2 ≤ q) {a : ℕ} (hqa : q + 2 * a ≤ i) {A : Submodule (Fr K) (Sf K)}
    (hApol : A ≤ Pol (Fin 4) (Fr K) (a + (i - 1))) (hA3 : ∀ f ∈ A, X 3 * f ∈ gen Φ)
    (hAm : ∀ m : Fin 4, ∀ f ∈ A, move 1 m f ∈ A) :
    ∃ z : ℕ, finrank (Fr K) (A.map (quo (gen Φ))) ≤
        finrank (Fr K) (A.map (quo (gen Φ ⊔ Ideal.span {phi K P}))) + z ∧
      tri q * z ≤ tri (q + a) * finrank (Fr K) (((Pol (Fin 4) (Fr K) (q - 1)).map (LinearMap.mulLeft (Fr K) (X 1 ^ a))).map
        (quo (gen (con P Φ) ⊔ Ideal.span {X 3}))) := by
  have : CharZero (Fr K) := charZero_of_injective_algebraMap (algebraMap K (Fr K)).injective
  have hPd := phi_mem_pol hP
  have hCI : ∀ f, f ∈ gen (con P Φ) ↔ phi K P * f ∈ gen Φ := fun f => mem_gen_con
  have hJ := kerIdeal_isHomogeneous (lift_mem hΦ)
  -- division by the equation of the surface
  have h9 := finrank_le_divided hJ hPd hCI hApol (l := q - 2 + a) (by omega)
  set V := divided (gen Φ) (phi K P) A (q - 2 + a)
  have hVpol : V ≤ Pol (Fin 4) (Fr K) (q - 2 + a) := inf_le_left
  have hVfd : FiniteDimensional (Fr K) V := finite_of_le_pol hVpol
  have hV3 : ∀ v ∈ V, X 3 * v ∈ gen (con P Φ) := fun v hv =>
    divided_killed hCI hA3 hv
  -- transport to the dual degree
  have hconΦ : con P Φ ∈ Form (Fin 4) K (e - (i + 1 - q)) :=
    con_mem hΦ hP (Nat.add_sub_cancel' (by omega))
  obtain ⟨Q, hQ, hQinj⟩ := exists_injective_product hK hconΦ (l := q - 2 + a)
    (e + 2 - i - q - 2 * a) (by omega)
  set Z := V.map (LinearMap.mulLeft (Fr K) (phi K Q)) with hZ
  have hZpol : Z ≤ Pol (Fin 4) (Fr K) (e - i - a) := by
    rintro _ ⟨v, hv, rfl⟩
    have := mul_mem_pol (phi_mem_pol hQ) (hVpol hv)
    rwa [show e + 2 - i - q - 2 * a + (q - 2 + a) = e - i - a by omega] at this
  have hZfd : FiniteDimensional (Fr K) Z := finite_of_le_pol hZpol
  have h11 : finrank (Fr K) (V.map (quo (gen (con P Φ)))) ≤
      finrank (Fr K) (Z.map (quo (gen (con P Φ)))) :=
    finrank_quo_le_of_mul (P := phi K Q) (fun v hv => ⟨v, hv, rfl⟩)
      fun v hv => hQinj v (hVpol hv) (hV3 v hv)
  have hZ3 : ∀ y ∈ Z, X 3 * y ∈ gen (con P Φ) := by
    rintro _ ⟨v, hv, rfl⟩
    change X 3 * (phi K Q * v) ∈ _
    rw [mul_left_comm]
    exact Ideal.mul_mem_left _ _ (hV3 v hv)
  have hZm : ∀ m : Fin 4, ∀ f ∈ Z, move 1 m f ∈ Z := fun m =>
    move_mem_mul_map (move_phi 1 m Q) (move_mem_divided (hAm m))
  have h12 := rank_fraction (α := 0) (β := 2) (μ := 1) (n := e - i - a) (k := q - 1 + a) (by decide)
    (by decide) (lift_mem hconΦ) (by omega) (Dα := move 1 0) (Dβ := move 1 2)
    (by rw [move_X, ite_eq_left rfl]) (by rw [move_X, ite_eq_left rfl])
    (fun f hf => move_mem_gen 1 0 hf) (fun f hf => move_mem_gen 1 2 hf) hZpol (hZm 0) (hZm 2) hZ3
    (show a ≤ q - 1 + a by omega)
  rw [Nat.add_sub_cancel, Nat.sub_add_cancel (by omega : 1 ≤ q),
    show q - 1 + a + 1 = q + a by omega] at h12
  have hX1 : (X 1 ^ a : Sf K).IsHomogeneous a := by
    simpa using (isHomogeneous_X (Fr K) (1 : Fin 4)).pow a
  have h13 := rank_le_dual (T := X 1 ^ a) (L := X 3) (j := q - 1) (lift_mem hconΦ) hX1
    (show e - i - a + a + (q - 1) = e - (i + 1 - q) by omega) hZpol hZ3
  exact ⟨_, h9.trans (Nat.add_le_add_left h11 _), h12.trans (Nat.mul_le_mul_left _ h13)⟩

/-- The rank of a power of `X 2` on the first kernel. -/
theorem rank_killed_fraction [CharZero K] (hΦ : Φ ∈ Form (Fin 4) K e) (hi : 1 ≤ i) (hie : i ≤ e)
    {a : ℕ} (ha : a ≤ e + 1 - i) :
    tri (e + 1 - i - a + 1) * sect Φ (e + 1 - i) ≤ tri (e + 1 - i + 1) *
      finrank (Fr K) (((killed (gen Φ) (X 3) (i - 1)).map
        (LinearMap.mulLeft (Fr K) (X 2 ^ a))).map (quo (gen Φ))) := by
  have : CharZero (Fr K) := charZero_of_injective_algebraMap (algebraMap K (Fr K)).injective
  have hWm : ∀ m : Fin 4, ∀ f ∈ killed (gen Φ) (X 3) (i - 1),
      move 2 m f ∈ killed (gen Φ) (X 3) (i - 1) := fun m =>
    move_mem_killed (fun f hf => move_mem_gen 2 m hf) (by rw [move_X, ite_eq_right (by decide)])
  have h8 := rank_fraction (α := 0) (β := 1) (μ := 2) (n := i - 1) (k := e + 1 - i) (by decide)
    (by decide) (lift_mem hΦ) (by omega) (Dα := move 2 0) (Dβ := move 2 1)
    (by rw [move_X, ite_eq_left rfl]) (by rw [move_X, ite_eq_left rfl])
    (fun f hf => move_mem_gen 2 0 hf) (fun f hf => move_mem_gen 2 1 hf) (killed_le _ _ _)
    (hWm 0) (hWm 1) (fun f hf => (mem_killed.1 hf).2) ha
  have hWs : finrank (Fr K) ((killed (gen Φ) (X 3) (i - 1)).map (quo (gen Φ))) =
      sect Φ (e + 1 - i) := finrank_killed hΦ (by omega)
  change _ * finrank (Fr K) ((killed (gen Φ) (X 3) (i - 1)).map (quo (gen Φ))) ≤ _ at h8
  rwa [hWs] at h8

/-- The number of relations of the section, in terms of the two quotients. -/
theorem LongRow.relations_surface_le [CharZero K] (hΦ : Φ ∈ Form (Fin 4) K e)
    (hL : LongRow Φ e i q b r R) {P : MvPolynomial (Fin 4) K}
    (hP : P ∈ Pol (Fin 4) K (i + 1 - q)) (hP0 : P ≠ 0)
    (hU : ∀ y ∈ Pol (Fin 2) (Fr K) (q - 1), y * lineMap K P ∈ lineForms (gen Φ) i) (a : ℕ) :
    tri (i + 1) + finrank (Fr K) (((Pol (Fin 4) (Fr K) (q - 1)).map
      (LinearMap.mulLeft (Fr K) (X 1 ^ a))).map (quo (gen (con P Φ) ⊔ Ideal.span {X 3}))) ≤
      tri q + tri R.sum + finrank (Fr K) (((killed (gen Φ ⊔ Ideal.span {phi K P}) (X 3) (i - 1)).map
        (LinearMap.mulLeft (Fr K) (X 2 ^ a))).map (quo (gen Φ ⊔ Ideal.span {phi K P}))) +
        sect Φ i := by
  have hd := hL.le_degree
  have hqb := hL.two_mul_lt
  have hPd := phi_mem_pol hP
  have hCI : ∀ f, f ∈ gen (con P Φ) ↔ phi K P * f ∈ gen Φ := fun f => mem_gen_con
  have hJ := kerIdeal_isHomogeneous (lift_mem hΦ)
  have hX3 := isHomogeneous_X (Fr K) (3 : Fin 4)
  have hij : i + 1 - q + (q - 1) = i := by omega
  -- the section
  have h1 := section_le (L := X 3) hPd hij hCI
  have h2 := section_surface_le (J := gen Φ) hPd hX3 hij
  have h3 := kernel_add_rank_le (T := X 1 ^ a) hJ hPd hX3 hij hCI
  have h4 := hL.finrank_equations_surface hΦ hP hP0 hU
  rw [hilbertFunction_X3, hilbertFunction_X3, Nat.sub_add_cancel (by omega : 1 ≤ q)] at h2
  rw [finrank_pow_swap] at h3
  change _ ≤ sect Φ i + _ at h1
  dsimp only [gen] at *
  omega

/-- The transport for the image of the first kernel under a power of `X 2`. -/
theorem exists_transport_killed [CharZero K] (hK : TwoSection K) (hΦ : Φ ∈ Form (Fin 4) K e)
    (hie : 2 * (i + 1) ≤ e) {P : MvPolynomial (Fin 4) K} (hP : P ∈ Pol (Fin 4) K (i + 1 - q))
    (hq : 2 ≤ q) {a : ℕ} (hqa : q + 2 * a ≤ i) :
    ∃ z : ℕ, finrank (Fr K) (((killed (gen Φ) (X 3) (i - 1)).map
        (LinearMap.mulLeft (Fr K) (X 2 ^ a))).map (quo (gen Φ))) ≤
      finrank (Fr K) (((killed (gen Φ ⊔ Ideal.span {phi K P}) (X 3) (i - 1)).map
        (LinearMap.mulLeft (Fr K) (X 2 ^ a))).map (quo (gen Φ ⊔ Ideal.span {phi K P}))) + z ∧
      tri q * z ≤ tri (q + a) * finrank (Fr K) (((Pol (Fin 4) (Fr K) (q - 1)).map
        (LinearMap.mulLeft (Fr K) (X 1 ^ a))).map (quo (gen (con P Φ) ⊔ Ideal.span {X 3}))) := by
  have hX2 : (X 2 ^ a : Sf K).IsHomogeneous a := by
    simpa using (isHomogeneous_X (Fr K) (2 : Fin 4)).pow a
  have hpol : (killed (gen Φ) (X 3) (i - 1)).map (LinearMap.mulLeft (Fr K) (X 2 ^ a)) ≤
      Pol (Fin 4) (Fr K) (a + (i - 1)) := by
    rintro _ ⟨w, hw, rfl⟩
    exact mul_mem_pol hX2 (mem_killed.1 hw).1
  have h3 : ∀ f ∈ (killed (gen Φ) (X 3) (i - 1)).map (LinearMap.mulLeft (Fr K) (X 2 ^ a)),
      X 3 * f ∈ gen Φ := by
    rintro _ ⟨w, hw, rfl⟩
    have h4 : X 3 * w ∈ gen Φ := (mem_killed.1 hw).2
    have h5 : X 2 ^ a * (X 3 * w) ∈ gen Φ := (gen Φ).mul_mem_left (X 2 ^ a) h4
    have h6 : X 3 * (X 2 ^ a * w) = X 2 ^ a * (X 3 * w) := mul_left_comm _ _ _
    exact (congrArg (· ∈ gen Φ) h6).mpr h5
  have hm : ∀ m : Fin 4, ∀ f ∈ (killed (gen Φ) (X 3) (i - 1)).map
      (LinearMap.mulLeft (Fr K) (X 2 ^ a)), move 1 m f ∈ (killed (gen Φ) (X 3) (i - 1)).map
        (LinearMap.mulLeft (Fr K) (X 2 ^ a)) := by
    intro m
    refine move_mem_mul_map ?_ (move_mem_killed (fun f hf => move_mem_gen 1 m hf) ?_)
    · rw [Derivation.leibniz_pow, move_X, ite_eq_right (by decide), smul_zero, smul_zero]
    · rw [move_X, ite_eq_right (by decide)]
  obtain ⟨z, h9, h10⟩ := exists_transport hK hΦ hie hP hq hqa hpol h3 hm
  refine ⟨z, h9.trans (Nat.add_le_add_right ?_ z), h10⟩
  have hWD : FiniteDimensional (Fr K) (killed (gen Φ ⊔ Ideal.span {phi K P}) (X 3) (i - 1)) :=
    finite_of_le_pol (killed_le _ _ _)
  refine finrank_mono (Submodule.map_mono (Submodule.map_mono fun f hf => ?_))
  exact mem_killed.2 ⟨(mem_killed.1 hf).1, Ideal.mem_sup_left (mem_killed.1 hf).2⟩

/-- **There is no long row.** -/
theorem LongRow.false [CharZero K] (hK : TwoSection K) (hΦ : Φ ∈ Form (Fin 4) K e) (hΦ0 : Φ ≠ 0)
    (hL : LongRow Φ e i q b r R) (hie : 2 * (i + 1) ≤ e) : False := by
  have : CharZero (Fr K) := charZero_of_injective_algebraMap (algebraMap K (Fr K)).injective
  obtain ⟨P, hP, hP0, hU⟩ := hL.exists_form hK hΦ hΦ0 hie
  have hd := hL.le_degree
  have hqb := hL.two_mul_lt
  have hR := hL.sum_add_le
  have hR1 := hL.one_le_sum
  obtain ⟨a, ha⟩ : ∃ a, a = R.sum / 3 := ⟨_, rfl⟩
  have h1 := hL.relations_surface_le hΦ hP hP0 hU a
  have h5 := hL.relations
  have h6 := hL.kernel_le
  have h7 := hL.mul_rank_surface_le hΦ (by omega) hP hP0 hU a
  have h8 := rank_killed_fraction hΦ (i := i) (by omega) (by omega) (show a ≤ e + 1 - i by omega)
  obtain ⟨z, h9, h10⟩ := exists_transport_killed hK hΦ hie hP (by omega) (a := a) (by omega)
  -- the numerical contradiction
  have h14 := compare_numerics ha (by omega : 2 * R.sum < q) (by omega : q + R.sum ≤ e + 1 - i) h6 h8
    h9 h10 h7
  have h15 := tri_add q R.sum
  have h16 := tri_mono (show q + R.sum ≤ q + b + 1 by omega)
  omega

end GorensteinFourSI

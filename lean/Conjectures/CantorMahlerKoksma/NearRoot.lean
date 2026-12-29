import Conjectures.CantorMahlerKoksma.Compete

/-!
# Small values force a nearby root

If an irreducible integer polynomial is small at a real number, or has a very close real root, then
the number is close to the real part of a complex root. The discriminant bounds the derivative at the
nearest root from below.
-/

namespace CantorMahlerKoksma

open Finset Polynomial

noncomputable section

theorem height_derivative (P : ℤ[X]) :
    (height (derivative P) : ℝ) ≤ P.natDegree * height P := by
  refine height_le (by positivity) fun i => ?_
  rw [coeff_derivative]
  push_cast
  rw [abs_mul]
  by_cases hi : i + 1 ≤ P.natDegree
  · have h1 : |((i : ℝ) + 1)| ≤ P.natDegree := by
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast hi
    have h2 := abs_coeff_le_height P (i + 1)
    calc _ ≤ (height P : ℝ) * P.natDegree := by gcongr
      _ = _ := mul_comm _ _
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp; positivity

theorem norm_multiset_prod (T : Multiset ℂ) (g : ℂ → ℂ) :
    ‖(T.map g).prod‖ = (T.map fun ζ => ‖g ζ‖).prod := by
  induction T using Multiset.induction with
  | empty => simp
  | cons a T ih => simp [ih]

/-- The derivative at a root is at least a negative power of the height. -/
theorem derivative_root_ge {n : ℕ} {G : ℤ[X]} (hG : Irreducible G) (hd : G.natDegree = n + 1)
    {γ : ℂ} (hγ : γ ∈ (G.map (Int.castRingHom ℂ)).roots) :
    1 ≤ ‖aeval γ (derivative G)‖ * ((n + 1) ^ 2 * (n + 2) * (height G : ℝ) ^ 2) ^ n := by
  have hinjC := RingHom.injective_int (Int.castRingHom ℂ)
  have hinjQ := RingHom.injective_int (Int.castRingHom ℚ)
  set f := G.map (Int.castRingHom ℂ) with hf
  have hfd : f.natDegree = n + 1 := by rw [hf, natDegree_map_eq_of_injective hinjC, hd]
  have hH := one_le_height hG.ne_zero
  have hn' : (derivative G).natDegree ≤ n := by
    have := natDegree_derivative_le G; omega
  obtain ⟨T, hT⟩ := Multiset.exists_cons_of_mem hγ
  have hTc : T.card = n := by
    have h1 := (IsAlgClosed.splits f).natDegree_eq_card_roots
    rw [hT, Multiset.card_cons, hfd] at h1; omega
  have hR : resultant G (derivative G) ≠ 0 := by
    intro h2
    have h3 : resultant (G.map (Int.castRingHom ℚ)) ((derivative G).map (Int.castRingHom ℚ)) = 0 := by
      have := resultant_map_map G (derivative G) G.natDegree (derivative G).natDegree (Int.castRingHom ℚ)
      rw [h2, map_zero] at this
      rwa [natDegree_map_eq_of_injective hinjQ, natDegree_map_eq_of_injective hinjQ]
    refine resultant_ne_zero _ _ ?_ h3
    rw [← derivative_map]
    exact (irreducible_mapQ hG (by omega)).separable
  have hval : ((resultant G (derivative G) : ℤ) : ℂ) = f.leadingCoeff ^ (derivative G).natDegree *
      (f.roots.map fun ζ => aeval ζ (derivative G)).prod := by
    have h2 := resultant_map_map G (derivative G) G.natDegree (derivative G).natDegree
      (Int.castRingHom ℂ)
    have h3 := resultant_eq_prod_eval f ((derivative G).map (Int.castRingHom ℂ))
      (derivative G).natDegree natDegree_map_le (IsAlgClosed.splits _)
    rw [hf, natDegree_map_eq_of_injective hinjC, h2] at h3
    refine h3.trans ?_
    congr 2
    refine Multiset.map_congr rfl fun ζ _ => ?_
    rw [eval_map, aeval_def]; rfl
  have h7 := congrArg norm hval
  rw [Complex.norm_intCast, norm_mul, norm_pow, hT, Multiset.map_cons, Multiset.prod_cons, norm_mul,
    norm_multiset_prod] at h7
  have hmm : ‖f.leadingCoeff‖ * (T.map fun ζ => max 1 ‖ζ‖).prod ≤ (n + 2) * height G := by
    have h1 := mm_le G
    rw [mm, ← hf, mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hT, Multiset.map_cons,
      Multiset.prod_cons, hd] at h1
    push_cast at h1
    have h0 : 0 ≤ (T.map fun ζ => max 1 ‖ζ‖).prod :=
      Multiset.prod_nonneg fun y hy => by
        obtain ⟨ζ, -, rfl⟩ := Multiset.mem_map.1 hy; positivity
    calc _ ≤ ‖f.leadingCoeff‖ * (max 1 ‖γ‖ * (T.map fun ζ => max 1 ‖ζ‖).prod) := by
          gcongr; exact le_mul_of_one_le_left h0 (le_max_left _ _)
      _ ≤ _ := by linarith
  have hterm : ∀ ζ : ℂ, ‖aeval ζ (derivative G)‖ ≤ (n + 1) ^ 2 * height G * max 1 ‖ζ‖ ^ n := by
    intro ζ
    refine (norm_aeval_le (derivative G) hn' (le_max_left 1 ‖ζ‖) (le_max_right _ _)).trans ?_
    have h1 := height_derivative G
    rw [hd] at h1; push_cast at h1
    calc _ ≤ (n + 1) * max 1 ‖ζ‖ ^ n * ((n + 1) * height G) := by gcongr
      _ = _ := by ring
  have hrest : (T.map fun ζ => ‖aeval ζ (derivative G)‖).prod ≤
      ((n + 1) ^ 2 * height G) ^ n * (T.map fun ζ => max 1 ‖ζ‖).prod ^ n := by
    refine (Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _) fun ζ _ => hterm ζ).trans ?_
    rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hTc,
      Multiset.prod_map_pow]
  have hlc : 1 ≤ ‖f.leadingCoeff‖ := by
    rw [hf, leadingCoeff_map_of_injective hinjC]
    have := one_le_abs_int (leadingCoeff_ne_zero.2 hG.ne_zero)
    simpa using this
  have hP0 : 0 ≤ (T.map fun ζ => max 1 ‖ζ‖).prod := Multiset.prod_nonneg fun y hy => by
    obtain ⟨ζ, -, rfl⟩ := Multiset.mem_map.1 hy; positivity
  calc (1 : ℝ) ≤ |((resultant G (derivative G) : ℤ) : ℝ)| := one_le_abs_int hR
    _ = _ := h7
    _ ≤ ‖f.leadingCoeff‖ ^ n * (‖aeval γ (derivative G)‖ *
          (((n + 1) ^ 2 * height G) ^ n * (T.map fun ζ => max 1 ‖ζ‖).prod ^ n)) := by
        have h0 := (norm_nonneg _).trans_eq (norm_multiset_prod T fun ζ => aeval ζ (derivative G))
        gcongr
    _ = ‖aeval γ (derivative G)‖ * (((n + 1) ^ 2 * height G) ^ n *
          (‖f.leadingCoeff‖ * (T.map fun ζ => max 1 ‖ζ‖).prod) ^ n) := by rw [mul_pow _ _ n]; ring
    _ ≤ ‖aeval γ (derivative G)‖ * (((n + 1) ^ 2 * height G) ^ n * ((n + 2) * height G) ^ n) := by
        gcongr
    _ = _ := by rw [← mul_pow]; ring

/-- A failure of either lower bound puts the number near the real part of a complex root. -/
theorem near_root (m : ℕ) (hm : m ≠ 0) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (V ξ : ℝ) (G : ℤ[X]), Irreducible G →
    G.natDegree = m → ¬ Scheme.Beaten V ξ G →
    ∃ γ ∈ (G.map (Int.castRingHom ℂ)).roots, |ξ - γ.re| ≤ C * (height G : ℝ) ^ (-V + 2 * m) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  refine ⟨(2 * ((n + 1) ^ 2 * (n + 2))) ^ n, one_le_pow₀ (by nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]),
    fun V ξ G hG hd hB => ?_⟩
  have hinjC := RingHom.injective_int (Int.castRingHom ℂ)
  have hH := one_le_height hG.ne_zero
  have hH0 : (0 : ℝ) < height G := by linarith
  have hC : (1 : ℝ) ≤ (2 * ((n + 1) ^ 2 * (n + 2))) ^ n :=
    one_le_pow₀ (by nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  set f := G.map (Int.castRingHom ℂ) with hf
  have hf0 : f ≠ 0 := (Polynomial.map_ne_zero_iff hinjC).2 hG.ne_zero
  have hfd : f.natDegree = n + 1 := by rw [hf, natDegree_map_eq_of_injective hinjC, hd]
  have heval : ∀ z : ℂ, aeval z G = f.eval z := fun z => by rw [hf, eval_map, aeval_def]; rfl
  unfold Scheme.Beaten at hB
  rw [not_and_or] at hB
  rcases hB with hB | hB
  · rw [not_le] at hB
    have hne : f.roots.toFinset.Nonempty := by
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root f (by
        rw [degree_eq_natDegree hf0, hfd]; exact_mod_cast n.succ_ne_zero)
      exact ⟨z, Multiset.mem_toFinset.2 ((mem_roots hf0).2 hz)⟩
    obtain ⟨γ, hγ, hmin⟩ := f.roots.toFinset.exists_min_image (fun z => ‖(ξ : ℂ) - z‖) hne
    rw [Multiset.mem_toFinset] at hγ
    refine ⟨γ, hγ, ?_⟩
    obtain ⟨T, hT⟩ := Multiset.exists_cons_of_mem hγ
    have hTc : T.card = n := by
      have h1 := (IsAlgClosed.splits f).natDegree_eq_card_roots
      rw [hT, Multiset.card_cons, hfd] at h1; omega
    set g : ℂ[X] := (T.map fun ζ => X - C ζ).prod with hg
    have hfac : f = C f.leadingCoeff * ((X - C γ) * g) := by
      have := (IsAlgClosed.splits f).eq_prod_roots
      rwa [hT, Multiset.map_cons, Multiset.prod_cons] at this
    have hgv : ∀ z, ‖g.eval z‖ = (T.map fun ζ => ‖z - ζ‖).prod := fun z => by
      rw [hg, eval_multiset_prod, Multiset.map_map, norm_multiset_prod]; simp
    have hder : aeval γ (derivative G) = f.leadingCoeff * g.eval γ := by
      have h1 : aeval γ (derivative G) = (derivative f).eval γ := by
        rw [hf, derivative_map, eval_map, aeval_def]; rfl
      rw [h1]; nth_rw 1 [hfac]; simp
    have hval : ‖(ξ : ℂ) - γ‖ * (‖f.leadingCoeff‖ * ‖g.eval (ξ : ℂ)‖) = |aeval ξ G| := by
      have h1 : aeval (ξ : ℂ) G = f.leadingCoeff * ((ξ - γ) * g.eval (ξ : ℂ)) := by
        rw [heval]; nth_rw 1 [hfac]; simp
      have h2 := congrArg norm h1
      rw [Split.aeval_ofReal, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul] at h2
      rw [h2]; ring
    have hg2 : ‖g.eval γ‖ ≤ 2 ^ n * ‖g.eval (ξ : ℂ)‖ := by
      rw [hgv, hgv]
      have : (T.map fun ζ => ‖γ - ζ‖).prod ≤ (T.map fun ζ => 2 * ‖(ξ : ℂ) - ζ‖).prod := by
        refine Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _) fun ζ hζ => ?_
        have h1 := hmin ζ (by rw [hT]; simp [hζ])
        calc ‖γ - ζ‖ = ‖((ξ : ℂ) - ζ) - (ξ - γ)‖ := by congr 1; ring
          _ ≤ ‖(ξ : ℂ) - ζ‖ + ‖(ξ : ℂ) - γ‖ := norm_sub_le _ _
          _ ≤ _ := by linarith
      rwa [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hTc] at this
    have h1 := derivative_root_ge hG hd hγ
    have h2 : |ξ - γ.re| ≤ ‖(ξ : ℂ) - γ‖ := by
      simpa using Complex.abs_re_le_norm ((ξ : ℂ) - γ)
    calc |ξ - γ.re| ≤ ‖(ξ : ℂ) - γ‖ * 1 := by rw [mul_one]; exact h2
      _ ≤ ‖(ξ : ℂ) - γ‖ * ((‖f.leadingCoeff‖ * (2 ^ n * ‖g.eval (ξ : ℂ)‖)) *
            ((n + 1) ^ 2 * (n + 2) * (height G : ℝ) ^ 2) ^ n) := by
          gcongr
          refine h1.trans ?_
          rw [hder, norm_mul]; gcongr
      _ = |aeval ξ G| * ((2 * ((n + 1) ^ 2 * (n + 2))) ^ n * (height G : ℝ) ^ (2 * n)) := by
          rw [← hval, mul_pow _ ((height G : ℝ) ^ 2), mul_pow 2 _ n, pow_mul]; ring
      _ ≤ (height G : ℝ) ^ (-V) * ((2 * ((n + 1) ^ 2 * (n + 2))) ^ n *
            (height G : ℝ) ^ (2 * (n + 1))) := by gcongr; omega
      _ = _ := by
          rw [Real.rpow_add hH0]
          have : (height G : ℝ) ^ (2 * ((n.succ : ℕ) : ℝ)) = (height G : ℝ) ^ (2 * (n + 1)) := by
            rw [← Real.rpow_natCast]; congr 1; push_cast; ring
          rw [this]; ring
  · push Not at hB
    obtain ⟨γ, h1, h2⟩ := hB
    refine ⟨(γ : ℂ), (mem_roots hf0).2 ?_, ?_⟩
    · rw [IsRoot, ← heval, Split.aeval_ofReal, h1, Complex.ofReal_zero]
    · rw [Complex.ofReal_re]
      calc _ ≤ (height G : ℝ) ^ (-V - 1) := h2.le
        _ ≤ (height G : ℝ) ^ (-V + 2 * ((n.succ : ℕ) : ℝ)) := by
            refine Real.rpow_le_rpow_of_exponent_le hH ?_
            have : (0 : ℝ) ≤ (n.succ : ℕ) := by positivity
            linarith
        _ ≤ _ := le_mul_of_one_le_left (by positivity) hC

end

end CantorMahlerKoksma

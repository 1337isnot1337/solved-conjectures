import Conjectures.UnavoidableEquationsJSets.Basic
import Conjectures.UnavoidableEquationsJSets.Build
import Conjectures.UnavoidableEquationsJSets.Coloring
import Conjectures.UnavoidableEquationsJSets.Variety

/-!
# Avoiding an equation

Sections 5 to 7 of `PROOF.md`. If `R` vanishes on no polynomial curve of degree at most `d`, some
solution-free set of positive integers belongs to an additive idempotent ultrafilter all of whose
members satisfy `U(d)`.
-/

open Finset Filter
open scoped Pointwise

namespace UnavoidableEquationsJSets

open JSetsPrescribedDifferences

variable {s : ℕ} {R : MvPolynomial (Fin s) ℤ} {d : ℕ∞}

theorem dvd_eval_sub {σ : Type*} (g : MvPolynomial σ ℤ) {M : ℕ} {x y : σ → ℤ}
    (h : ∀ i, (M : ℤ) ∣ x i - y i) :
    (M : ℤ) ∣ MvPolynomial.eval x g - MvPolynomial.eval y g := by
  have key : ∀ x : σ → ℤ, ((MvPolynomial.eval x g : ℤ) : ZMod M) =
      MvPolynomial.eval₂ (Int.castRingHom (ZMod M)) (fun i => (x i : ZMod M)) g := by
    intro x
    rw [← eq_intCast (Int.castRingHom (ZMod M)), MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.hom_eval₂]
    congr 1
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, key, key, sub_eq_zero]
  congr 1
  funext i
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (h i)
  rwa [Int.cast_sub, sub_eq_zero] at this

theorem Adm.mono {P Q : Set ℤ} (h : Adm R P) (hQ : Q ⊆ P) : Adm R Q :=
  fun x₀ h0 x hx => h x₀ (hQ h0) x fun i => hQ (hx i)

/-- Admissibility is invariant under translations. -/
theorem Adm.shift {P Q : Set ℤ} (h : Adm R P) (t : ℤ) (hQ : ∀ x ∈ Q, x - t ∈ P) : Adm R Q := by
  intro x₀ h0 x hx hrel i
  have := h (x₀ - t) (hQ _ h0) (fun i => x i - t) (fun i => hQ _ (hx i))
    (by simpa [Rel] using hrel) i
  omega

/-- The modulus: on each nonzero direction with entries `-1, 0, 1` some value of `R` is
nonzero and smaller than `M` in absolute value. -/
def GoodModulus (R : MvPolynomial (Fin s) ℤ) (M : ℕ) : Prop :=
  0 < M ∧ ∀ e : Fin s → ℤ, (∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1) → (∃ i, e i ≠ 0) →
    ∃ t : ℤ, MvPolynomial.eval (t • e) R ≠ 0 ∧ (MvPolynomial.eval (t • e) R).natAbs < M

theorem exists_goodModulus (hd : 1 ≤ d) (hR : ¬ Curve R d) : ∃ M, GoodModulus R M := by
  classical
  have key : ∀ e : Fin s → ℤ, (∃ i, e i ≠ 0) → ∃ t : ℤ, MvPolynomial.eval (t • e) R ≠ 0 := by
    intro e ⟨i, hi⟩
    by_contra hcon
    push Not at hcon
    refine hR ⟨fun i => Polynomial.C (e i : ℚ) * Polynomial.X, ⟨i, ?_⟩, fun i => ⟨by simp, ?_⟩, ?_⟩
    · simpa using hi
    · refine le_trans (Nat.cast_le.2 ((Polynomial.natDegree_C_mul_le _ _).trans
        Polynomial.natDegree_X_le)) (by simpa using hd)
    · refine Polynomial.eq_zero_of_infinite_isRoot _ <|
        (Set.infinite_range_of_injective (Int.cast_injective (α := ℚ))).mono ?_
      rintro _ ⟨n, rfl⟩
      have h1 := cast_mvEval R (n • e)
      rw [hcon n, Int.cast_zero, MvPolynomial.aeval_def] at h1
      simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def]
      rw [MvPolynomial.aeval_def, ← Polynomial.coe_evalRingHom, MvPolynomial.hom_eval₂, h1]
      congr 1
      · exact RingHom.ext_int _ _
      · funext i
        simp [mul_comm]
  choose! t ht using key
  let E : Finset (Fin s → ℤ) := Fintype.piFinset fun _ => {-1, 0, 1}
  refine ⟨1 + ∑ e ∈ E, (MvPolynomial.eval (t e • e) R).natAbs, by omega, fun e he he' =>
    ⟨t e, ht e he', ?_⟩⟩
  have : (MvPolynomial.eval (t e • e) R).natAbs ≤
      ∑ e ∈ E, (MvPolynomial.eval (t e • e) R).natAbs :=
    single_le_sum (f := fun e => (MvPolynomial.eval (t e • e) R).natAbs)
      (fun _ _ => Nat.zero_le _) (Fintype.mem_piFinset.2 fun i => by simpa using he i)
  omega

/-- The finite nonempty admissible sets that lie in one residue class modulo `M`. -/
def admClass (R : MvPolynomial (Fin s) ℤ) (M : ℕ) : Set (Finset ℤ) :=
  {P | P.Nonempty ∧ Adm R P ∧ ∀ a ∈ P, ∀ b ∈ P, (M : ℤ) ∣ a - b}

/-- A distant translate of an admissible set can be adjoined to an admissible set. -/
theorem eventually_adm_union {M : ℕ} (hM : GoodModulus R M) {U V : Finset ℤ}
    (hU : Adm R U) (hV : Adm R V)
    (hUV : ∀ a ∈ U ∪ V, ∀ b ∈ U ∪ V, (M : ℤ) ∣ a - b) :
    ∀ᶠ t : ℕ in atTop, Adm R (U ∪ V.image (((M * t : ℕ) : ℤ) + ·) : Finset ℤ) := by
  classical
  let E : Finset (ℤ × ℤ) := U.image (fun y => (0, y)) ∪ V.image fun y => (1, y)
  let pos : ℕ → ℤ × ℤ → ℤ := fun t q => (M * t : ℕ) * q.1 + q.2
  have hE : ∀ q ∈ E, (q.1 = 0 ∧ q.2 ∈ U) ∨ (q.1 = 1 ∧ q.2 ∈ V) := by
    intro q hq
    rcases mem_union.1 hq with hq | hq
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hq
      exact Or.inl ⟨rfl, hy⟩
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hq
      exact Or.inr ⟨rfl, hy⟩
  have hE2 : ∀ q ∈ E, q.2 ∈ U ∪ V := fun q hq => (hE q hq).elim
    (fun h => mem_union_left _ h.2) fun h => mem_union_right _ h.2
  have key : ∀ (q₀ : E) (q : Fin s → E), ∀ᶠ t : ℕ in atTop,
      Rel R (pos t q₀) (fun i => pos t (q i)) → ∀ i, pos t (q i) = pos t q₀ := by
    intro q₀ q
    by_cases hall : ∀ i, (q i).1.1 = q₀.1.1
    · refine Eventually.of_forall fun t hrel => ?_
      have hrel' : Rel R q₀.1.2 fun i => (q i).1.2 := by
        have : (fun i => pos t (q i) - pos t q₀) = fun i => (q i).1.2 - q₀.1.2 := by
          funext i
          simp only [pos, hall i]
          ring
        rwa [Rel, this] at hrel
      have h1 : ∀ i, (q i).1.2 = q₀.1.2 := by
        rcases hE q₀ q₀.2 with h | h
        · exact hU _ h.2 _ (fun i => ((hE _ (q i).2).resolve_right
            fun h' => by have := hall i; omega).2) hrel'
        · exact hV _ h.2 _ (fun i => ((hE _ (q i).2).resolve_left
            fun h' => by have := hall i; omega).2) hrel'
      intro i
      simp only [pos, hall i, h1 i]
    · push Not at hall
      let e : Fin s → ℤ := fun i => (q i).1.1 - q₀.1.1
      let w : Fin s → ℤ := fun i => (q i).1.2 - q₀.1.2
      obtain ⟨t₀, h1, h2⟩ := hM.2 e (fun i => by
        rcases hE _ (q i).2 with h | h <;> rcases hE _ q₀.2 with h' | h' <;>
          simp [e, h.1, h'.1]) (by
        obtain ⟨i, hi⟩ := hall
        exact ⟨i, sub_ne_zero.2 hi⟩)
      obtain ⟨f, hf⟩ := PolynomialJSets.exists_line w e R
      have hf0 : f ≠ 0 := by
        rintro rfl
        have h3 := hf t₀
        rw [Polynomial.eval_zero] at h3
        have h4 := dvd_eval_sub R (M := M) (x := t₀ • e) (y := w + t₀ • e) fun i => by
          simp only [Pi.add_apply, sub_add_cancel_right, dvd_neg]
          exact hUV _ (hE2 _ (q i).2) _ (hE2 _ q₀.2)
        rw [← h3, sub_zero] at h4
        exact h1 (Int.natAbs_eq_zero.1 (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd.1 h4) h2))
      have hfin : {t : ℕ | f.eval ((M * t : ℕ) : ℤ) = 0}.Finite := by
        have hinj : Function.Injective fun t : ℕ => ((M * t : ℕ) : ℤ) := fun a b hab =>
          Nat.eq_of_mul_eq_mul_left hM.1 (Int.ofNat.inj hab)
        refine ((f.roots.toFinset.finite_toSet).preimage hinj.injOn).subset fun t ht => ?_
        simpa [hf0] using ht
      have := hfin.compl_mem_cofinite
      rw [Nat.cofinite_eq_atTop] at this
      filter_upwards [this] with t ht hrel
      refine absurd ?_ ht
      simp only [Set.mem_ofPred_eq]
      rw [hf, ← hrel]
      congr 2
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pos, w, e]
      ring
  have h3 : ∀ᶠ t : ℕ in atTop, ∀ (q₀ : E) (q : Fin s → E),
      Rel R (pos t q₀) (fun i => pos t (q i)) → ∀ i, pos t (q i) = pos t q₀ :=
    eventually_all.2 fun q₀ => eventually_all.2 fun q => key q₀ q
  filter_upwards [h3] with t ht
  have hpos : ∀ x ∈ ((U ∪ V.image (((M * t : ℕ) : ℤ) + ·) : Finset ℤ) : Set ℤ),
      ∃ q : E, pos t q = x := by
    intro x hx
    rcases mem_union.1 (mem_coe.1 hx) with hx | hx
    · exact ⟨⟨(0, x), mem_union_left _ (mem_image_of_mem _ hx)⟩, by simp [pos]⟩
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      exact ⟨⟨(1, y), mem_union_right _ (mem_image_of_mem _ hy)⟩, by simp [pos]⟩
  intro x₀ hx₀ x hx hrel
  obtain ⟨q₀, rfl⟩ := hpos x₀ hx₀
  choose q hq using fun i => hpos (x i) (hx i)
  obtain rfl : (fun i => pos t (q i)) = x := funext hq
  exact ht q₀ q hrel

theorem farClass_admClass {M : ℕ} (hM : GoodModulus R M) : FarClass (admClass R M) where
  nonempty := ⟨{0}, singleton_nonempty 0, fun x₀ h0 x hx _ i => by
    have h1 := hx i
    simp only [coe_singleton, Set.mem_singleton_iff] at h0 h1
    rw [h0, h1], by simp⟩
  ne P hP := hP.1
  shift := by
    rintro P ⟨hP, hA, hd⟩ t
    refine ⟨hP.image _, hA.shift t fun x hx => ?_, fun a ha b hb => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 (mem_coe.1 hx)
      simpa using hy
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 ha
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hb
      simpa using hd y hy z hz
  sub := fun P ⟨_, hA, hd⟩ Q hQ hQ' => ⟨hQ', hA.mono (coe_subset.2 hQ),
    fun a ha b hb => hd a (hQ ha) b (hQ hb)⟩
  join := by
    rintro U ⟨hU, hUA, hUd⟩ V ⟨⟨v₀, hv₀⟩, hVA, hVd⟩ N
    obtain ⟨u₀, hu₀⟩ := hU
    have hM0 : (0 : ℤ) < M := by exact_mod_cast hM.1
    obtain ⟨c, hc⟩ : ∃ c : ℕ, (M : ℤ) ∣ c + v₀ - u₀ := by
      refine ⟨((u₀ - v₀) % M).toNat, ?_⟩
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hM0.ne')]
      have := Int.dvd_sub_self_of_emod_eq (a := u₀ - v₀) (b := M) rfl
      have h2 : (u₀ - v₀) % M + v₀ - u₀ = (u₀ - v₀) % M - (u₀ - v₀) := by ring
      rw [h2]
      exact this
    let V' := V.image ((c : ℤ) + ·)
    have hall : ∀ a ∈ U ∪ V', (M : ℤ) ∣ a - u₀ := by
      intro a ha
      rcases mem_union.1 ha with ha | ha
      · exact hUd a ha u₀ hu₀
      · obtain ⟨v, hv, rfl⟩ := mem_image.1 ha
        have := dvd_add hc (hVd v hv v₀ hv₀)
        rwa [show (c : ℤ) + v₀ - u₀ + (v - v₀) = c + v - u₀ by ring] at this
    have hV' : Adm R V' := hVA.shift c fun x hx => by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 (mem_coe.1 hx)
      simpa using hy
    obtain ⟨t, ht, htN⟩ := ((eventually_adm_union hM hUA hV' fun a ha b hb => by
      have := dvd_sub (hall a ha) (hall b hb)
      rwa [sub_sub_sub_cancel_right] at this).and (eventually_gt_atTop N)).exists
    have himg : V.image (((c + M * t : ℕ) : ℤ) + ·) = V'.image (((M * t : ℕ) : ℤ) + ·) := by
      rw [image_image]
      congr 1
      funext v
      simp only [Function.comp_apply]
      push_cast
      ring
    refine ⟨c + M * t, ?_, ?_⟩
    · have := Nat.le_mul_of_pos_left t hM.1
      omega
    rw [himg]
    refine ⟨⟨u₀, mem_union_left _ hu₀⟩, ht, ?_⟩
    have hall' : ∀ a ∈ U ∪ V'.image (((M * t : ℕ) : ℤ) + ·), (M : ℤ) ∣ a - u₀ := by
      intro a ha
      rcases mem_union.1 ha with ha | ha
      · exact hUd a ha u₀ hu₀
      · obtain ⟨v, hv, rfl⟩ := mem_image.1 ha
        have := dvd_add (Dvd.intro (t : ℤ) rfl : (M : ℤ) ∣ M * t) (hall v (mem_union_right _ hv))
        rwa [show (M : ℤ) * t + (v - u₀) = ((M * t : ℕ) : ℤ) + v - u₀ by push_cast; ring] at this
    intro a ha b hb
    have := dvd_sub (hall' a ha) (hall' b hb)
    rwa [sub_sub_sub_cancel_right] at this

/-! ### Passing all tests in a color class -/

theorem not_isUd_empty : ¬ IsUd d ∅ := fun h => by
  obtain ⟨N, hN⟩ := h 1 {0} one_pos (singleton_nonempty _) (by simp)
  obtain ⟨a, -, H, -, -, h1⟩ := hN fun _ _ => 0
  obtain ⟨b, hb, -⟩ := h1 0 0 (mem_singleton_self _)
  exact hb

theorem IsUd.mono {A B : Set ℕ} (h : IsUd d A) (hAB : A ⊆ B) : IsUd d B := fun k T hk hT hP =>
  (h k T hk hT hP).imp fun _ hN f =>
    let ⟨a, ha, H, hH, hH', h1⟩ := hN f
    ⟨a, ha, H, hH, hH', fun i P hP' => (h1 i P hP').imp fun _ hb => ⟨hAB hb.1, hb.2⟩⟩

theorem IsUd.of_shift (x : ℕ) (C : Set ℕ) (h : IsUd d {y | x + y ∈ C}) : IsUd d C :=
  fun k T hk hT hP => (h k T hk hT hP).imp fun _ hN f =>
    let ⟨a, ha, H, hH, hH', h1⟩ := hN f
    ⟨x + a, by omega, H, hH, hH', fun i P hP' =>
      let ⟨b, hb, h2⟩ := h1 i P hP'
      ⟨x + b, hb, by push_cast; rw [h2]; ring⟩⟩

theorem regular_star_isUd : Regular (Star (IsUd d)) :=
  regular_star IsUd.mono not_isUd_empty IsUd.of_shift

/-- The index sets that select the rows `L` in every block of `N` rows numbered by `H`. -/
theorem sum_blocks {N : ℕ} (H : Finset ℕ) (L : Finset (Fin N)) (f : ℕ → ℤ) :
    ∑ t ∈ (H ×ˢ L).image (fun q => q.1 * N + q.2), f t =
      ∑ l ∈ L, ∑ h ∈ H, f (h * N + l) := by
  rw [sum_image, sum_product_right]
  rintro ⟨t, j⟩ - ⟨t', j'⟩ - h
  have h : t * N + j = t' * N + j' := h
  have hN : 0 < N := j.pos
  have h1 : t = t' := by
    have := congrArg (· / N) h
    simpa [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt j.2,
      Nat.div_eq_of_lt j'.2] using this
  subst h1
  have : (j : ℕ) = j' := by omega
  rw [Fin.ext this]

/-- **Section 6.** A set that contains translates of all patterns `P` with `U + P` in the class
has, in every finite coloring, a cell that satisfies `U(d)`. -/
theorem detects_admClass (hR : ¬ Curve R d) {M : ℕ} (hM : 0 < M) :
    Detects (Star (IsUd d)) (admClass R M) := by
  classical
  rintro U ⟨hU, hUA, hUd⟩ B hB r c
  by_contra hcon
  simp only [IsUd, not_exists, not_forall] at hcon
  choose k T hk hT hP hfail using hcon
  have : Nonempty (Fin r) := ⟨c 0⟩
  let T' : Finset (Polynomial ℤ) := univ.biUnion T
  have hT' : ∀ i, ∀ P ∈ T i, P ∈ T' := fun i P hP => mem_biUnion.2 ⟨i, mem_univ _, hP⟩
  have hT'P : ∀ P ∈ T', P.eval 0 = 0 ∧ (P.natDegree : ℕ∞) ≤ d := fun P hP' => by
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 hP'
    exact hP i P hi
  let e := T'.sup Polynomial.natDegree
  have he : (e : ℕ∞) ≤ d := by
    obtain ⟨P, hP'⟩ := hT (Classical.arbitrary _)
    obtain ⟨Q, hQ, h1⟩ := exists_mem_eq_sup T' ⟨P, hT' _ P hP'⟩ Polynomial.natDegree
    simp only [e, h1]
    exact (hT'P Q hQ).2
  obtain ⟨N, G, hG, hGP, hcol⟩ := exists_family_for_colorings (ι := Σ i : Fin r, Fin (k i))
    (κ := Fin r) T' e fun P hP' => ⟨(hT'P P hP').1, le_sup (f := Polynomial.natDegree) hP'⟩
  obtain ⟨m, hm⟩ := exists_admissible_sum hR hM U hUA G fun g hg =>
    ⟨(hGP g hg).1, le_trans (Nat.cast_le.2 (hGP g hg).2) he⟩
  choose f hf using fun i => hfail i (m * N)
  obtain ⟨H, hHm, hH, hdiv, hadm⟩ := hm fun h q => f q.2.1 q.2.2 (h * N + q.1)
  set Y := ∑ h ∈ H, fun q : Fin N × (Σ i : Fin r, Fin (k i)) => f q.2.1 q.2.2 (h * N + q.1)
    with hY
  let val : MvPolynomial (Fin N × (Σ i : Fin r, Fin (k i))) ℤ → ℤ := fun g => MvPolynomial.eval Y g
  obtain ⟨g₁, hg₁, hmin⟩ := exists_min_image G val hG
  have hval : ∀ g ∈ G, (M : ℤ) ∣ val g := fun g hg => by
    have := dvd_eval_sub g (M := M) (x := Y) (y := 0) fun i => by simpa using hdiv i
    rwa [(hGP g hg).1, sub_zero] at this
  let q : MvPolynomial (Fin N × (Σ i : Fin r, Fin (k i))) ℤ → ℕ := fun g => (val g - val g₁).toNat
  have hq : ∀ g ∈ G, (q g : ℤ) = val g - val g₁ := fun g hg => by
    have := hmin g hg
    simp only [q]
    omega
  obtain ⟨T₀, hT₀, hTB⟩ := hB (G.image q) (hG.image _) (by
    have hmem : ∀ x ∈ U + toInt (G.image q), ∃ u ∈ U, ∃ g ∈ G, x = u + (val g - val g₁) := by
      intro x hx
      obtain ⟨u, hu, y, hy, rfl⟩ := mem_add.1 hx
      obtain ⟨n, hn, rfl⟩ := mem_image.1 hy
      obtain ⟨g, hg, rfl⟩ := mem_image.1 hn
      exact ⟨u, hu, g, hg, by rw [hq g hg]⟩
    refine ⟨hU.add ((hG.image _).image _), hadm.shift (-val g₁) fun x hx => ?_, fun a ha b hb => ?_⟩
    · obtain ⟨u, hu, g, hg, rfl⟩ := hmem x hx
      exact ⟨u, hu, g, hg, by simp only [val]; ring⟩
    · obtain ⟨u, hu, g, hg, rfl⟩ := hmem a ha
      obtain ⟨u', hu', g', hg', rfl⟩ := hmem b hb
      have := dvd_add (hUd u hu u' hu') (dvd_sub (hval g hg) (hval g' hg'))
      rwa [show u - u' + (val g - val g') =
        u + (val g - val g₁) - (u' + (val g' - val g₁)) by ring] at this)
  obtain ⟨g, hg, L, hL, hmono⟩ := hcol fun g => c (T₀ + q g)
  set i := c (T₀ + q g) with hi
  refine hf i (T₀ + q g) ⟨by omega, (H ×ˢ L).image fun q => q.1 * N + q.2, ?_,
    (hH.product hL).image _, fun j P hP' => ?_⟩
  · intro t ht
    obtain ⟨⟨h, l⟩, hq, rfl⟩ := mem_image.1 ht
    have h1 := mem_range.1 (hHm (mem_product.1 hq).1)
    have h2 := l.2
    have h3 : (h + 1) * N ≤ m * N := Nat.mul_le_mul_right N h1
    simp only [mem_range]
    rw [Nat.add_mul] at h3
    omega
  · obtain ⟨h1, h2⟩ := hmono P (hT' i P hP') ⟨i, j⟩
    refine ⟨_, ⟨hTB _ (mem_image_of_mem _ h1), h2⟩, ?_⟩
    have h3 : val (g + Polynomial.aeval (∑ l ∈ L, MvPolynomial.X (l, ⟨i, j⟩)) P) =
        val g + P.eval (∑ l ∈ L, Y (l, ⟨i, j⟩)) := by
      simp only [val, map_add]
      congr 1
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval, RingHom.ext_int (R := ℤ)
        ((MvPolynomial.eval Y).comp (algebraMap ℤ _)) (RingHom.id ℤ)]
      simp
    have h4 : ∑ t ∈ (H ×ˢ L).image (fun q => q.1 * N + q.2), f i j t =
        ∑ l ∈ L, Y (l, ⟨i, j⟩) := by
      rw [sum_blocks]
      simp [hY]
    rw [h4, Nat.cast_add, Nat.cast_add, hq _ h1, hq g hg, h3]
    ring

/-- **Necessity.** If `R` vanishes on no polynomial curve of degree at most `d`, there is a
solution-free set of positive integers in an additive idempotent ultrafilter all of whose members
satisfy `U(d)`. -/
theorem exists_avoiding (hd : 1 ≤ d) (hR : ¬ Curve R d) :
    ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧ ¬ Solves R A ∧ Essential (IsUd d) A := by
  classical
  obtain ⟨M, hM⟩ := exists_goodModulus hd hR
  obtain ⟨A, hA, hess, hfin⟩ := (farClass_admClass hM).exists_essential regular_star_isUd
    (detects_admClass hR hM.1)
  refine ⟨A, hA, ?_, essential_imp (fun B hB => hB.self IsUd.mono) hess⟩
  rintro ⟨x₀, h0, x, hx, ⟨i, hi⟩, hrel⟩
  refine hi (Int.ofNat.inj ((hfin (insert x₀ (univ.image x)) ?_).2.1 x₀ ?_ (fun i => x i)
    (fun i => ?_) hrel i))
  · intro a ha
    rcases mem_insert.1 (mem_coe.1 ha) with rfl | ha
    · exact h0
    · obtain ⟨j, -, rfl⟩ := mem_image.1 ha
      exact hx j
  · exact mem_coe.2 (mem_insert_of_mem (mem_toInt.2 (mem_insert_self _ _)))
  · exact mem_coe.2 (mem_insert_of_mem (mem_toInt.2
      (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))))

end UnavoidableEquationsJSets

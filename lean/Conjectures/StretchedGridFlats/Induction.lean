import Conjectures.StretchedGridFlats.Step

/-!
# The families of affine functions

`covered` is Proposition 4 of the written proof over an arbitrary ordered field, with explicit
margins. The induction is on the dimension; `covered_near` and `covered_far` are the two cases of
the induction step.
-/

namespace StretchedGridFlats

open Finset Module

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The map that forgets the last coefficient. -/
def res (K : Type*) [Field K] (d : ℕ) : (Fin (d + 1) → K) →ₗ[K] (Fin d → K) :=
  LinearMap.funLeft K K Fin.castSucc

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] lemma res_apply (d : ℕ) (v : Fin (d + 1) → K) (i : Fin d) : res K d v i = v i.castSucc :=
  rfl

lemma abs_mul_le_one {a b : K} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans (one_mul 1).le

/-- The linear map with given last coefficient. -/
def ext {d : ℕ} {E : Type*} [AddCommGroup E] [Module K E] (f : Fin d → E →ₗ[K] K)
    (g : E →ₗ[K] K) : E →ₗ[K] (Fin (d + 1) → K) :=
  LinearMap.pi (Fin.snoc f g : Fin (d + 1) → E →ₗ[K] K)

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] lemma ext_castSucc {d : ℕ} {E : Type*} [AddCommGroup E] [Module K E]
    (f : Fin d → E →ₗ[K] K) (g : E →ₗ[K] K) (v : E) (i : Fin d) :
    ext f g v i.castSucc = f i v := by
  simp [ext]

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] lemma ext_last {d : ℕ} {E : Type*} [AddCommGroup E] [Module K E]
    (f : Fin d → E →ₗ[K] K) (g : E →ₗ[K] K) (v : E) : ext f g v (Fin.last d) = g v := by
  simp [ext]

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma finrank_map_res {d : ℕ} (W : Submodule K (Fin (d + 1) → K))
    (h : ∀ u ∈ W, res K d u = 0 → u = 0) : finrank K (W.map (res K d)) = finrank K W := by
  have hinj : Function.Injective ((res K d).domRestrict W) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨u, hu⟩ hu0
    exact Subtype.ext (h u hu hu0)
  have h2 : LinearMap.range ((res K d).domRestrict W) = W.map (res K d) := by
    rw [LinearMap.domRestrict, LinearMap.range_comp, Submodule.range_subtype]
  rw [← h2]
  exact LinearMap.finrank_range_of_inj hinj

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma eq_zero_of_res {d : ℕ} {u : Fin (d + 1) → K} (h : res K d u = 0) (h' : u (Fin.last d) = 0) :
    u = 0 := by
  funext i
  refine Fin.lastCases h' (fun i => ?_) i
  exact congrFun h i

/-- The first case: no member of `W` with last coefficient `1` has other coefficients that are all
infinitely small with respect to `O (d + 1)`. -/
theorem covered_near {O : ℕ → Subring K} {X : ℕ → Set K} {d : ℕ} (hd : 1 ≤ d)
    (hG : Good O X (d + 1)) {s : ℕ} (W : Submodule K (Fin (d + 1 + 1) → K))
    (hW : finrank K W = s + 1)
    (ih : ∀ r (V : Submodule K (Fin (d + 1) → K)), finrank K V = r → Covered O X d V r)
    (hcase : ¬ ∃ w ∈ W, w (Fin.last _) = 1 ∧
      ∀ z ∈ O (d + 1), ∀ i : Fin (d + 1), z * |w i.castSucc| ≤ 1) :
    Covered O X (d + 1) W (s + 1) := by
  have hker : ∀ u ∈ W, res K (d + 1) u = 0 → u = 0 := by
    intro u hu h0
    refine eq_zero_of_res h0 ?_
    by_contra hl
    refine hcase ⟨(u (Fin.last _))⁻¹ • u, W.smul_mem _ hu, by simp [hl], fun z _ i => ?_⟩
    have : u i.castSucc = 0 := congrFun h0 i
    simp [this]
  have hV := finrank_map_res W hker
  rw [hW] at hV
  set V := W.map (res K (d + 1)) with hVdef
  obtain ⟨I, β, hβ, hI, hb, hv⟩ := exists_basis (s + 1) V hV
  choose μ hμW hμ using fun i => Submodule.mem_map.1 (hβ i)
  set b : Fin (s + 1) → K := fun i => μ i (Fin.last _) with hbdef
  set l : (Fin (d + 1) → K) →ₗ[K] K := ∑ i, b i • LinearMap.proj (I i) with hl
  have hlv : ∀ v, l v = ∑ i, v (I i) * b i := fun v => by
    simp [hl, mul_comm]
  set φ : (Fin (d + 1) → K) →ₗ[K] (Fin (d + 1 + 1) → K) :=
    ext (fun i => LinearMap.proj i) l with hφ
  have hφ1 : ∀ v, ∀ i : Fin (d + 1), φ v i.castSucc = v i := fun v i => by simp [hφ]
  have hφ2 : ∀ v, φ v (Fin.last _) = l v := fun v => by simp [hφ]
  have hφres : ∀ u ∈ W, φ (res K (d + 1) u) = u := by
    intro u hu
    set u' := ∑ i, res K (d + 1) u (I i) • μ i with hu'
    have h1 : u - u' = 0 := by
      refine hker _ (W.sub_mem hu (W.sum_mem fun i _ => W.smul_mem _ (hμW i))) ?_
      rw [map_sub, hu', map_sum, sub_eq_zero]
      simp only [map_smul, hμ]
      exact hv _ (Submodule.mem_map_of_mem hu)
    funext i
    refine Fin.lastCases ?_ (fun i => by rw [hφ1, res_apply]) i
    rw [hφ2, hlv]
    conv_rhs => rw [sub_eq_zero.1 h1, hu']
    simp [hbdef]
  have hs0 : (0 : K) ≤ ((s + 1 : ℕ) : K) := by positivity
  have hs1 : (1 : K) ≤ ((s + 1 : ℕ) : K) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le s)
  have hbd1 : (1 : K) ≤ bound (s + 1) := by exact_mod_cast one_le_bound (s + 1)
  set C0 : K := bound (s + 1) + (s + 1 : ℕ) with hC0
  have hC0O : ∀ b, C0 ∈ O b := fun b => (O b).add_mem (natCast_mem _ _) (natCast_mem _ _)
  -- the normalised functional
  obtain ⟨σ, t, w, hσ, hσO, hwV, htw, hwb, hlt, ht⟩ : ∃ (σ : K) (t : (Fin (d + 1) → K) →ₗ[K] K)
      (w : Fin (d + 1) → K), 0 ≤ σ ∧ σ ∈ O (d + 1) ∧ w ∈ V ∧ t w = 1 ∧
        Bdd (bound (s + 1) : K) w ∧ (∀ v, l v = σ * t v) ∧
        ∀ v : Fin (d + 1) → K, ∀ R, 0 ≤ R → Bdd R v → |t v| ≤ (s + 1 : ℕ) * R := by
    obtain ⟨m, -, hm⟩ := exists_max_image univ (fun i => |b i|) univ_nonempty
    rcases eq_or_ne (b m) 0 with h0 | h0
    · have hb0 : ∀ i, b i = 0 := fun i => by
        have := hm i (mem_univ _)
        rw [h0, abs_zero] at this
        exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
      refine ⟨0, LinearMap.proj (I 0), β 0, le_rfl, Subring.zero_mem _, hβ 0, by simp [hI], hb 0,
        fun v => by simp [hlv, hb0], fun v R hR hvR => ?_⟩
      exact (hvR (I 0)).trans (le_mul_of_one_le_left hR hs1)
    · have hp : 0 < |b m| := abs_pos.2 h0
      refine ⟨|b m|, |b m|⁻¹ • l, (|b m| * (b m)⁻¹) • β m, hp.le, ?_, V.smul_mem _ (hβ m), ?_, ?_,
        fun v => ?_, fun v R hR hvR => ?_⟩
      · by_contra hcon
        refine hcase ⟨(b m)⁻¹ • μ m, W.smul_mem _ (hμW m), inv_mul_cancel₀ h0, fun z hz i => ?_⟩
        by_contra hz1
        refine hcon (hG.conv _ le_rfl _ (|z| * bound (s + 1)) hp.le ?_
          ((O (d + 1)).mul_mem ?_ (natCast_mem _ _)))
        · have h1 : |μ m i.castSucc| ≤ bound (s + 1) := by
            have := hb m i
            rwa [← hμ m, res_apply] at this
          have h2 : z * |((b m)⁻¹ • μ m) i.castSucc| = |b m|⁻¹ * (z * |μ m i.castSucc|) := by
            rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv]; ring
          rw [h2, not_le, lt_inv_mul_iff₀ hp, mul_one] at hz1
          exact hz1.le.trans (mul_le_mul (le_abs_self z) h1 (abs_nonneg _) (abs_nonneg _))
        · rcases abs_choice z with h | h <;> rw [h]
          · exact hz
          · exact (O (d + 1)).neg_mem hz
      · have : l (β m) = b m := by rw [hlv]; simp [hI]
        rw [LinearMap.smul_apply, map_smul, this, smul_eq_mul, smul_eq_mul]
        field_simp
      · have := (hb m).smul (c := |b m| * (b m)⁻¹) (C := 1) (by
          rw [abs_mul, abs_abs, abs_inv, mul_inv_cancel₀ hp.ne'])
        rwa [one_mul] at this
      · rw [LinearMap.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hp.ne']
      · rw [LinearMap.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_abs, inv_mul_le_iff₀ hp, hlv]
        have := abs_sum_mul_le univ (fun i => v (I i)) b hR (fun i _ => hvR _)
          (fun i hi => hm i hi)
        rw [card_univ, Fintype.card_fin] at this
        linarith
  refine step hd hG (V := V) (t := t) (w := w) (φ := φ) (σ := σ) (C0 := C0) (A0 := 0)
    (B' := 1 + σ * (s + 1 : ℕ)) hwV htw hσ (hC0O d) (by linarith) (O d).zero_mem le_rfl
    ((O (d + 1)).add_mem (O (d + 1)).one_mem ((O (d + 1)).mul_mem hσO (natCast_mem _ _)))
    (by positivity) (hwb.mono (by linarith)) (fun v _ R hR hvR => (ht v R hR hvR).trans
      (mul_le_mul_of_nonneg_right (by linarith) hR)) ?_ (fun v _ => by rw [hφ2, hlt]) ?_ ?_
    (Or.inl fun v _ => hφ1 v) (ih _ V hV) (ih _ _ ?_)
  · intro v hvV
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.1 hvV
    rw [hφres u hu]
    exact hu
  · intro u hu hu1
    exact ⟨res K (d + 1) u, Submodule.mem_map_of_mem hu,
      fun i => (hu1 _).trans (by linarith), hφres u hu⟩
  · intro v _ R hR hvR i
    have h0 : 0 ≤ σ * (s + 1 : ℕ) * R := by positivity
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [hφ2, hlt, abs_mul, abs_of_nonneg hσ]
      have := mul_le_mul_of_nonneg_left (ht v R hR hvR) hσ
      linarith
    · rw [hφ1]
      have := hvR i
      linarith
  · have := finrank_inf_ker V t hwV htw
    omega

/-- The second case: some member `w` of `W` has last coefficient `1`, and its other coefficients are
infinitely small with respect to `O (d + 1)`. -/
theorem covered_far {O : ℕ → Subring K} {X : ℕ → Set K} {d : ℕ} (hd : 1 ≤ d)
    (hG : Good O X (d + 1)) {s : ℕ} (hs : s ≤ d) (W : Submodule K (Fin (d + 1 + 1) → K))
    (hW : finrank K W = s + 1)
    (ih : ∀ r (V : Submodule K (Fin (d + 1) → K)), finrank K V = r → Covered O X d V r)
    {w : Fin (d + 1 + 1) → K} (hw : w ∈ W) (hw1 : w (Fin.last _) = 1)
    (hws : ∀ z ∈ O (d + 1), ∀ i : Fin (d + 1), z * |w i.castSucc| ≤ 1) :
    Covered O X (d + 1) W (s + 1) := by
  classical
  -- an element `T` of `O (d + 1)` above `O d`
  obtain ⟨T, hTO, hT⟩ : ∃ T ∈ O (d + 1), ∀ z ∈ O d, z < T := by
    obtain ⟨T, hTO, hT⟩ := IsConcreteLE.exists_of_lt (hG.lt d (Nat.lt_succ_self d))
    refine ⟨|T|, ?_, fun z hz => ?_⟩
    · rcases abs_choice T with h | h <;> rw [h]
      · exact hTO
      · exact (O (d + 1)).neg_mem hTO
    · by_contra hcon
      have h1 := hG.conv d (Nat.le_succ d) |T| z (abs_nonneg _) (not_lt.1 hcon) hz
      rcases abs_choice T with h | h
      · exact hT (h ▸ h1)
      · rw [h] at h1
        exact hT (by simpa using (O d).neg_mem h1)
  have hT1 : 1 < T := hT 1 (O d).one_mem
  have hT0 : 0 < T := by linarith
  obtain ⟨L, hLO, hL1, hL⟩ := (hG.mono (Nat.le_succ d)).exists_bound
  -- the space `U` of members with last coefficient zero
  set la : (Fin (d + 1 + 1) → K) →ₗ[K] K := LinearMap.proj (Fin.last _) with hla
  have hUr := finrank_inf_ker W la hw hw1
  set W0 := W ⊓ LinearMap.ker la with hW0
  have hUmem : ∀ u, u ∈ W0 ↔ u ∈ W ∧ u (Fin.last _) = 0 := fun u => by simp [hW0, hla]
  have hUf := finrank_map_res W0 fun u hu h0 => eq_zero_of_res h0 ((hUmem u).1 hu).2
  set U := W0.map (res K (d + 1)) with hU
  have hUs : finrank K U = s := by omega
  obtain ⟨I, β, hβ, hI, hb, hv⟩ := exists_basis s U hUs
  obtain ⟨i0, hi0⟩ : ∃ i0, ∀ j, I j ≠ i0 := by
    by_contra hcon
    push Not at hcon
    have := Fintype.card_le_of_surjective I hcon
    simp at this
    omega
  set e : Fin (d + 1) → K := Pi.single i0 1 with he
  have hei : e i0 = 1 := by simp [he]
  have heI : ∀ j, e (I j) = 0 := fun j => by simp [he, hi0 j]
  have heb : Bdd 1 e := fun i => by
    rw [he, Pi.single_apply]; split_ifs <;> simp
  set t : (Fin (d + 1) → K) →ₗ[K] K :=
    LinearMap.proj i0 - ∑ j, β j i0 • LinearMap.proj (I j) with ht
  have htv : ∀ v, t v = v i0 - ∑ j, v (I j) * β j i0 := fun v => by
    simp [ht, mul_comm]
  have hte : t e = 1 := by rw [htv]; simp [hei, heI]
  have htU : ∀ u ∈ U, t u = 0 := fun u hu => by
    rw [htv, sub_eq_zero]
    conv_lhs => rw [hv u hu]
    simp
  set V := U ⊔ K ∙ e with hV
  have heV : e ∈ V := Submodule.mem_sup_right (Submodule.mem_span_singleton_self e)
  have hVker : V ⊓ LinearMap.ker t = U := by
    apply le_antisymm
    · rintro v ⟨hv1, hv2⟩
      obtain ⟨u, hu, c, hc, rfl⟩ := Submodule.mem_sup.1 hv1
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hc
      have : c = 0 := by simpa [htU u hu, hte] using hv2
      simpa [this] using hu
    · exact fun u hu => ⟨Submodule.mem_sup_left hu, htU u hu⟩
  have hVf : finrank K V = s + 1 := by
    rw [← finrank_inf_ker V t heV hte, hVker, hUs]
  set φ : (Fin (d + 1) → K) →ₗ[K] (Fin (d + 1 + 1) → K) :=
    ext (fun i => LinearMap.proj i + (T * w i.castSucc - e i) • t) (T • t) with hφ
  have hφ1 : ∀ v, ∀ i : Fin (d + 1),
      φ v i.castSucc = v i + (T * w i.castSucc - e i) * t v := fun v i => by simp [hφ]
  have hφ2 : ∀ v, φ v (Fin.last _) = T * t v := fun v => by simp [hφ]
  have hφv : ∀ u ∈ W0, ∀ c, φ (res K (d + 1) u + c • e) = u + (c * T) • w := by
    intro u hu c
    have h1 : t (res K (d + 1) u + c • e) = c := by
      rw [map_add, htU _ (Submodule.mem_map_of_mem hu), map_smul, hte]; simp
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [hφ2, h1]
      simp [((hUmem u).1 hu).2, hw1, mul_comm]
    · rw [hφ1, h1]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, res_apply]
      ring
  have hbs : (1 : K) ≤ bound s := by exact_mod_cast one_le_bound s
  set C0 : K := 3 + s * bound s with hC0
  have hC0O : ∀ b, C0 ∈ O b := fun b => (O b).add_mem (ofNat_mem _ 3)
    ((O b).mul_mem (natCast_mem _ _) (natCast_mem _ _))
  have hC03 : 3 ≤ C0 := by
    have : (0 : K) ≤ s * bound s := by positivity
    linarith
  have htb : ∀ v : Fin (d + 1) → K, ∀ R, 0 ≤ R → Bdd R v → |t v| ≤ C0 * R := by
    intro v R hR hvR
    rw [htv]
    have h1 := abs_sum_mul_le univ (fun j => v (I j)) (fun j => β j i0) hR (fun i _ => hvR _)
      (fun i _ => hb i i0)
    rw [card_univ, Fintype.card_fin] at h1
    have h2 := abs_sub (v i0) (∑ j, v (I j) * β j i0)
    have h3 := hvR i0
    rw [hC0]
    linarith
  have hwb : ∀ i : Fin (d + 1), |w i.castSucc| ≤ 1 := fun i => by
    simpa using hws 1 (O (d + 1)).one_mem i
  refine step hd hG (V := V) (t := t) (w := e) (φ := φ) (σ := T) (C0 := C0)
    (A0 := (d + 1 : ℕ) * ((1 + C0) * L + C0)) (B' := 1 + C0 * (T + 1))
    heV hte hT0.le (hC0O d) (by linarith) ?_ (by positivity) ?_ (by positivity)
    (heb.mono (by linarith)) (fun v _ => htb v) ?_ (fun v _ => hφ2 v) ?_ ?_
    (Or.inr ⟨fun h => lt_irrefl _ (hT T h), ?_⟩) (ih _ V hVf) (ih _ _ (by rw [hVker, hUs]))
  · exact (O d).mul_mem (natCast_mem _ _) ((O d).add_mem ((O d).mul_mem ((O d).add_mem
      (O d).one_mem (hC0O d)) hLO) (hC0O d))
  · exact Subring.add_mem _ (Subring.one_mem _) (Subring.mul_mem _ (hC0O _)
      (Subring.add_mem _ hTO (Subring.one_mem _)))
  · intro v hvV
    obtain ⟨u', hu', c', hc, rfl⟩ := Submodule.mem_sup.1 hvV
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hc
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.1 hu'
    rw [hφv u hu]
    exact W.add_mem ((hUmem u).1 hu).1 (W.smul_mem _ hw)
  · intro u hu hu1
    set c := u (Fin.last _) with hc
    have hu' : u - c • w ∈ W0 := (hUmem _).2 ⟨W.sub_mem hu (W.smul_mem _ hw), by simp [hw1, hc]⟩
    refine ⟨res K (d + 1) (u - c • w) + (c * T⁻¹) • e, V.add_mem
      (Submodule.mem_sup_left (Submodule.mem_map_of_mem hu')) (V.smul_mem _ heV), fun i => ?_, ?_⟩
    · have h1 := hu1 i.castSucc
      have hc1 : |c| ≤ 1 := hu1 _
      have h2 : |c * w i.castSucc| ≤ 1 := abs_mul_le_one hc1 (hwb i)
      have h3 : |c * T⁻¹ * e i| ≤ 1 := by
        refine abs_mul_le_one (abs_mul_le_one hc1 ?_) (heb i)
        rw [abs_of_pos (inv_pos.2 hT0)]
        exact inv_le_one_of_one_le₀ hT1.le
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, res_apply]
      have h4 := abs_add_le (u i.castSucc - c * w i.castSucc) (c * T⁻¹ * e i)
      have h5 := abs_sub (u i.castSucc) (c * w i.castSucc)
      linarith
    · rw [hφv _ hu', inv_mul_cancel_right₀ hT0.ne']
      simp
  · intro v _ R hR hvR i
    have h1 := htb v R hR hvR
    have h0 : 0 ≤ C0 * R := by positivity
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [hφ2, abs_mul, abs_of_pos hT0]
      have := mul_le_mul_of_nonneg_left h1 hT0.le
      linarith
    · rw [hφ1]
      have h2 : |(T * w i.castSucc - e i) * t v| ≤ (T + 1) * (C0 * R) := by
        rw [abs_mul]
        refine mul_le_mul ?_ h1 (abs_nonneg _) (by positivity)
        refine (abs_sub _ _).trans (add_le_add ?_ (heb i))
        rw [abs_mul, abs_of_pos hT0]
        exact mul_le_of_le_one_right hT0.le (hwb i)
      have h3 := abs_add_le (v i) ((T * w i.castSucc - e i) * t v)
      have h4 := hvR i
      linarith
  · intro p hp v _ R hR hvR
    have hpL := hL p ⟨hp.1, fun b hb => hp.2 b (by omega)⟩
    have h1 := htb v R hR hvR
    have h0 : 0 ≤ C0 * R := by positivity
    have hterm : ∀ i ∈ (univ : Finset (Fin (d + 1))),
        |φ v i.castSucc * p i| ≤ ((1 + C0) * L + C0) * R := by
      intro i _
      obtain ⟨hp1, hp2⟩ := hpL i (by omega)
      have h2 : φ v i.castSucc * p i =
          (v i - e i * t v) * p i + T * p i * w i.castSucc * t v := by rw [hφ1]; ring
      have h3 : |(v i - e i * t v) * p i| ≤ (R + C0 * R) * L := by
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ p i)]
        refine mul_le_mul ?_ hp2 (by linarith) (by positivity)
        refine (abs_sub _ _).trans (add_le_add (hvR i) ?_)
        rw [abs_mul]
        have := mul_le_mul (heb i) h1 (abs_nonneg _) zero_le_one
        linarith
      have h4 : |T * p i * w i.castSucc * t v| ≤ 1 * (C0 * R) := by
        rw [abs_mul]
        refine mul_le_mul ?_ h1 (abs_nonneg _) zero_le_one
        rw [abs_mul, abs_of_nonneg (by have : 0 ≤ p i := by linarith
                                       positivity : 0 ≤ T * p i)]
        refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp2 hT0.le)
          (abs_nonneg _)) (hws (T * L) ((O (d + 1)).mul_mem hTO
            (hG.le (Nat.lt_succ_self d) hLO)) i)
      rw [h2]
      have h5 := abs_add_le ((v i - e i * t v) * p i) (T * p i * w i.castSucc * t v)
      linarith
    have h2 := (abs_sum_le_sum_abs (fun i : Fin (d + 1) => φ v i.castSucc * p i) univ).trans
      (sum_le_card_nsmul _ _ _ hterm)
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc] at h2
    exact h2

omit [IsStrictOrderedRing K] in
/-- The case of a space of dimension zero. -/
lemma covered_zero (O : ℕ → Subring K) (X : ℕ → Set K) (d : ℕ)
    (W : Submodule K (Fin (d + 1) → K)) : Covered O X d W 0 :=
  ⟨Empty, inferInstance, Empty.elim, 1, ∅, by simp [siz], Subring.one_mem _, le_rfl,
    fun j => j.elim, fun j => j.elim, fun _ _ _ _ => Nat.zero_le _, by simp, by simp,
    fun _ _ _ => ⟨fun j => j.elim, by simp [dep]⟩⟩

/-- The case of the whole space. -/
lemma covered_top (O : ℕ → Subring K) (X : ℕ → Set K) {d : ℕ} (hd : 1 ≤ d)
    (W : Submodule K (Fin (d + 1) → K)) (hW : finrank K W = d + 1) : Covered O X d W (d + 1) := by
  classical
  have hdep : dep d (d + 1) = 0 := by simp only [dep]; exact Nat.choose_eq_zero_of_lt (by omega)
  have hsiz : siz d (d + 1) = 1 := by
    simp only [siz]; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  have hWt : W = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hW]; simp)
  have hev : ∀ p, IsPt X d p → ev (-Pi.single 0 1 : Fin (d + 1) → K) p = -1 := fun p hp => by
    rw [ev, Fintype.sum_eq_single 0 (fun i hi => by simp [hi])]
    simp [hp.1]
  refine ⟨Unit, inferInstance, fun _ => -Pi.single 0 1, 1, ∅, by simp [hsiz],
    Subring.one_mem _, le_rfl, fun j => by rw [hWt]; trivial, fun j i => ?_,
    fun _ _ _ _ => by rw [hdep]; exact Nat.zero_le _, by simp, by simp, fun p hp _ => ⟨fun j => ?_,
      ?_⟩⟩
  · change |-(Pi.single 0 1 : Fin (d + 1) → K) i| ≤ 1
    rw [abs_neg, Pi.single_apply]; split_ifs <;> simp
  · rw [hev p hp]; simp
  · rw [hdep]
    simp only [hev p hp]
    simp

/-- Dimension one: a function and its negative. -/
lemma covered_one {O : ℕ → Subring K} {X : ℕ → Set K} (hG : Good O X 1)
    (W : Submodule K (Fin (1 + 1) → K)) (hW : finrank K W = 1) : Covered O X 1 W 1 := by
  classical
  obtain ⟨I, β, hβ, hI, hb, hv⟩ := exists_basis 1 W hW
  set v := β 0 with hvdef
  have hb2 : Bdd 2 v := by simpa [bound] using hb 0
  have hone : v 0 = 1 ∨ v 1 = 1 := by
    have h1 : v (I 0) = 1 := by simp [hvdef, hI]
    generalize I 0 = i at h1
    fin_cases i
    · exact Or.inl h1
    · exact Or.inr h1
  have hev : ∀ p, IsPt X 1 p → ev v p = v 0 + v 1 * p 1 := fun p hp => by
    simp [ev, Fin.sum_univ_two, hp.1]
  have key : ∀ q ∈ X 0, ∀ q' ∈ X 0, |v 0 + v 1 * q| < 1 / 2 → |v 0 + v 1 * q'| < 1 / 2 →
      q / q' ∈ O 0 := by
    intro q hq q' hq' h h'
    have h1 := hG.one_le 0 one_pos q hq
    have h1' := hG.one_le 0 one_pos q' hq'
    refine hG.conv 0 zero_le_one _ 3 (by positivity) ?_ (ofNat_mem _ 3)
    rw [div_le_iff₀ (by linarith)]
    rw [abs_lt] at h h'
    have hb0 := abs_le.1 (hb2 0)
    rcases hone with h0 | h0
    · rw [h0] at h h'
      have h2 : v 1 < 0 := by
        by_contra hcon
        have := mul_nonneg (not_lt.1 hcon) (by linarith : 0 ≤ q)
        linarith
      by_contra hcon
      have h3 := mul_lt_mul_of_neg_left (not_le.1 hcon) h2
      linarith
    · rw [h0] at h h'
      linarith
  obtain ⟨E, hE1, hEX, hE⟩ : ∃ E : Finset (ℕ × K), E.card ≤ 1 ∧
      (∀ e ∈ E, e.1 < 1 ∧ e.2 ∈ X e.1) ∧ ∀ q ∈ X 0, |v 0 + v 1 * q| < 1 / 2 →
        ∃ e ∈ E, e.1 = 0 ∧ Near (O 0) q e.2 := by
    by_cases hex : ∃ q ∈ X 0, |v 0 + v 1 * q| < 1 / 2
    · obtain ⟨q0, hq0, h0⟩ := hex
      exact ⟨{(0, q0)}, by simp, by simp [hq0], fun q hq h =>
        ⟨(0, q0), by simp, rfl, key q hq q0 hq0 h h0, key q0 hq0 q hq h0 h⟩⟩
    · exact ⟨∅, by simp, by simp, fun q hq h => absurd ⟨q, hq, h⟩ hex⟩
  refine ⟨Bool, inferInstance, fun b => if b then v else -v, 2, E, by simp [siz], ofNat_mem _ 2,
    one_le_two, ?_, ?_, ?_, by simpa using hE1, hEX, fun p hp hpE => ?_⟩
  · rintro (_ | _)
    · simpa using hβ 0
    · simpa using hβ 0
  · rintro (_ | _)
    · intro i; simpa using hb2 i
    · simpa using hb2
  · intro l u hu hu1
    have h1 : l u = u (I 0) * l v := by
      conv_lhs => rw [hv u hu]
      simp [hvdef]
    have h2 : |u (I 0)| ≤ 1 := hu1 _
    have h3 : l u ≤ |l v| := by
      rw [h1]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) h2
    have h4 := abs_nonneg (l v)
    simp only [dep, Nat.sub_self, Nat.choose_self, Nat.succ_le_iff, card_pos]
    rcases le_total 0 (l v) with h | h
    · refine ⟨true, ?_⟩
      rw [abs_of_nonneg h] at h3 h4
      simp only [mem_filter, mem_univ, true_and, ite_true]
      linarith
    · refine ⟨false, ?_⟩
      rw [abs_of_nonpos h] at h3 h4
      simp only [mem_filter, mem_univ, true_and, Bool.false_eq_true, ite_false, map_neg]
      linarith
  · have hbig : 1 / 2 ≤ |ev v p| := by
      by_contra hcon
      rw [hev p hp] at hcon
      obtain ⟨e, he, he0, hne⟩ := hE (p 1) (hp.2 0 one_pos) (not_le.1 hcon)
      refine hpE e he ?_
      rw [he0]
      exact hne
    have hneg : ev (-v) p = -ev v p := by simp [ev]
    constructor
    · rintro (_ | _)
      · simp only [Bool.false_eq_true, ite_false, hneg, abs_neg]; linarith
      · simp only [ite_true]; linarith
    · have h0 : ev v p ≠ 0 := fun h => by rw [h, abs_zero] at hbig; linarith
      rw [card_filter, Fintype.sum_bool]
      simp only [Bool.false_eq_true, ite_false, ite_true, hneg, dep]
      rcases lt_or_gt_of_ne h0 with h | h
      · simp [h, h.le]
      · simp [h, h.le]

/-- **Proposition 4 with margins.** Every space `W` of affine functions in a good scaled system has
a finite family that covers all points outside few layers equally often. -/
theorem covered {O : ℕ → Subring K} {X : ℕ → Set K} {d : ℕ} (hd : 1 ≤ d) (hG : Good O X d) :
    ∀ r (W : Submodule K (Fin (d + 1) → K)), finrank K W = r → Covered O X d W r := by
  induction d, hd using Nat.le_induction with
  | base =>
    intro r W hW
    have hr : r ≤ 2 := by
      rw [← hW]; simpa using Submodule.finrank_le W
    interval_cases r
    · exact covered_zero O X 1 W
    · exact covered_one hG W hW
    · exact covered_top O X le_rfl W hW
  | succ d hd ih =>
    intro r W hW
    have hr : r ≤ d + 2 := by
      rw [← hW]; simpa using Submodule.finrank_le W
    rcases Nat.eq_zero_or_pos r with rfl | h0
    · exact covered_zero O X _ W
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' h0
    rcases hr.eq_or_lt with h | h
    · obtain rfl : s = d + 1 := by omega
      exact covered_top O X (by omega) W hW
    have ih' := ih (hG.mono (Nat.le_succ d))
    by_cases hcase : ∃ w ∈ W, w (Fin.last _) = 1 ∧
        ∀ z ∈ O (d + 1), ∀ i : Fin (d + 1), z * |w i.castSucc| ≤ 1
    · obtain ⟨w, hw, hw1, hws⟩ := hcase
      exact covered_far hd hG (by omega) W hW ih' hw hw1 hws
    · exact covered_near hd hG W hW ih' hcase

end StretchedGridFlats

import Conjectures.ZanelloLevelFirstHalf.Coordinates
import Conjectures.ZanelloLevelFirstHalf.Quotient

/-!
# Gorenstein algebras in three variables

A form `F` of degree `e` stands for the Gorenstein algebra whose piece of degree `i` is the space of
contractions of `F` by forms of degree `i`. Over an infinite field multiplication by the forms of
degree `t ≤ e - 2 * i` does not lower the dimension of any subspace of this piece. The proof is by
induction on `i` and uses the common factor of Lemma 1.
-/

namespace ZanelloLevelFirstHalf

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Fun con con_apply con_mul con_comm Pol Form con_mem form_eq_zero)

variable {K : Type*} [Field K]

section General

variable {σ : Type*}

/-- Products of polynomials act by successive contractions. -/
theorem map₂_con (F : Fun σ K) (P U : Submodule K (MvPolynomial σ K)) :
    map₂ (con (σ := σ) (K := K)) P (U.map (con.flip F)) = (P * U).map (con.flip F) := by
  apply le_antisymm
  · rw [map₂_le]
    rintro p hp _ ⟨u, hu, rfl⟩
    have h : con (p * u) F ∈ (P * U).map (con.flip F) :=
      mem_map_of_mem (f := con.flip F) (mul_mem_mul hp hu)
    rwa [con_mul] at h
  · rw [map_le_iff_le_comap, mul_le]
    intro p hp u hu
    change con (p * u) F ∈ map₂ con P (U.map (con.flip F))
    rw [con_mul]
    have h : con u F ∈ U.map (con.flip F) := mem_map_of_mem (f := con.flip F) hu
    exact apply_mem_map₂ _ hp h

/-- The property `Expands` for the algebra of `F` in terms of polynomials. -/
theorem expands_con_iff {F : Fun σ K} {P N : Submodule K (MvPolynomial σ K)} :
    Expands con P (N.map (con.flip F)) ↔ ∀ U ≤ N,
      finrank K (U.map (con.flip F)) ≤ finrank K ((P * U).map (con.flip F)) := by
  constructor
  · intro h U hU
    rw [← map₂_con]
    exact h _ (map_mono hU)
  · intro h U hU
    have h1 : (U.comap (con.flip F) ⊓ N).map (con.flip F) = U := by
      apply le_antisymm
      · rw [map_le_iff_le_comap]
        exact inf_le_left
      · intro u hu
        obtain ⟨p, hp, rfl⟩ := hU hu
        exact ⟨p, ⟨hu, hp⟩, rfl⟩
    have h2 := h _ (inf_le_right : U.comap (con.flip F) ⊓ N ≤ N)
    rwa [← map₂_con, h1] at h2

/-- Contracting `F` by all forms of degree `r` reduces the claim to smaller degrees of `F`. -/
theorem expands_of_contractions [Finite σ] {F : Fun σ K} {i t r e : ℕ} (hF : F ∈ Form σ K e)
    (he : e = 2 * i + t + r)
    (h : ∀ G ∈ Form σ K (2 * i + t), Expands con (Pol σ K t) ((Pol σ K i).map (con.flip G))) :
    Expands con (Pol σ K t) ((Pol σ K i).map (con.flip F)) := by
  classical
  obtain ⟨s, hs⟩ := homogeneousSubmodule_fg (σ := σ) (R := K) r
  refine expands_of_family s (β' := con) (fun θ => con θ) (fun θ p u => con_comm θ p u)
    (fun θ hθ => ?_) fun u hu h0 => ?_
  · have h1 : θ ∈ Pol σ K r := hs.le (subset_span hθ)
    have h2 := h (con θ F) (con_mem hF h1 (by omega))
    have h3 : ((Pol σ K i).map (con.flip F)).map (con θ) =
        (Pol σ K i).map (con.flip (con θ F)) := by
      rw [← map_comp]
      congr 1
      refine LinearMap.ext fun p => ?_
      exact con_comm θ p F
    rw [h3]
    exact h2
  · obtain ⟨w, hw, rfl⟩ := hu
    refine form_eq_zero (con_mem (j := r + (i + t)) hF hw (by omega)) fun g hg => ?_
    have h1 : Pol σ K r ≤ LinearMap.ker (con.flip (con w F)) := by
      rw [Pol, ← hs, span_le]
      exact fun θ hθ => h0 θ hθ
    have h2 : Pol σ K r * Pol σ K (i + t) ≤ LinearMap.ker (con w F) := by
      rw [mul_le]
      intro θ hθ v _
      have h3 : con θ (con w F) = 0 := h1 hθ
      exact LinearMap.congr_fun h3 v
    rw [pol_mul_pol] at h2
    exact h2 hg

end General

variable {F : Fun (Fin 3) K} {i t : ℕ} {W : Submodule K (MvPolynomial (Fin 3) K)}

/-- The forms `u` of degree `i - s` with `p * u` in `Z`. -/
noncomputable def cofactors (p : MvPolynomial (Fin 3) K) (n : ℕ)
    (Z : Submodule K (MvPolynomial (Fin 3) K)) : Submodule K (MvPolynomial (Fin 3) K) :=
  Pol (Fin 3) K n ⊓ Z.comap (LinearMap.mulLeft K p)

/-- A space of forms has at most as many dimensions as its cofactors and the space `H`. -/
theorem finrank_le_cofactors {p : MvPolynomial (Fin 3) K} (hp : p ≠ 0) {s : ℕ}
    (hps : p ∈ Pol (Fin 3) K s) (hsi : s ≤ i) {Z H : Submodule K (MvPolynomial (Fin 3) K)}
    [FiniteDimensional K H] (hZ : Z ≤ Pol (Fin 3) K i) (hZH : Z ≤ multiples p ⊔ H) :
    finrank K Z ≤ finrank K H + finrank K (cofactors p (i - s) Z) := by
  have : FiniteDimensional K Z := finite_of_le_pol hZ
  have h1 := finrank_map_add Z (multiples p).mkQ
  have h2 : Z.map (multiples p).mkQ ≤ H.map (multiples p).mkQ := by
    refine (map_mono hZH).trans ?_
    rw [Submodule.map_sup, mkQ_map_self, bot_sup_eq]
  have h3 := (finrank_mono h2).trans (finrank_map_le _ _)
  have h4 : Z ⊓ LinearMap.ker (multiples p).mkQ ≤
      (cofactors p (i - s) Z).map (LinearMap.mulLeft K p) := by
    rw [ker_mkQ]
    rintro f ⟨hf, hfp⟩
    obtain ⟨u, rfl⟩ := mem_multiples.1 hfp
    refine ⟨u, ⟨?_, hf⟩, rfl⟩
    by_cases hu : u = 0
    · rw [hu]; exact zero_mem _
    have h0 := mul_ne_zero hp hu
    obtain ⟨a, ha⟩ := exists_mem_pol_of_dvd (hZ hf) h0 (dvd_mul_left u p)
    have h5 := IsHomogeneous.inj_right (hZ hf) (mul_mem_pol hps ha) h0
    obtain rfl : a = i - s := by omega
    exact ha
  have : FiniteDimensional K (cofactors p (i - s) Z) := finite_of_le_pol inf_le_left
  have h5 := (finrank_mono h4).trans (finrank_map_le _ _)
  omega

/-- The bound (6) for the cofactors, from the induction hypothesis for the form `p ^ 2 F`. -/
theorem finrank_cofactors_add (hF : F ∈ Form (Fin 3) K (2 * i + t))
    (ih : ∀ l < i, ∀ e, ∀ G ∈ Form (Fin 3) K e, ∀ r, 2 * l + r ≤ e →
      Expands con (Pol (Fin 3) K r) ((Pol (Fin 3) K l).map (con.flip G)))
    {p : MvPolynomial (Fin 3) K} (hp : p ≠ 0) {s : ℕ} (hs : 1 ≤ s)
    (hps : p ∈ Pol (Fin 3) K s) (h2s : 2 * s ≤ i) :
    finrank K (cofactors p (i - s) W) +
      finrank K (cofactors p (i - s) ((annih F W).restrictScalars K)) +
        finrank K (Pol (Fin 3) K (i - 2 * s)) ≤ 2 * finrank K (Pol (Fin 3) K (i - s)) +
          finrank K (orth F (Pol (Fin 3) K i) (Pol (Fin 3) K (i + t))) := by
  set V := cofactors p (i - s) W
  set E := cofactors p (i - s) ((annih F W).restrictScalars K)
  have hpp : p * p ∈ Pol (Fin 3) K (2 * s) := by rw [two_mul]; exact mul_mem_pol hps hps
  let G := con (p * p) F
  have hG : G ∈ Form (Fin 3) K (2 * (i - s) + t) := con_mem hF hpp (by omega)
  have hV : V ≤ Pol (Fin 3) K (i - s) := inf_le_left
  have hE : E ≤ Pol (Fin 3) K (i - s) := inf_le_left
  have : FiniteDimensional K V := finite_of_le_pol hV
  have hTV : Pol (Fin 3) K t * V ≤ Pol (Fin 3) K (t + (i - s)) := mul_le_pol hV
  have : FiniteDimensional K ↥(Pol (Fin 3) K t * V) := finite_of_le_pol hTV
  -- the image of `V` has at most the codimension of `E`
  have h1 := expands_con_iff.1 (ih (i - s) (by omega) _ G hG t le_rfl) V hV
  have h2 := rk_pol (b := i - s) hG hTV (by omega)
  have h3 : E ≤ orth G (Pol (Fin 3) K (i - s)) (Pol (Fin 3) K t * V) := by
    intro u hu
    refine ⟨hE hu, LinearMap.mem_ker.2 (LinearMap.ext fun x => ?_)⟩
    have h4 : Pol (Fin 3) K t * V ≤ LinearMap.ker (con u G) := by
      rw [mul_le]
      intro v _ w hw
      have h5 := mem_annih.1 hu.2 (p * w) hw.2 v
      change F (p * p * (u * (v * w))) = 0
      rw [← h5]
      congr 1
      change _ = p * u * (p * w * v)
      ring
    exact h4 x.2
  have : FiniteDimensional K (orth G (Pol (Fin 3) K (i - s)) (Pol (Fin 3) K t * V)) :=
    finite_of_le_pol inf_le_left
  have h4 := finrank_mono h3
  have h5 := rk_add_orth (F := G) (P := Pol (Fin 3) K (i - s)) (Q := Pol (Fin 3) K t * V)
  rw [rk_comm] at h5
  -- the kernel on `V` is at most the kernel on all forms of degree `i - s`
  have h6 := finrank_map_add V (con.flip G)
  have h7 := finrank_map_add (Pol (Fin 3) K (i - s)) (con.flip G)
  have : FiniteDimensional K ↥(Pol (Fin 3) K (i - s) ⊓ LinearMap.ker (con.flip G)) :=
    finite_of_le_pol inf_le_left
  have h8 : finrank K ↥(V ⊓ LinearMap.ker (con.flip G)) ≤
      finrank K ↥(Pol (Fin 3) K (i - s) ⊓ LinearMap.ker (con.flip G)) :=
    finrank_mono (inf_le_inf_right _ hV)
  -- the piece of degree `i - 2 s`
  have h9 := expands_con_iff.1 (ih (i - 2 * s) (by omega) _ G hG s (by omega)) _ le_rfl
  rw [pol_mul_pol, show s + (i - 2 * s) = i - s by omega] at h9
  have h10 := finrank_map_add (Pol (Fin 3) K (i - 2 * s)) (con.flip G)
  have h11 : (Pol (Fin 3) K (i - 2 * s) ⊓ LinearMap.ker (con.flip G)).map
      (LinearMap.mulLeft K (p * p)) ≤ orth F (Pol (Fin 3) K i) (Pol (Fin 3) K (i + t)) := by
    rintro _ ⟨u, ⟨hu, hu0⟩, rfl⟩
    rw [mem_orth]
    refine ⟨?_, fun g _ => ?_⟩
    · have := mul_mem_pol hpp hu
      rwa [show 2 * s + (i - 2 * s) = i by omega] at this
    · have h12 := LinearMap.congr_fun (LinearMap.mem_ker.1 hu0) g
      change F (p * p * (u * g)) = 0 at h12
      rw [LinearMap.mulLeft_apply, mul_assoc]
      exact h12
  have : FiniteDimensional K (orth F (Pol (Fin 3) K i) (Pol (Fin 3) K (i + t))) :=
    finite_of_le_pol inf_le_left
  have h12 := finrank_mono h11
  rw [((equivMapOfInjective _ (mul_right_injective₀ (mul_ne_zero hp hp)) _).finrank_eq).symm] at h12
  omega

/-- **Theorem 1 for Gorenstein algebras** over an infinite field. -/
theorem expands_gorenstein [Infinite K] (i : ℕ) : ∀ e, ∀ F ∈ Form (Fin 3) K e, ∀ t, 2 * i + t ≤ e →
    Expands con (Pol (Fin 3) K t) ((Pol (Fin 3) K i).map (con.flip F)) := by
  induction i using Nat.strong_induction_on with | _ i ih
  intro e F hF t hte
  refine expands_of_contractions (r := e - (2 * i + t)) hF (by omega) fun F hF => ?_
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · intro U _
    exact (congrArg (fun V : Submodule K (Fun (Fin 3) K) => finrank K V)
      (ZanelloLevelInterval.der_zero U)).ge
  rw [expands_con_iff]
  by_contra! hfail
  obtain ⟨U, hU, hlt⟩ := hfail
  have : FiniteDimensional K U := finite_of_le_pol hU
  have hTU : Pol (Fin 3) K t * U ≤ Pol (Fin 3) K (t + i) := mul_le_pol hU
  have : FiniteDimensional K ↥(Pol (Fin 3) K t * U) := finite_of_le_pol hTU
  rw [← rk_pol (b := i) hF hTU (by omega), ← rk_pol (b := i + t) hF hU (by omega)] at hlt
  obtain ⟨W, hW⟩ := exists_extremal hU hlt
  have hWfin := hW.finite
  set J := annih F W
  have hWJ : W ≤ piece J i := by
    refine fun w hw => ⟨hW.le hw, mem_annih.2 fun w' hw' u => ?_⟩
    have h1 : con (w * w') F = 0 := by
      refine form_eq_zero (con_mem (j := t) hF (mul_mem_pol (hW.le hw) (hW.le hw')) (by omega))
        fun v hv => ?_
      rw [con_apply, mul_assoc, mul_comm w' v]
      exact hW.square hw hw' hv
    rw [← mul_assoc]
    exact LinearMap.congr_fun h1 u
  have hbig := hW.big
  have : FiniteDimensional K ↥(Pol (Fin 3) K t * W) := finite_mul _ _
  have hrk := finrank_quo hF hW.le (l := i) (m := t) rfl le_rfl
  rw [rk_comm] at hrk
  have hNi : finrank K ((Pol (Fin 3) K i).map (quo J)) + finrank K (piece J i) =
      finrank K (Pol (Fin 3) K i) := finrank_quo_add J _
  have hNi' : finrank K ((Pol (Fin 3) K (i + 1)).map (quo J)) + finrank K (piece J (i + 1)) =
      finrank K (Pol (Fin 3) K (i + 1)) := finrank_quo_add J _
  have hgrow := hW.growth hF ht
  obtain ⟨p, s, H, hs1, hsi, hp, hps, hH, hJH, hcount⟩ :=
    exists_factor_of_changes (J := J) (i := i)
      (fun h0 => by
        rw [h0, le_bot_iff] at hWJ
        rw [hWJ, finrank_bot] at hbig
        exact Nat.not_lt_zero _ hbig)
      (by change finrank K ((Pol (Fin 3) K i).map (quo J)) <
            finrank K ((Pol (Fin 3) K (i + 1)).map (quo J)) at hgrow
          omega)
      (fun ψ hψ l hl f hf h1 h2 => hW.mem_of_killed hF (hψ.linear 0) hψ.reduce hl hf h1 h2)
  -- the dimensions of `W` and of its annihilator in terms of cofactors of `p`
  have h1 := finrank_le_cofactors hp hps hsi hW.le (hWJ.trans hJH)
  have hJi : piece J i ≤ Pol (Fin 3) K i := inf_le_left
  have h2 := finrank_le_cofactors hp hps hsi hJi hJH
  have hE : cofactors p (i - s) (J.restrictScalars K) ≤ Pol (Fin 3) K (i - s) := inf_le_left
  have hV : cofactors p (i - s) W ≤ Pol (Fin 3) K (i - s) := inf_le_left
  have : FiniteDimensional K (cofactors p (i - s) (J.restrictScalars K)) := finite_of_le_pol hE
  have h3 : finrank K (cofactors p (i - s) (piece J i)) ≤
      finrank K (cofactors p (i - s) (J.restrictScalars K)) :=
    finrank_mono fun u hu => ⟨hu.1, hu.2.2⟩
  have h4 := two_mul_finrank_pol (K := K) i
  have h5 := two_mul_finrank_pol (K := K) (i - s)
  rw [← h4, ← h5] at hcount
  change finrank K ((Pol (Fin 3) K i).map (quo J)) = _ at hrk
  by_cases h2s : 2 * s ≤ i
  · have h6 := finrank_cofactors_add (W := W) hF (fun l hl e G hG r hr => ih l hl e G hG r hr)
      hp hs1 hps h2s
    change _ + finrank K (cofactors p (i - s) (J.restrictScalars K)) + _ ≤ _ at h6
    rw [ite_eq_left h2s, ← two_mul_finrank_pol (K := K) (i - 2 * s)] at hcount
    omega
  · have h6 := finrank_mono hE
    have h7 := finrank_mono hV
    rw [ite_eq_right h2s] at hcount
    omega

end ZanelloLevelFirstHalf

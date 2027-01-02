import Conjectures.Erdos104UnitCircles.Trace
import Conjectures.Erdos104UnitCircles.Nonzero

/-!
# The free sites are algebraic over the coefficients of their trace
-/

open Polynomial

namespace Erdos104UnitCircles

section chart

variable {𝕜 : Type*} [Field 𝕜] {f h : 𝕜[X][X]} {lam mu : 𝕜} {d : ℕ}

lemma Chart.mem_acl (hc : Chart lam mu f h) (hlam : lam ≠ 0) (hh : MonicCurve h d) {K : Type} [Field K]
    [Algebra 𝕜 K] {A B : K} (hA : ev (algebraMap 𝕜 K) A B f = 0) : A ∈ acl 𝕜 {lam • A + mu • B} := by
  have hB : B ∈ acl 𝕜 {lam • A + mu • B} := by
    refine mem_acl_of_root (h.map (eval₂RingHom (algebraMap 𝕜 K) (lam • A + mu • B)))
      (hh.monic.map _).ne_zero (fun i => ?_) (by rw [eval_map]; exact (hc A B).mp hA)
    rw [coeff_map]
    change eval₂ (algebraMap 𝕜 K) _ _ ∈ _
    rw [eval₂_eq_sum_range]
    exact sum_mem fun i _ => mul_mem (algebraMap_mem_acl _ _) (pow_mem (mem_acl_self _) _)
  have h1 : lam⁻¹ • ((lam • A + mu • B) - mu • B) = A := by
    rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hlam, one_smul]
  have h2 := (acl 𝕜 _).smul_mem (x := lam⁻¹) (sub_mem (mem_acl_self (𝕜 := 𝕜) (lam • A + mu • B))
    ((acl 𝕜 _).smul_mem (x := mu) hB))
  rwa [h1] at h2

lemma Chart.exists_at (hc : Chart lam mu f h) (hlam : lam ≠ 0) (hh : MonicCurve h d) {N κ : Type}
    [Field N] [Algebra 𝕜 N] [Field κ] [Algebra 𝕜 κ] (θ : Place 𝕜 N κ) {A B : N} {τ : κ}
    (hA : ev (algebraMap 𝕜 N) A B f = 0) (ht : θ.At (lam • A + mu • B) τ) :
    ∃ A₁ B₁, θ.At A A₁ ∧ θ.At B B₁ := by
  obtain ⟨B₁, hB⟩ := Place.exists_of_root (θ := θ) (x := B) (n := d)
    (P := h.map (eval₂RingHom (algebraMap 𝕜 N) (lam • A + mu • B)))
    (Q := h.map (eval₂RingHom (algebraMap 𝕜 κ) τ)) (natDegree_map_le.trans hh.deg.le)
    (fun i => by rw [coeff_map, coeff_map]; exact Place.At.eval (Place.at_algebraMap θ) ht _)
    (by rw [coeff_map, ← hh.deg, coeff_natDegree, hh.monic.leadingCoeff, map_one]; exact one_ne_zero)
    (by rw [eval_map]; exact (hc A B).mp hA)
  have h1 : algebraMap 𝕜 N lam⁻¹ * ((lam • A + mu • B) - algebraMap 𝕜 N mu * B) = A := by
    have : algebraMap 𝕜 N lam ≠ 0 := by simpa using hlam
    rw [map_inv₀, Algebra.smul_def, Algebra.smul_def, add_sub_cancel_right, inv_mul_cancel_left₀ this]
  have h2 := (Place.at_algebraMap θ lam⁻¹).mul (ht.sub ((Place.at_algebraMap θ mu).mul hB))
  rw [h1] at h2
  exact ⟨_, B₁, h2, hB⟩

end chart

section free

variable {𝕜 K : Type*} [Field 𝕜] [Field K] [Algebra 𝕜 K] {x y x' y' : K}

lemma Free4.swap (h : Free4 𝕜 x y x' y') : Free4 𝕜 x' y' x y := by
  have mono : ∀ {S T : Set K}, S ⊆ T → ∀ {u}, u ∈ acl 𝕜 S → u ∈ acl 𝕜 T := fun hST _ hu =>
    acl_le (hST.trans (subset_acl _)) hu
  refine ⟨fun h0 => h.h3 (mono (Set.empty_subset _) h0), fun h0 => h.h4 (mono (by
    rintro _ rfl; exact Set.mem_insert _ _) h0), fun h0 => ?_, fun h0 => ?_⟩
  · have h1 : x ∉ acl 𝕜 {x'} := fun h2 => h.h3 (mono (by rintro _ rfl; simp) (exchange_one h2 h.h1))
    have h2 : y' ∈ acl 𝕜 (insert x {x'}) := exchange (by rw [Set.pair_comm]; exact h0) h1
    exact h.h4 (mono (by rintro _ (rfl | rfl) <;> simp) h2)
  · have h1 : y ∉ acl 𝕜 {x, x'} := fun h2 => h.h3 (by
      have h3 : x' ∈ acl 𝕜 (insert y {x}) := exchange (by rw [Set.pair_comm]; exact h2) h.h2
      exact mono (by rintro _ (rfl | rfl) <;> simp) h3)
    have h2 : y' ∈ acl 𝕜 (insert y {x, x'}) := exchange (mono (by
      rintro _ (rfl | rfl | rfl) <;> simp) h0) h1
    exact h.h4 (mono (by rintro _ (rfl | rfl | rfl) <;> simp) h2)

end free

/-- A derivation that preserves a closure containing the free sites and fixes both points of the trace
fixes the first free site. -/
lemma der_free_eq_zero {𝕜 N : Type} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [Field N] [IsAlgClosed N]
    [Algebra 𝕜 N] {f g h : 𝕜[X][X]} {e e' m : ℕ} {lam mu : 𝕜}
    {a b c d z w x y a' b' c' d' z' w' x' y' : N} {T : Set N}
    (hf : IsCurve f e) (hg : IsCurve g e') (hlam : lam ≠ 0) (hh : MonicCurve h m) (hch : Chart lam mu f h)
    (r : Row f g a b c d z w x y) (r' : Row f g a' b' c' d' z' w' x' y')
    (ht : lam • a + mu • b = lam • a' + mu • b')
    (hx : x ∈ acl 𝕜 T) (hy : y ∈ acl 𝕜 T) (hx' : x' ∈ acl 𝕜 T) (hy' : y' ∈ acl 𝕜 T)
    (hgen : Free4 𝕜 x y x' y') (hc : c ∉ acl 𝕜 T) (δ : Derivation 𝕜 N N)
    (hT : ∀ ω ∈ acl 𝕜 T, δ ω ∈ acl 𝕜 T) (h1 : δ c = 0) (h3 : δ c' = 0) : δ x = 0 ∧ δ y = 0 := by
  have hd : ∀ {c d : N}, ev (algebraMap 𝕜 N) c d g = 0 → δ c = 0 → δ d = 0 := fun h hc =>
    der_acl δ (S := {_}) (fun s hs => by rw [hs]; exact hc) (hg.mem_acl h)
  obtain ⟨c₀, d₀, c₁, d₁, e1, e2, e3, e4, hne⟩ := hg.exists_antipodes hgen.h1 hgen.h2
  have hle : ∀ {u : N}, u ∈ acl 𝕜 {x, y} → u ∈ acl 𝕜 T := fun hu => acl_le (by
    rintro _ (rfl | rfl)
    · exact hx
    · exact hy) hu
  have key : ∀ {c₀ d₀ : N}, ev (algebraMap 𝕜 N) c₀ d₀ g = 0 → (x - c₀) * (y - d₀) = 4 →
      δ x + ((x - c₀) / 2) ^ 2 * δ y = 0 := fun h0 h4 =>
    antipodal_motion hf hg r r' ht (fun K _ _ A B hA => hch.mem_acl hlam hh hA)
      (fun κ _ _ θ A B τ hA hτ => hch.exists_at hlam hh θ hA hτ) hx hy hx' hy' hgen hc δ hT h1
      (hd r.onB h1) h3 (hd r'.onB h3) (hle (hg.antipode_mem hgen.h1 h0 h4).1)
      (hle (hg.antipode_mem hgen.h1 h0 h4).2) h0 h4
  have k0 := key e1 e2
  have k1 := key e3 e4
  have hy0 : δ y = 0 := by
    have h5 : ((x - c₀) ^ 2 - (x - c₁) ^ 2) * δ y = 0 := by
      have : CharZero N := charZero_of_injective_algebraMap (algebraMap 𝕜 N).injective
      have h6 : ((x - c₀) / 2) ^ 2 * δ y = ((x - c₁) / 2) ^ 2 * δ y := by linear_combination k0 - k1
      field_simp at h6
      linear_combination h6
    exact (mul_eq_zero.mp h5).resolve_left (sub_ne_zero.mpr hne)
  exact ⟨by rw [hy0, mul_zero, add_zero] at k0; exact k0, hy0⟩

/-- If the two points of a trace determine each other over a set `E`, then the free sites are algebraic
over `E`. -/
theorem free_mem_acl {𝕜 N : Type} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [Field N] [IsAlgClosed N]
    [Algebra 𝕜 N] {f g h : 𝕜[X][X]} {e e' m : ℕ} {lam mu : 𝕜}
    {a b c d z w x y a' b' c' d' z' w' x' y' : N} {E T : Set N}
    (hf : IsCurve f e) (hg : IsCurve g e') (hlam : lam ≠ 0) (hh : MonicCurve h m) (hch : Chart lam mu f h)
    (r : Row f g a b c d z w x y) (r' : Row f g a' b' c' d' z' w' x' y')
    (ht : lam • a + mu • b = lam • a' + mu • b')
    (hx : x ∈ acl 𝕜 T) (hy : y ∈ acl 𝕜 T) (hx' : x' ∈ acl 𝕜 T) (hy' : y' ∈ acl 𝕜 T)
    (hgen : Free4 𝕜 x y x' y') (hET : E ⊆ acl 𝕜 T) (hc : c ∉ acl 𝕜 T) (hc' : c' ∉ acl 𝕜 T)
    (hcc' : c' ∈ acl 𝕜 (insert c E)) : x ∈ acl 𝕜 E ∧ y ∈ acl 𝕜 E ∧ x' ∈ acl 𝕜 E ∧ y' ∈ acl 𝕜 E := by
  have key : ∀ u ∈ acl 𝕜 T, (∀ δ : Derivation 𝕜 N N, (∀ ω ∈ acl 𝕜 T, δ ω ∈ acl 𝕜 T) → δ c = 0 →
      δ c' = 0 → δ u = 0) → u ∈ acl 𝕜 E := by
    intro u hu h
    by_contra huE
    obtain ⟨δ, h1, h2, h3, h4⟩ := exists_der hET hu huE hc
    refine h3 (h δ h4 h2 (der_acl δ (S := insert c E) ?_ hcc'))
    rintro s (rfl | hs)
    · exact h2
    · exact h1 s (subset_acl _ hs)
  refine ⟨key x hx fun δ hT h1 h3 => ?_, key y hy fun δ hT h1 h3 => ?_, key x' hx' fun δ hT h1 h3 => ?_,
    key y' hy' fun δ hT h1 h3 => ?_⟩
  · exact (der_free_eq_zero hf hg hlam hh hch r r' ht hx hy hx' hy' hgen hc δ hT h1 h3).1
  · exact (der_free_eq_zero hf hg hlam hh hch r r' ht hx hy hx' hy' hgen hc δ hT h1 h3).2
  · exact (der_free_eq_zero hf hg hlam hh hch r' r ht.symm hx' hy' hx hy hgen.swap hc' δ hT h3 h1).1
  · exact (der_free_eq_zero hf hg hlam hh hch r' r ht.symm hx' hy' hx hy hgen.swap hc' δ hT h3 h1).2

section row

variable {𝕜 K : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [Field K] [IsAlgClosed K] [Algebra 𝕜 K]
  {f g : 𝕜[X][X]} {e e' : ℕ} {a b c d z w x y : K} {S : Set K}

omit [IsAlgClosed 𝕜] [IsAlgClosed K] in
lemma Row.symm (r : Row f g a b c d z w x y) : Row g f c d a b z w x y :=
  ⟨r.onB, r.onA, r.snd, r.fst, r.free, r.ne.symm⟩

/-- Over a set to which a generic free site belongs, one site of a row determines the other. -/
lemma Row.mem_acl (hf : IsCurve f e) (hg : IsCurve g e') (r : Row f g a b c d z w x y)
    (hx : x ∈ acl 𝕜 S) (hy : y ∈ acl 𝕜 S) (hxy : y ∉ acl 𝕜 {x}) (hc : c ∈ acl 𝕜 S) : a ∈ acl 𝕜 S := by
  have hd : d ∈ acl 𝕜 S := acl_le (Set.singleton_subset_iff.mpr hc) (hg.mem_acl r.onB)
  have hcx : c ≠ x := by
    rintro rfl
    have h1 := mul_left_cancel₀ (left_ne_zero_of_mul (by rw [r.snd]; exact one_ne_zero))
      (r.snd.trans r.free.symm)
    have h2 : d = y := by linear_combination -h1
    exact hg.not_on hxy (by rw [← h2]; exact r.onB)
  obtain ⟨hz, hw⟩ := center_mem_acl hc hd hx hy r.snd r.free hcx
  have hnc : z ∉ acl 𝕜 (∅ : Set K) ∨ w ∉ acl 𝕜 (∅ : Set K) := by
    by_contra hcon
    push Not at hcon
    apply hxy
    have h2 : y = w - (z - x)⁻¹ := by rw [← eq_inv_of_mul_eq_one_right r.free]; ring
    rw [h2]
    exact sub_mem (acl_le (Set.empty_subset _) hcon.2)
      (inv_mem (sub_mem (acl_le (Set.empty_subset _) hcon.1) (mem_acl_self _)))
  refine acl_le ?_ (hf.site_mem_acl hnc r.fst r.onA)
  rintro _ (rfl | rfl)
  · exact hz
  · exact hw

end row

end Erdos104UnitCircles

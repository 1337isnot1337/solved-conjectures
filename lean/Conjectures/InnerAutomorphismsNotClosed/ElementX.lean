import Conjectures.InnerAutomorphismsNotClosed.LemmaFour
import Mathlib.GroupTheory.OrderOfElement

/-!
# The element `x` of Lemma 5

`xJ` is the element `x = ι₀(x₁₃(1)) ι₁(x₁₃(-1) x₁₂(1))` of `J` and `hJ` is `h = ι₀(x₁₂(1))`.

* `exists_hom_xJ_pow`: there is a homomorphism `Y → ℤ/p` that does not vanish at `x^p`.
* `exists_free_open`: there is an open free pro-`p` subgroup of finite rank of `E` that contains `x`.
  Here the group `J'⟨x⟩` is free by the Kurosh subgroup theorem, and we take its closure.  This
  replaces the use of Serre's theorem (F2).
-/

namespace InnerAutomorphismsNotClosed

open Filter Topology
open FreeProPPerfectAutomorphisms

variable {p : ℕ} [hp : Fact p.Prime]

variable (p) in
/-- The element `x₁₃(a)` of `H`. -/
def x13H (a : ZMod p) : HH p := mid (xg 1 3 (by decide) (by decide) a)

theorem x13H_mul (a b : ZMod p) : x13H p a * x13H p b = x13H p (a + b) := by
  rw [x13H, x13H, x13H, ← map_mul]
  exact congrArg mid (Subtype.ext (xm_add 1 3 a b).symm)

theorem x13H_zero : x13H p 0 = 1 := by
  rw [x13H, show (xg 1 3 (by decide) (by decide) (0 : ZMod p) : Gam (ZMod p)) = 1 from
    Subtype.ext (xm_zero 1 3), map_one]

theorem x13H_apply : (x13H p 1).1 0 2 = 1 :=
  (xm_apply (i := 1) (j := 3) (by decide) (1 : ZMod p) 1 3).trans (by simp)

theorem x3_pow_p : (x3 : HH p) ^ p = 1 := by
  rw [x3, ← map_pow, show (xg 1 2 (by decide) (by decide) (1 : ZMod p) : Gam (ZMod p)) ^ p = 1 from
    Subtype.ext ((xm_pow 1 2 (1 : ZMod p) p).trans (by
      rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]; exact xm_zero 1 2)), map_one]

theorem x3_pow_apply (n : ℕ) : ((x3 : HH p) ^ n).1 0 2 = 0 := by
  have h : ∀ i, (x3 : HH p).1 i 2 = if i = 2 then 1 else 0 := fun i =>
    (xm_apply (i := 1) (j := 2) (by decide) (1 : ZMod p) i.succ.castSucc 3).trans (by
      fin_cases i <;> simp)
  induction n with
  | zero => rw [pow_zero]; exact Matrix.one_apply_ne (by decide)
  | succ n ih =>
    rw [pow_succ]
    change ((x3 ^ n : HH p).1 * (x3 : HH p).1) 0 2 = 0
    rw [Matrix.mul_apply, Finset.sum_eq_single 2]
    · rw [ih, zero_mul]
    · intro i _ hi; rw [h, ite_eq_right hi, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem orderOf_x3 : orderOf (x3 : HH p) = p := orderOf_eq_prime x3_pow_p x3_ne_one

variable (p) in
/-- The element `x`. -/
noncomputable def xJ : JJ p := io 0 (x13H p 1) * io 1 (x13H p (-1) * x3)

variable (p) in
/-- The element `h`. -/
noncomputable def hJ : JJ p := io 0 x3

theorem al_hJ : al p (hJ p) = jH p x3 := al_io_zero _

theorem al_xJ : al p (xJ p) = jH p x3 := by
  rw [xJ, map_mul, al_io_zero, al_io_one, ← map_mul, ← mul_assoc, x13H_mul, add_neg_cancel,
    x13H_zero, one_mul]

theorem xJ_mul_mem : xJ p * (hJ p)⁻¹ ∈ N0J p := by
  change al p _ = 1
  rw [map_mul, map_inv, al_xJ, al_hJ, mul_inv_cancel]

theorem xJ_pow_mem : xJ p ^ p ∈ N0J p := by
  change al p _ = 1
  rw [map_pow, al_xJ, ← map_pow, x3_pow_p, map_one]

/-- `x^i` is in `F` only if `p` divides `i`. -/
theorem dvd_of_xJ_zpow_mem {i : ℤ} (h : xJ p ^ i ∈ FJ p) : (p : ℤ) ∣ i := by
  have h1 : jH p (x3 ^ i) ∈ cong p 1 := by
    have : al p (xJ p ^ i) ∈ cong p 1 := h
    rwa [map_zpow, al_xJ, ← map_zpow] at this
  rw [← orderOf_x3 (p := p)]
  exact orderOf_dvd_iff_zpow_eq_one.2 (eq_one_of_jH_mem h1)

theorem semi_pow {k : ℕ} (w : GamK p k → Multiplicative (ZMod p)) (t : GamK p k) (n : ℕ)
    (a : GamK p k) : (((SemidirectProduct.inl w * SemidirectProduct.inr t : WG p k) ^ n).left a) =
      ∏ i ∈ Finset.range n, w ((t ^ i)⁻¹ * a) := by
  have hr : ∀ n : ℕ, ((SemidirectProduct.inl w * SemidirectProduct.inr t : WG p k) ^ n).right = t ^ n :=
    fun n => by
      have h := map_pow (SemidirectProduct.rightHom (φ := mulAutArrow (G := GamK p k)
        (A := GamK p k) (M := Multiplicative (ZMod p))))
        (SemidirectProduct.inl w * SemidirectProduct.inr t) n
      rw [map_mul, SemidirectProduct.rightHom_inl, SemidirectProduct.rightHom_inr, one_mul] at h
      exact h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, SemidirectProduct.mul_left, Pi.mul_apply, ih, hr, Finset.prod_range_succ]
    congr 1
    rw [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.left_inr, map_one,
      mul_one]
    rfl

theorem qk_jH_injective {k : ℕ} (hk : 1 ≤ k) {u v : HH p} (h : qk k (jH p u) = qk k (jH p v)) :
    u = v := by
  by_contra huv
  have := ne_of_jH (p := p) hk huv (one_mem _) (one_mem _)
  rw [one_mul, one_mul] at this
  exact this h

/-- There is a homomorphism `Y → ℤ/p` that does not vanish at `x^p`. -/
theorem exists_hom_xJ_pow : ∃ χ : CHom (YY p) (ZMod p), ∀ y : YY p, (y : EE p) = je p (xJ p) ^ p →
    χ.1 y = 1 := by
  let _ : TopologicalSpace (WG p 1) := ⊥
  have : DiscreteTopology (WG p 1) := ⟨rfl⟩
  obtain ⟨b, hb⟩ := exists_del_extension (p := p) le_rfl
  refine ⟨coefY hb 1, fun y hy => ?_⟩
  let t : GamK p 1 := qk 1 (jH p x3)
  let a : GamK p 1 := qk 1 (jH p (x13H p 1))
  have h1 : del 1 (xJ p) =
      SemidirectProduct.inl ((dl a)⁻¹ * dl t) * SemidirectProduct.inr t := by
    have hat : a * qk 1 (jH p (x13H p (-1) * x3)) = t := by
      rw [← map_mul, ← map_mul, ← mul_assoc, x13H_mul, add_neg_cancel, x13H_zero, one_mul]
    rw [xJ, map_mul, del_io_zero, del_io_one, ← mul_assoc]
    refine SemidirectProduct.ext ?_ ?_
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
        map_one, mul_one, one_mul]
      change mulAutArrow a ((dl 1)⁻¹ * dl _) = _
      rw [map_mul, map_inv, act_dl, act_dl, mul_one, hat]
    · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl,
        SemidirectProduct.right_inr, mul_one, one_mul]
      exact hat
  have h2 : (coefY hb 1).1 y = ∑ i ∈ Finset.range p, (ind t (t ^ i)⁻¹ - ind a (t ^ i)⁻¹) := by
    rw [coefY_apply, hy, map_pow, hb, h1, semi_pow, toAdd_prod]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_one, Pi.mul_apply, Pi.inv_apply, toAdd_mul, toAdd_inv, neg_add_eq_sub]
    rfl
  have ht : ∀ n : ℕ, t ^ n = qk 1 (jH p (x3 ^ n)) := fun n => by rw [map_pow, map_pow]
  have h3 : ∀ i, ind a (t ^ i)⁻¹ = 0 := fun i => ind_ne fun h => by
    have h4 : x3 ^ i * x13H p 1 = 1 := by
      refine qk_jH_injective le_rfl ?_
      rw [map_mul, map_mul, ← ht, map_one, map_one]
      change t ^ i * a = 1
      rw [← h, mul_inv_cancel]
    have h5 : x13H p 1 = x3 ^ (i * (p - 1)) := by
      have h6 : (x3 ^ i) ^ p = (1 : HH p) := by rw [← pow_mul, mul_comm, pow_mul, x3_pow_p, one_pow]
      rw [pow_mul, ← mul_right_inj (x3 ^ i), h4, ← pow_succ', Nat.sub_add_cancel hp.1.one_le, h6]
    have h7 := x13H_apply (p := p)
    rw [h5, x3_pow_apply] at h7
    exact zero_ne_one h7
  have htp : ∀ i, (t ^ i)⁻¹ = t → p ∣ i + 1 := fun i h => by
    have h8 : t ^ (i + 1) = 1 := by rw [pow_succ]; nth_rw 2 [← h]; exact mul_inv_cancel _
    rw [ht] at h8
    have h9 : (x3 : HH p) ^ (i + 1) = 1 := qk_jH_injective le_rfl (by rw [h8, map_one, map_one])
    rw [← orderOf_x3 (p := p)]; exact orderOf_dvd_of_pow_eq_one h9
  rw [h2, Finset.sum_eq_single (p - 1)]
  · rw [h3, sub_zero]
    have h10 : (t ^ (p - 1))⁻¹ = t := by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← pow_succ, Nat.sub_add_cancel hp.1.one_le, ht, x3_pow_p, map_one, map_one]
    rw [h10, ind_self]
  · intro i hi hne
    rw [h3, sub_zero]
    refine ind_ne fun h => hne ?_
    have h11 := Nat.le_of_dvd (Nat.succ_pos _) (htp i h)
    have h12 := Finset.mem_range.1 hi
    omega
  · intro h; exact absurd (Finset.mem_range.2 (Nat.sub_lt hp.1.pos one_pos)) h

/-- **A free pro-`p` group that contains `x`.** -/
theorem exists_free_open (A : JIdx p) (hxA : xJ p ^ p ∉ A.K) :
    ∃ K : Subgroup (JJ p), A.K ≤ K ∧ xJ p ∈ K ∧
      ∃ (m : ℕ) (z : Fin (m + 1) → clJ K), IsFreeProP p z := by
  let K : Subgroup (JJ p) := A.K ⊔ Subgroup.zpowers (xJ p)
  have hAK : A.K ≤ K := le_sup_left
  have hxK : xJ p ∈ K := Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  have hxF : xJ p ^ p ∈ FJ p := NJ_le p (N0J_le p xJ_pow_mem)
  -- elements of `K` modulo `A`
  have hK : ∀ g ∈ K, ∃ i : ℤ, g * (xJ p ^ i)⁻¹ ∈ A.K := by
    intro g hg
    obtain ⟨a, ha, b, ⟨i, rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 hg
    exact ⟨i, by simpa using ha⟩
  have hpowA : ∀ (g : JJ p) (i : ℤ), g * (xJ p ^ i)⁻¹ ∈ A.K → ∀ n : ℕ,
      g ^ n * (xJ p ^ (i * n))⁻¹ ∈ A.K := by
    intro g i h n
    have h1 : QuotientGroup.mk' A.K g = QuotientGroup.mk' A.K (xJ p ^ i) := by
      rw [← mul_inv_eq_one, ← map_inv, ← map_mul]; exact (QuotientGroup.eq_one_iff _).2 h
    refine (QuotientGroup.eq_one_iff _).1 ?_
    change QuotientGroup.mk' A.K _ = 1
    rw [map_mul, map_inv, map_pow, h1, zpow_mul, zpow_natCast, map_pow, mul_inv_cancel]
  have hgp : ∀ g ∈ K, g ^ p ∈ FJ p := by
    intro g hg
    obtain ⟨i, hi⟩ := hK g hg
    have h1 := A.le (hpowA g i hi p)
    have h2 : xJ p ^ (i * p) ∈ FJ p := by
      rw [mul_comm, zpow_mul, zpow_natCast]; exact zpow_mem hxF i
    have h3 := mul_mem h1 h2
    rwa [inv_mul_cancel_right] at h3
  have hfree : IsFreeGroup K := by
    refine isFreeGroup_of_coprodI _ fun i u g h => ?_
    have hup : u ^ p = 1 := by
      refine eq_one_of_conj_mem_FJ i (u ^ p) g ?_
      have h1 := hgp _ h
      have h2 : (g⁻¹ * io i u * g) ^ p = g⁻¹ * io i (u ^ p) * g := by
        have := conj_pow (i := p) (a := g⁻¹) (b := io i u)
        rw [inv_inv] at this
        rw [this, map_pow]
      rwa [h2] at h1
    obtain ⟨j, hj⟩ := hK _ h
    have h3 : xJ p ^ (j * p) ∈ A.K := by
      have h4 := hpowA _ j hj p
      have h5 : (g⁻¹ * io i u * g) ^ p = 1 := by
        have := conj_pow (i := p) (a := g⁻¹) (b := io i u)
        rw [inv_inv] at this
        rw [this, ← map_pow, hup, map_one, mul_one, inv_mul_cancel]
      have h6 := inv_mem h4
      rwa [show (Monoid.CoprodI.of u : JJ p) = io i u from rfl, h5, one_mul, inv_inv] at h6
    by_cases hjp : (p : ℤ) ∣ j
    · refine eq_one_of_conj_mem_FJ i u g ?_
      obtain ⟨c, rfl⟩ := hjp
      have h4 : xJ p ^ ((p : ℤ) * c) ∈ FJ p := by
        rw [zpow_mul, zpow_natCast]; exact zpow_mem hxF c
      have h5 := mul_mem (A.le hj) h4
      rwa [inv_mul_cancel_right] at h5
    · exfalso
      obtain ⟨k, hk⟩ := A.pow _ hxF
      have hcop : IsCoprime j ((p : ℤ) ^ k) :=
        ((Nat.prime_iff_prime_int.1 hp.1).coprime_iff_not_dvd.2 hjp).symm.pow_right
      obtain ⟨a, b, hab⟩ := hcop
      refine hxA ?_
      have h6 : xJ p ^ p = (xJ p ^ (j * p)) ^ a * ((xJ p ^ p) ^ p ^ k) ^ b := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_add]
        congr 1
        push_cast
        linear_combination (-(p : ℤ)) * hab
      rw [h6]
      exact mul_mem (zpow_mem h3 a) (zpow_mem hk b)
  refine ⟨K, hAK, hxK, exists_basis_closure hfree A hAK (fun g hg => ?_) fun h => ?_⟩
  · obtain ⟨k, hk⟩ := A.pow _ (hgp g hg)
    exact ⟨1 + k, by rw [pow_add, pow_one, pow_mul]; exact hk⟩
  · have h1 : xJ p = 1 := by rw [h] at hxK; exact Subgroup.mem_bot.1 hxK
    exact hxA (by rw [h1, one_pow]; exact one_mem _)

end InnerAutomorphismsNotClosed

import Conjectures.PeriodicDecompositionAbelianGroups.CircleCase
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Compact groups in which elements of infinite order generate open subgroups, II

Let `C` be the closure of `ℤ c₀` for an element `c₀` of infinite order, and let every character of `C`
have finite image. If each element of infinite order generates a subgroup with open closure, then `C`
has an open subgroup isomorphic to the group of `p`-adic integers for some prime `p`. This replaces
the part of the proof of Lemma 6 of the written proof that uses the dual group.
-/

open Filter Topology Set Pointwise

namespace PeriodicDecompositionAbelianGroups

universe u

local notation "𝕋" => UnitAddCircle

variable {C : Type u} [AddCommGroup C] [TopologicalSpace C] [IsTopologicalAddGroup C]
  [CompactSpace C] [T2Space C]

/-- A convergent sequence of torsion elements of bounded order on the circle is eventually
constant. -/
lemma eventually_eq_of_torsion {ι : Type*} {𝓕 : Filter ι} {y : ι → 𝕋} {z : 𝕋}
    (h : Tendsto y 𝓕 (𝓝 z)) {n : ℕ} (hn : 0 < n) (hy : ∀ i, n • y i = 0) : ∀ᶠ i in 𝓕, y i = z := by
  have hfin : ({u : 𝕋 | n • u = 0} \ {z}).Finite := (AddCircle.finite_torsion 1 hn).subset sdiff_subset
  have h1 : ({u : 𝕋 | n • u = 0} \ {z})ᶜ ∈ 𝓝 z :=
    hfin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  filter_upwards [h h1] with i hi
  by_contra hne
  exact hi ⟨hy i, hne⟩

/-- The non-principal ultrafilter used for limits of sequences. -/
local notation "𝓤" => (hyperfilter ℕ : Filter ℕ)

/-- Characters all have finite image. -/
def CharFin (C : Type u) [AddCommGroup C] [TopologicalSpace C] : Prop :=
  ∀ γ : C →ₜ+ 𝕋, ∃ n : ℕ, 0 < n ∧ ∀ x, n • γ x = 0

omit [IsTopologicalAddGroup C] [T2Space C] in
/-- Limits of integer multiples of `b`, computed by characters. -/
lemma exists_cluster (hC : CharFin C) (b : C) (m : ℕ → ℕ) :
    ∃ x : C, ∀ γ : C →ₜ+ 𝕋, ∀ᶠ k in 𝓤, m k • γ b = γ x := by
  obtain ⟨x, -, hx⟩ := isCompact_iff_ultrafilter_le_nhds.1 (isCompact_univ (X := C))
    ((hyperfilter ℕ).map fun k => m k • b) (by simp)
  have hx' : Tendsto (fun k => m k • b) 𝓤 (𝓝 x) := hx
  refine ⟨x, fun γ => ?_⟩
  obtain ⟨n, hn, h⟩ := hC γ
  have h1 : Tendsto (fun k => γ (m k • b)) 𝓤 (𝓝 (γ x)) := (γ.continuous_toFun.tendsto x).comp hx'
  simpa only [map_nsmul] using eventually_eq_of_torsion h1 hn fun k => h _

lemma eventually_ge_hyper (N : ℕ) : ∀ᶠ k in 𝓤, N ≤ k :=
  Nat.hyperfilter_le_atTop (eventually_ge_atTop N)

lemma nsmul_eq_zero_iff {G : Type*} [AddMonoid G] {y : G} {n : ℕ} :
    n • y = 0 ↔ addOrderOf y ∣ n := addOrderOf_dvd_iff_nsmul_eq_zero.symm

/-- The prime `p` divides the order of a character value at `c₀`. -/
def Active (c₀ : C) (p : ℕ) : Prop := p.Prime ∧ ∃ γ : C →ₜ+ 𝕋, p ∣ addOrderOf (γ c₀)

omit [IsTopologicalAddGroup C] [CompactSpace C] [T2Space C] in
lemma Active.exists_char (hC : CharFin C) {c₀ : C} {p : ℕ} (h : Active c₀ p) :
    ∃ γ : C →ₜ+ 𝕋, addOrderOf (γ c₀) = p := by
  obtain ⟨hp, γ, k, hk⟩ := h
  have := Fact.mk hp
  have hpos : 0 < addOrderOf (γ c₀) := by
    obtain ⟨n, hn, h1⟩ := hC γ
    exact addOrderOf_pos_iff.2 (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, hn, h1 c₀⟩)
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hk; omega
  refine ⟨{ toFun := fun x => k • γ x
            map_zero' := by simp
            map_add' := by simp
            continuous_toFun := (continuous_nsmul k).comp γ.continuous_toFun }, ?_⟩
  show addOrderOf (k • γ c₀) = p
  refine addOrderOf_eq_prime ?_ ?_
  · rw [smul_smul, ← hk, addOrderOf_nsmul_eq_zero]
  · rw [Ne, nsmul_eq_zero_iff, hk]
    intro h2
    have := Nat.le_of_dvd hk0 h2
    nlinarith [hp.two_le]

/-- Only finitely many primes divide the orders of the character values. -/
lemma finite_active (h : InfOpen C) (hC : CharFin C) (c₀ : C) : {p | Active c₀ p}.Finite := by
  by_contra hinf
  replace hinf : {p | Active c₀ p}.Infinite := hinf
  let e : ℕ → ℕ := Nat.nth (Active c₀)
  have he : StrictMono e := Nat.nth_strictMono hinf
  have hea : ∀ i, Active c₀ (e i) := fun i => Nat.nth_mem_of_infinite hinf i
  choose γ hγ using fun i => (hea i).exists_char hC
  let L : AddSubgroup C := ⨅ i, (γ (2 * i) : C →+ 𝕋).ker
  have hLm : ∀ x, x ∈ L ↔ ∀ i, γ (2 * i) x = 0 := fun x => by
    simp only [L, AddSubgroup.mem_iInf]; rfl
  have hL : IsClosed (L : Set C) := by
    simp only [L, AddSubgroup.coe_iInf]
    exact isClosed_iInter fun i => isClosed_singleton.preimage (γ (2 * i)).continuous_toFun
  obtain ⟨N, hN, hNL⟩ := h.exponent hL fun m hm => by
    refine ⟨c₀, fun hmem => ?_⟩
    have h1 := (hLm _).1 hmem m
    rw [map_nsmul, nsmul_eq_zero_iff, hγ] at h1
    have h2 := Nat.le_of_dvd hm h1
    have h3 := he.id_le (2 * m)
    simp only [id] at h3
    omega
  let q := e (2 * N + 1)
  have hq : q.Prime := (hea _).1
  have hqN : ¬ q ∣ N := fun hd => by
    have h2 := Nat.le_of_dvd hN hd
    have h3 := he.id_le (2 * N + 1)
    simp only [id] at h3
    omega
  obtain ⟨x, hx⟩ := exists_cluster hC c₀ fun k => ∏ i ∈ Finset.range k, e (2 * i)
  have hxL : x ∈ L := (hLm x).2 fun i => by
    obtain ⟨k, hk1, hk2⟩ := ((hx (γ (2 * i))).and (eventually_ge_hyper (i + 1))).exists
    rw [← hk1, nsmul_eq_zero_iff, hγ]
    exact Finset.dvd_prod_of_mem (fun i => e (2 * i)) (Finset.mem_range.2 (by omega))
  obtain ⟨k, hk⟩ := (hx (γ (2 * N + 1))).exists
  have h1 : (N * ∏ i ∈ Finset.range k, e (2 * i)) • γ (2 * N + 1) c₀ = 0 := by
    rw [mul_nsmul', hk, ← map_nsmul, hNL x hxL, map_zero]
  rw [nsmul_eq_zero_iff, hγ] at h1
  rcases (Nat.Prime.dvd_mul hq).1 h1 with h2 | h2
  · exact hqN h2
  · obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h2
    have h3 : e (2 * N + 1) = e (2 * i) := (Nat.prime_dvd_prime_iff_eq hq (hea _).1).1 hi
    have := he.injective h3
    omega

/-- For some prime `p` there is an element `c` of infinite order that is topologically
`p`-primary. -/
lemma exists_primary (h : InfOpen C) (hC : CharFin C) {c₀ : C} (hc₀ : ¬ IsOfFinAddOrder c₀) :
    ∃ (p : ℕ) (_ : p.Prime) (c : C), (∀ γ : C →ₜ+ 𝕋, ∃ a, p ^ a • γ c = 0) ∧
      ∀ b, ∃ γ : C →ₜ+ 𝕋, p ^ b • γ c ≠ 0 := by
  classical
  let F := (finite_active h hC c₀).toFinset
  have hF : ∀ p, p ∈ F ↔ Active c₀ p := fun p => (finite_active h hC c₀).mem_toFinset
  have hpos : ∀ γ : C →ₜ+ 𝕋, 0 < addOrderOf (γ c₀) := fun γ => by
    obtain ⟨n, hn, h1⟩ := hC γ
    exact addOrderOf_pos_iff.2 (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, hn, h1 c₀⟩)
  obtain ⟨p, hp, hpa⟩ : ∃ p : ℕ, p.Prime ∧ ∀ a, ∃ γ : C →ₜ+ 𝕋, p ^ a ∣ addOrderOf (γ c₀) := by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ p : ℕ, ∃ a, p.Prime → ∀ γ : C →ₜ+ 𝕋, ¬ p ^ a ∣ addOrderOf (γ c₀) := fun p => by
      by_cases hp : p.Prime
      · obtain ⟨a, ha⟩ := hcon p hp
        exact ⟨a, fun _ => ha⟩
      · exact ⟨0, fun h => absurd h hp⟩
    choose a ha using h1
    have hL : 0 < ∏ p ∈ F, p ^ a p := Finset.prod_pos fun p hp => pow_pos ((hF p).1 hp).1.pos _
    refine hc₀ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, hL, eq_of_chars fun γ => ?_⟩)
    rw [map_nsmul, map_zero, nsmul_eq_zero_iff, Nat.dvd_iff_prime_pow_dvd_dvd]
    intro q k hq hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    have hqF : q ∈ F := (hF q).2 ⟨hq, γ, (dvd_pow_self q hk0.ne').trans hk⟩
    have hka : k ≤ a q := by
      by_contra hlt
      exact ha q hq γ ((pow_dvd_pow q (by omega)).trans hk)
    exact (pow_dvd_pow q hka).trans (Finset.dvd_prod_of_mem (fun p => p ^ a p) hqF)
  let M : ℕ → ℕ := fun k => ∏ q ∈ F.erase p, q ^ k
  obtain ⟨c, hc⟩ := exists_cluster hC c₀ M
  refine ⟨p, hp, c, fun γ => ?_, fun b => ?_⟩
  · refine ⟨addOrderOf (γ c₀), ?_⟩
    obtain ⟨k, hk1, hk2⟩ := ((hc γ).and (eventually_ge_hyper (addOrderOf (γ c₀)))).exists
    rw [← hk1, smul_smul, nsmul_eq_zero_iff, Nat.dvd_iff_prime_pow_dvd_dvd]
    intro q j hq hj
    have hjn : j ≤ addOrderOf (γ c₀) :=
      (Nat.lt_pow_self hq.one_lt).le.trans (Nat.le_of_dvd (hpos γ) hj)
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp
    by_cases hqp : q = p
    · subst hqp; exact (pow_dvd_pow q hjn).trans (dvd_mul_right _ _)
    · have hqF : q ∈ F.erase p :=
        Finset.mem_erase.2 ⟨hqp, (hF q).2 ⟨hq, γ, (dvd_pow_self q hj0.ne').trans hj⟩⟩
      exact ((pow_dvd_pow q (hjn.trans hk2)).trans
        (Finset.dvd_prod_of_mem (fun q => q ^ k) hqF)).trans (dvd_mul_left _ _)
  · obtain ⟨γ, hγ⟩ := hpa (b + 1)
    refine ⟨γ, fun h0 => ?_⟩
    obtain ⟨k, hk1⟩ := (hc γ).exists
    rw [← hk1, smul_smul, nsmul_eq_zero_iff] at h0
    have h1 := hγ.trans h0
    rw [pow_succ] at h1
    have h2 : p ∣ M k := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos b) h1
    obtain ⟨q, hq, hqd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h2
    have h3 := hp.dvd_of_dvd_pow hqd
    have h4 := (Nat.prime_dvd_prime_iff_eq hp ((hF q).1 (Finset.mem_of_mem_erase hq)).1).1 h3
    exact Finset.ne_of_mem_erase hq h4.symm

/-- The case in which all characters have finite image. -/
theorem padic_case (h : InfOpen C) (hC : CharFin C) {c₀ : C} (hc₀ : ¬ IsOfFinAddOrder c₀) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (φ : ℤ_[p] →+ C), IsOpenEmbedding φ := by
  obtain ⟨p, hp, c, hc1, hc2⟩ := exists_primary h hC hc₀
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨p, this, ?_⟩
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  choose f hf using fun z : ℤ_[p] => exists_cluster hC c fun k => z.appr k
  have happ : ∀ (z : ℤ_[p]) n, ‖z - z.appr n‖ ≤ (p : ℝ) ^ (-n : ℤ) := fun z n =>
    (PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 (PadicInt.appr_spec n z)
  -- the value of a character at `f z`
  have key : ∀ (γ : C →ₜ+ 𝕋) (a : ℕ), p ^ a • γ c = 0 → ∀ (z : ℤ_[p]) (n : ℕ),
      ‖z - n‖ ≤ (p : ℝ) ^ (-a : ℤ) → γ (f z) = n • γ c := by
    intro γ a ha z n hn
    obtain ⟨k, hk1, hk2⟩ := ((hf z γ).and (eventually_ge_hyper a)).exists
    rw [← hk1]
    have h1 : ‖(((z.appr k : ℤ) - n : ℤ) : ℤ_[p])‖ ≤ (p : ℝ) ^ (-a : ℤ) := by
      have h2 : (((z.appr k : ℤ) - n : ℤ) : ℤ_[p]) = (z - n) + -(z - z.appr k) := by push_cast; ring
      rw [h2]
      refine (PadicInt.nonarchimedean _ _).trans (max_le hn ?_)
      rw [norm_neg]
      refine (happ z k).trans ?_
      exact zpow_le_zpow_right₀ hp1.le (by omega)
    obtain ⟨d, hd⟩ := PadicInt.norm_int_le_pow_iff_dvd.1 h1
    rw [← sub_eq_zero, ← natCast_zsmul, ← natCast_zsmul, ← sub_smul, hd, mul_comm, mul_smul,
      show ((p : ℤ) ^ a) • γ c = p ^ a • γ c by rw [← natCast_zsmul]; push_cast; rfl, ha, smul_zero]
  let φ : ℤ_[p] →+ C := AddMonoidHom.mk' f fun z w => eq_of_chars fun γ => by
    obtain ⟨a, ha⟩ := hc1 γ
    rw [map_add, key γ a ha z _ (happ z a), key γ a ha w _ (happ w a), ← add_smul]
    refine key γ a ha _ _ ?_
    have h2 : z + w - ((z.appr a + w.appr a : ℕ) : ℤ_[p]) = (z - z.appr a) + (w - w.appr a) := by
      push_cast; ring
    rw [h2]
    exact (PadicInt.nonarchimedean _ _).trans (max_le (happ z a) (happ w a))
  have hφ : Continuous φ := by
    have hemb : IsClosedEmbedding fun (x : C) (γ : C →ₜ+ 𝕋) => γ x :=
      (continuous_pi fun γ => γ.continuous_toFun).isClosedEmbedding
        fun x y hxy => eq_of_chars fun γ => congrFun hxy γ
    rw [hemb.isEmbedding.continuous_iff, continuous_pi_iff]
    intro γ
    obtain ⟨a, ha⟩ := hc1 γ
    refine continuous_iff_continuousAt.2 fun z => ?_
    have h1 : ∀ᶠ w in 𝓝 z, γ (f w) = γ (f z) := by
      filter_upwards [Metric.closedBall_mem_nhds z (show 0 < (p : ℝ) ^ (-a : ℤ) by positivity)]
        with w hw
      rw [mem_closedBall_iff_norm] at hw
      rw [key γ a ha z _ (happ z a)]
      refine key γ a ha _ _ ?_
      have h2 : w - (z.appr a : ℤ_[p]) = (w - z) + (z - z.appr a) := by ring
      rw [h2]
      exact (PadicInt.nonarchimedean _ _).trans (max_le hw (happ z a))
    exact (tendsto_const_nhds (x := γ (f z))).congr' (h1.mono fun w hw => hw.symm)
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun z hz => ?_
    by_contra hz0
    obtain ⟨b, hb⟩ : ∃ b : ℕ, (p : ℝ) ^ (-b : ℤ) < ‖z‖ := by
      have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (p : ℝ)⁻¹) (by positivity)
        (inv_lt_one_of_one_lt₀ hp1)
      obtain ⟨b, hb⟩ := (h1.eventually_lt_const (norm_pos_iff.2 hz0)).exists
      exact ⟨b, by simpa [zpow_neg] using hb⟩
    obtain ⟨γ, hγ⟩ := hc2 b
    obtain ⟨a, ha⟩ := hc1 γ
    have h1 := key γ a ha z _ (happ z a)
    rw [show f z = 0 from hz, map_zero, eq_comm, nsmul_eq_zero_iff] at h1
    obtain ⟨e, he1, he2⟩ := (Nat.dvd_prime_pow hp).1 (nsmul_eq_zero_iff.1 ha)
    have hbe : b < e := by
      by_contra hlt
      exact hγ (nsmul_eq_zero_iff.2 (he2 ▸ pow_dvd_pow p (by omega)))
    have h2 : ‖((z.appr a : ℤ) : ℤ_[p])‖ ≤ (p : ℝ) ^ (-e : ℤ) := by
      rw [PadicInt.norm_int_le_pow_iff_dvd]
      rw [he2] at h1; exact_mod_cast h1
    have h3 : ‖z‖ ≤ (p : ℝ) ^ (-e : ℤ) := by
      have h4 : z = (z - z.appr a) + ((z.appr a : ℤ) : ℤ_[p]) := by push_cast; ring
      rw [h4]
      refine (PadicInt.nonarchimedean _ _).trans (max_le ((happ z a).trans ?_) h2)
      exact zpow_le_zpow_right₀ hp1.le (by omega)
    have h5 : (p : ℝ) ^ (-e : ℤ) ≤ (p : ℝ) ^ (-b : ℤ) := zpow_le_zpow_right₀ hp1.le (by omega)
    linarith
  refine ⟨φ, h.isOpenEmbedding hφ hinj (t := 1) fun h1 => ?_⟩
  obtain ⟨n, hn, h2⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 h1
  rw [nsmul_eq_mul, mul_one] at h2
  exact hn.ne' (by exact_mod_cast h2)

end PeriodicDecompositionAbelianGroups

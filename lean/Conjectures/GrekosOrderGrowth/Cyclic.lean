import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace GrekosOrderGrowth

/-! ## The cyclic group lemma (Haight–Ruzsa method) -/

namespace Cyc

/-- Bounds on the positive and negative coefficient totals. -/
def Bnd {M v : ℕ} (w : ℕ) (c : Fin M → Fin v → ℤ) : Prop :=
  (∑ x, ∑ j, max (c x j) 0 ≤ w) ∧ (∑ x, ∑ j, max (-c x j) 0 ≤ w)

/-- The support of a coefficient pattern. -/
def supp {M v : ℕ} (c : Fin M → Fin v → ℤ) : Finset (Fin M) :=
  Finset.univ.filter (fun x => c x ≠ 0)

/-- The signed sum `∑ c_{x,j} f_j(x)`. -/
def ssum {M v : ℕ} (f : Fin v → Fin M → ℤ) (c : Fin M → Fin v → ℤ) : ℤ :=
  ∑ x, ∑ j, c x j * f j x

/-- The inductive statement at level `ℓ`. -/
def Level (v w K ℓ : ℕ) : Prop :=
  ∃ (M : ℕ) (Q : Finset ℕ) (f : Fin v → Fin M → ℤ),
    (∀ p ∈ Q, p.Prime ∧ K < p) ∧ M = ∏ p ∈ Q, p ∧
    (∀ (hM : 0 < M), ∀ j, (M : ℤ) ∣ f j ⟨0, hM⟩) ∧
    (∀ x : Fin M, ∑ j, f j x ≡ (x : ℤ) [ZMOD M]) ∧
    (∀ c, Bnd w c → (supp c).card ≤ ℓ → ∃ p ∈ Q, (p : ℤ) ∣ ssum f c)

lemma int_crt {ι : Type*} (t : Finset ι) (s : ι → ℕ) (hs : ∀ i ∈ t, s i ≠ 0)
    (pp : Set.Pairwise (t : Set ι) (Function.onFun Nat.Coprime s)) (a : ι → ℤ) :
    ∃ y : ℤ, ∀ i ∈ t, y ≡ a i [ZMOD s i] := by
  let k := Nat.chineseRemainderOfFinset (fun i => (a i % s i).toNat) s t hs pp
  refine ⟨k, fun i hi => ?_⟩
  have h1 := k.2 i hi
  have h2 : ((k : ℕ) : ℤ) ≡ (((a i % s i).toNat : ℕ) : ℤ) [ZMOD s i] :=
    Int.natCast_modEq_iff.2 h1
  have hpos : (0 : ℤ) < s i := by have := hs i hi; positivity
  have h3 : (((a i % s i).toNat : ℕ) : ℤ) = a i % s i :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
  rw [h3] at h2
  exact h2.trans (Int.mod_modEq _ _)

lemma prod_dvd_of_pairwise {ι : Type*} (t : Finset ι) (s : ι → ℕ)
    (pp : Set.Pairwise (t : Set ι) (Function.onFun Nat.Coprime s)) (z : ℤ)
    (hz : ∀ i ∈ t, (s i : ℤ) ∣ z) : ((∏ i ∈ t, s i : ℕ) : ℤ) ∣ z := by
  push_cast
  refine Finset.prod_dvd_of_coprime (fun i hi j hj hij => ?_) hz
  exact Nat.isCoprime_iff_coprime.2 (pp hi hj hij)

lemma abs_le_of_bnd {v w : ℕ} (γ : Fin v → ℤ) (hpos : ∑ j, max (γ j) 0 ≤ w)
    (hneg : ∑ j, max (-γ j) 0 ≤ w) (j : Fin v) : |γ j| ≤ w := by
  have h1 : max (γ j) 0 ≤ ∑ j, max (γ j) 0 :=
    Finset.single_le_sum (f := fun j => max (γ j) 0) (fun _ _ => le_max_right _ _)
      (Finset.mem_univ j)
  have h2 : max (-γ j) 0 ≤ ∑ j, max (-γ j) 0 :=
    Finset.single_le_sum (f := fun j => max (-γ j) 0) (fun _ _ => le_max_right _ _)
      (Finset.mem_univ j)
  rw [abs_le]
  constructor
  · linarith [le_max_left (-γ j) 0]
  · linarith [le_max_left (γ j) 0]

/-- Solving the two linear equations in one new prime coordinate. -/
lemma exists_u {v w : ℕ} (hwv : w < v) (p : ℕ) (hp : p.Prime) (hpw : 2 * w < p)
    (γ : Fin v → ℤ) (hpos : ∑ j, max (γ j) 0 ≤ w) (hneg : ∑ j, max (-γ j) 0 ≤ w) :
    ∃ u : Fin v → ℤ, (p : ℤ) ∣ ∑ j, u j - 1 ∧ (p : ℤ) ∣ ∑ j, γ j * u j := by
  classical
  have hv : 0 < v := by omega
  set j0 : Fin v := ⟨0, hv⟩
  by_cases hconst : ∀ j, γ j = γ j0
  · -- a constant vector satisfying the bounds is zero
    have hz : γ j0 = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ∑ j, max (-γ j) 0 = v * (-γ j0) := by
          rw [Finset.sum_congr rfl fun j _ => by rw [hconst j, max_eq_left (by linarith)]]
          simp
        have : (v : ℤ) * (-γ j0) ≥ v := by nlinarith
        have : (w : ℤ) < v := by exact_mod_cast hwv
        linarith
      · have : ∑ j, max (γ j) 0 = v * (γ j0) := by
          rw [Finset.sum_congr rfl fun j _ => by rw [hconst j, max_eq_left (by linarith)]]
          simp
        have : (v : ℤ) * (γ j0) ≥ v := by nlinarith
        have : (w : ℤ) < v := by exact_mod_cast hwv
        linarith
    refine ⟨Pi.single j0 1, by simp, ?_⟩
    simp [hconst, hz]
  · push Not at hconst
    obtain ⟨j1, hj1⟩ := hconst
    have hne : j1 ≠ j0 := by rintro rfl; exact hj1 rfl
    set δ := γ j1 - γ j0 with hδ
    have hδ0 : δ ≠ 0 := sub_ne_zero.2 hj1
    have hδp : ¬ (p : ℤ) ∣ δ := by
      intro hd
      have h1 := abs_le_of_bnd γ hpos hneg j1
      have h2 := abs_le_of_bnd γ hpos hneg j0
      have h3 : |δ| ≤ 2 * w := by
        rw [hδ]; calc |γ j1 - γ j0| ≤ |γ j1| + |γ j0| := abs_sub _ _
          _ ≤ 2 * w := by linarith
      have h4 := Int.le_of_dvd (abs_pos.2 hδ0) ((dvd_abs _ _).2 hd)
      have : (2 * w : ℤ) < p := by exact_mod_cast hpw
      linarith
    have hcop : IsCoprime δ (p : ℤ) := by
      have h1 : Nat.Coprime p δ.natAbs :=
        (Nat.Prime.coprime_iff_not_dvd hp).2 (fun h => hδp (Int.ofNat_dvd_left.2 h))
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, Int.natAbs_natCast]
      exact h1.symm
    obtain ⟨s, t, hst⟩ := hcop
    set α := -γ j0 * s
    refine ⟨Pi.single j1 α + Pi.single j0 (1 - α), ?_, ?_⟩
    · simp [Finset.sum_add_distrib]
    · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single j1 (fun b _ hb => by simp [hb]) (by simp),
        Finset.sum_eq_single j0 (fun b _ hb => by simp [hb]) (by simp)]
      simp only [Pi.single_eq_same]
      refine ⟨γ j0 * t, ?_⟩
      have : γ j1 * α + γ j0 * (1 - α) = -γ j0 * (s * δ - 1) := by
        simp only [α, hδ]; ring
      rw [this, ← hst]; ring

lemma level_zero {v w K : ℕ} (hv : 0 < v) : Level v w K 0 := by
  classical
  obtain ⟨p, hpK, hp⟩ := Nat.exists_infinite_primes (K + 1)
  set j0 : Fin v := ⟨0, hv⟩
  refine ⟨p, {p}, fun j x => if j = j0 then (x : ℤ) else 0, ?_, by simp, ?_, ?_, ?_⟩
  · intro q hq; rw [Finset.mem_singleton] at hq; subst hq; exact ⟨hp, by omega⟩
  · intro hM j; by_cases hj : j = j0 <;> simp [hj]
  · intro x; simp
  · intro c _ hc
    refine ⟨p, Finset.mem_singleton_self p, ?_⟩
    have : supp c = ∅ := Finset.card_eq_zero.1 (by omega)
    have hc0 : ∀ x, c x = 0 := by
      intro x
      by_contra hx
      have : x ∈ supp c := Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩
      simp_all
    simp [ssum, hc0]

lemma max_sum_le {ι : Type*} (s : Finset ι) (a : ι → ℤ) :
    max (∑ i ∈ s, a i) 0 ≤ ∑ i ∈ s, max (a i) 0 :=
  max_le (Finset.sum_le_sum fun _ _ => le_max_left _ _)
    (Finset.sum_nonneg fun _ _ => le_max_right _ _)

lemma row_bnd {M v w : ℕ} {c : Fin M → Fin v → ℤ} (hc : Bnd w c) (x : Fin M) :
    ∑ j, max (c x j) 0 ≤ w ∧ ∑ j, max (-c x j) 0 ≤ w := by
  constructor
  · refine le_trans ?_ hc.1
    exact Finset.single_le_sum (f := fun x => ∑ j, max (c x j) 0)
      (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _) (Finset.mem_univ x)
  · refine le_trans ?_ hc.2
    exact Finset.single_le_sum (f := fun x => ∑ j, max (-c x j) 0)
      (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _) (Finset.mem_univ x)

/-- Adjoining one new prime coordinate for each bounded pattern. -/
lemma level_succ {v w K ℓ : ℕ} (hwv : w < v) (hK : 2 * w < K) (hl : Level v w K ℓ) :
    Level v w K (ℓ + 1) := by
  classical
  obtain ⟨M, Q, f, hQ, hM, hf0, hfs, hsep⟩ := hl
  have hv : 0 < v := by omega
  set j0 : Fin v := ⟨0, hv⟩
  have hMpos : 0 < M := by
    rw [hM]; exact Finset.prod_pos fun p hp => (hQ p hp).1.pos
  -- encoded patterns
  let T := Fin M → Fin v → Fin (2 * w + 1)
  let dec : T → Fin M → Fin v → ℤ := fun t x j => ((t x j : ℕ) : ℤ) - w
  -- new primes
  set K' := max K M
  have hinf : {p : ℕ | p.Prime ∧ K' < p}.Infinite := by
    refine Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ => ?_
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (max (K' + 1) (B + 1))
    have := hB ⟨hp2, by omega⟩
    omega
  let emb := hinf.natEmbedding
  let pr : T → ℕ := fun t => (emb (Fintype.equivFin T t : ℕ)).1
  have hpr : ∀ t, (pr t).Prime ∧ K' < pr t := fun t => (emb _).2
  have hprinj : Function.Injective pr := by
    intro t t' h
    have := emb.injective (Subtype.ext h)
    exact (Fintype.equivFin T).injective (Fin.ext this)
  have hQle : ∀ p ∈ Q, p ≤ M := fun p hp => by
    rw [hM]; exact Nat.le_of_dvd (Finset.prod_pos fun q hq => (hQ q hq).1.pos)
      (Finset.dvd_prod_of_mem _ hp)
  have hprQ : ∀ t, pr t ∉ Q := fun t h => by
    have := hQle _ h; have := (hpr t).2; omega
  -- the solutions `u`
  have hu : ∀ t x, ∃ u : Fin v → ℤ, (pr t : ℤ) ∣ ∑ j, u j - 1 ∧
      ((∑ j, max (dec t x j) 0 ≤ w ∧ ∑ j, max (-dec t x j) 0 ≤ w) →
        (pr t : ℤ) ∣ ∑ j, dec t x j * u j) := by
    intro t x
    by_cases hb : ∑ j, max (dec t x j) 0 ≤ w ∧ ∑ j, max (-dec t x j) 0 ≤ w
    · obtain ⟨u, hu1, hu2⟩ := exists_u hwv (pr t) (hpr t).1 (by have := (hpr t).2; omega)
        (dec t x) hb.1 hb.2
      exact ⟨u, hu1, fun _ => hu2⟩
    · exact ⟨Pi.single j0 1, by simp, fun h => absurd h hb⟩
  choose u hu1 hu2 using hu
  -- moduli
  let s : Option T → ℕ := fun o => o.elim M pr
  have hs0 : ∀ o ∈ (Finset.univ : Finset (Option T)), s o ≠ 0 := by
    intro o _; cases o with
    | none => exact hMpos.ne'
    | some t => exact (hpr t).1.ne_zero
  have hcopMp : ∀ t, Nat.Coprime M (pr t) := by
    intro t
    rw [hM]
    refine Nat.Coprime.prod_left fun q hq => ?_
    exact (Nat.coprime_primes (hQ q hq).1 (hpr t).1).2 (fun h => hprQ t (h ▸ hq))
  have hpp : Set.Pairwise ((Finset.univ : Finset (Option T)) : Set (Option T))
      (Function.onFun Nat.Coprime s) := by
    intro o _ o' _ hne
    cases o with
    | none =>
      cases o' with
      | none => exact absurd rfl hne
      | some t' => exact hcopMp t'
    | some t =>
      cases o' with
      | none => exact (hcopMp t).symm
      | some t' =>
        exact (Nat.coprime_primes (hpr t).1 (hpr t').1).2
          (fun h => hne (by rw [hprinj h]))
  set M' := M * ∏ t, pr t with hM'
  have hprodS : ∏ o ∈ (Finset.univ : Finset (Option T)), s o = M' := by
    rw [Fintype.prod_option]; rfl
  have hM'pos : 0 < M' := Nat.mul_pos hMpos (Finset.prod_pos fun t _ => (hpr t).1.pos)
  have hdvdM' : ∀ z : ℤ, (M : ℤ) ∣ z → (∀ t, (pr t : ℤ) ∣ z) → (M' : ℤ) ∣ z := by
    intro z h1 h2
    rw [← hprodS]
    refine prod_dvd_of_pairwise _ s hpp z fun o _ => ?_
    cases o with
    | none => exact h1
    | some t => exact h2 t
  let π : Fin M' → Fin M := fun X => ⟨X % M, Nat.mod_lt _ hMpos⟩
  -- the new functions
  have hcrt : ∀ (j : Fin v) (X : Fin M'), ∃ y : ℤ, y ≡ f j (π X) [ZMOD M] ∧
      ∀ t, y ≡ u t (π X) j * X [ZMOD pr t] := by
    intro j X
    obtain ⟨y, hy⟩ := int_crt Finset.univ s hs0 hpp
      (fun o => o.elim (f j (π X)) (fun t => u t (π X) j * X))
    exact ⟨y, hy none (Finset.mem_univ _), fun t => hy (some t) (Finset.mem_univ _)⟩
  choose f' hf'M hf'p using hcrt
  refine ⟨M', Q ∪ Finset.univ.image pr, f', ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · exact hQ p hp
    · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hp
      exact ⟨(hpr t).1, lt_of_le_of_lt (le_max_left _ _) (hpr t).2⟩
  · rw [Finset.prod_union, Finset.prod_image (fun t _ t' _ h => hprinj h), ← hM]
    rw [Finset.disjoint_left]
    intro p hpQ hpI
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hpI
    exact hprQ t hpQ
  · intro _ j
    refine hdvdM' _ ?_ fun t => ?_
    · have h1 := hf'M j ⟨0, hM'pos⟩
      have h2 := hf0 hMpos j
      have : π ⟨0, hM'pos⟩ = ⟨0, hMpos⟩ := by simp [π]
      rw [this] at h1
      exact (Int.ModEq.dvd h1.symm |> fun h => by simpa using (dvd_add h2 h))
    · have h1 := hf'p j ⟨0, hM'pos⟩ t
      simp only [Nat.cast_zero, mul_zero] at h1
      exact Int.ModEq.dvd h1.symm |> fun h => by simpa using h
  · intro X
    apply Int.ModEq.symm
    apply Int.modEq_of_dvd
    refine hdvdM' _ ?_ fun t => ?_
    · -- modulo `M`
      have h1 : ∀ j, (M : ℤ) ∣ f' j X - f j (π X) := fun j => (hf'M j X).symm.dvd |>
        fun h => by simpa using h
      have h2 := hfs (π X)
      have h3 : ((π X : ℕ) : ℤ) ≡ X [ZMOD M] := by
        simp only [π]; rw [Int.natCast_mod]; exact Int.mod_modEq _ _
      have h4 : (M : ℤ) ∣ ∑ j, f' j X - ∑ j, f j (π X) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.dvd_sum fun j _ => h1 j
      have h5 := (h2.trans h3).symm.dvd
      have := dvd_add h4 h5
      convert this using 1; ring
    · -- modulo `pr t`
      have h1 : ∀ j, (pr t : ℤ) ∣ f' j X - u t (π X) j * X := fun j =>
        (hf'p j X t).symm.dvd |> fun h => by simpa using h
      have h4 : (pr t : ℤ) ∣ ∑ j, f' j X - ∑ j, u t (π X) j * X := by
        rw [← Finset.sum_sub_distrib]; exact Finset.dvd_sum fun j _ => h1 j
      have h5 : (pr t : ℤ) ∣ ∑ j, u t (π X) j * X - X := by
        rw [← Finset.sum_mul]
        have := dvd_mul_of_dvd_left (hu1 t (π X)) (X : ℤ)
        convert this using 1; ring
      have := dvd_add h4 h5
      convert this using 1; ring
  · intro C hC hCs
    -- the projected pattern
    let cb : Fin M → Fin v → ℤ := fun x j => ∑ X ∈ Finset.univ.filter (fun X => π X = x), C X j
    have hmodM : (M : ℤ) ∣ ssum f' C - ssum f cb := by
      have e1 : ssum f cb = ∑ X, ∑ j, C X j * f j (π X) := by
        unfold ssum
        simp only [cb, Finset.sum_mul]
        rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := π)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun X hX => Finset.sum_congr rfl fun j _ => ?_
        rw [(Finset.mem_filter.1 hX).2]
      rw [e1, ssum, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun X _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun j _ => ?_
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right ((hf'M j X).symm.dvd |> fun h => by simpa using h) _
    have hbnd : Bnd w cb := by
      constructor
      · refine le_trans ?_ hC.1
        calc ∑ x, ∑ j, max (cb x j) 0
            ≤ ∑ x, ∑ j, ∑ X ∈ Finset.univ.filter (fun X => π X = x), max (C X j) 0 :=
              Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun j _ => max_sum_le _ _
          _ = ∑ X, ∑ j, max (C X j) 0 := by
              rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
                (g := π) (fun _ _ => Finset.mem_univ _)]
              exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
      · refine le_trans ?_ hC.2
        calc ∑ x, ∑ j, max (-cb x j) 0
            ≤ ∑ x, ∑ j, ∑ X ∈ Finset.univ.filter (fun X => π X = x), max (-C X j) 0 :=
              Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun j _ => by
                simp only [cb, ← Finset.sum_neg_distrib]; exact max_sum_le _ _
          _ = ∑ X, ∑ j, max (-C X j) 0 := by
              rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
                (g := π) (fun _ _ => Finset.mem_univ _)]
              exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    have hsuppsub : supp cb ⊆ (supp C).image π := by
      intro x hx
      have hx' : cb x ≠ 0 := (Finset.mem_filter.1 hx).2
      obtain ⟨j, hj⟩ : ∃ j, cb x j ≠ 0 := by
        by_contra H; push Not at H; exact hx' (funext H)
      obtain ⟨X, hX, hXj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
      refine Finset.mem_image.2 ⟨X, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => ?_⟩,
        (Finset.mem_filter.1 hX).2⟩
      exact hXj (by rw [h]; rfl)
    by_cases hinj : Set.InjOn π (supp C)
    · -- the projected pattern has a prime of its own
      have hent : ∀ x j, |cb x j| ≤ w := fun x j =>
        abs_le_of_bnd (cb x) (row_bnd hbnd x).1 (row_bnd hbnd x).2 j
      let t : T := fun x j => ⟨(cb x j + w).toNat, by
        have := abs_le.1 (hent x j); omega⟩
      have hdec : dec t = cb := by
        funext x j
        have := abs_le.1 (hent x j)
        simp only [dec, t]
        rw [Int.toNat_of_nonneg (by linarith)]; ring
      refine ⟨pr t, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩
      have hfib : ∀ X ∈ supp C, C X = cb (π X) := by
        intro X hX
        funext j
        simp only [cb]
        rw [eq_comm, Finset.sum_eq_single_of_mem (s := Finset.univ.filter (fun X' => π X' = π X))
          X (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)]
        intro X' hX' hne
        by_contra hC'
        have hX's : X' ∈ supp C := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hC' (by
          rw [h]; rfl)⟩
        exact hne (hinj hX's hX (Finset.mem_filter.1 hX').2)
      have hstep : (pr t : ℤ) ∣ ssum f' C - ∑ X : Fin M', ((X : ℕ) : ℤ) * ∑ j, C X j * u t (π X) j := by
        unfold ssum
        rw [← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun X _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun j _ => ?_
        have : C X j * f' j X - ((X : ℕ) : ℤ) * (C X j * u t (π X) j) =
            C X j * (f' j X - u t (π X) j * X) := by ring
        rw [this]
        exact dvd_mul_of_dvd_right ((hf'p j X t).symm.dvd |> fun h => by simpa using h) _
      have hzero : (pr t : ℤ) ∣ ∑ X : Fin M', ((X : ℕ) : ℤ) * ∑ j, C X j * u t (π X) j := by
        refine Finset.dvd_sum fun X _ => ?_
        by_cases hX : X ∈ supp C
        · refine dvd_mul_of_dvd_right ?_ _
          rw [hfib X hX]
          have := hu2 t (π X) (by rw [hdec]; exact row_bnd hbnd (π X))
          rwa [hdec] at this
        · have : C X = 0 := by
            by_contra h; exact hX (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
          simp [this]
      have := dvd_add hstep hzero
      simpa using this
    · -- fewer projected inputs: use the induction hypothesis
      have hlt : ((supp C).image π).card < (supp C).card :=
        lt_of_le_of_ne (Finset.card_image_le) (fun h => hinj (Finset.card_image_iff.1 h))
      have hcard : (supp cb).card ≤ ℓ := by
        have := Finset.card_le_card hsuppsub
        omega
      obtain ⟨p, hpQ, hp⟩ := hsep cb hbnd hcard
      refine ⟨p, Finset.mem_union_left _ hpQ, ?_⟩
      have hpM : (p : ℤ) ∣ M := by
        rw [hM]; exact_mod_cast Finset.dvd_prod_of_mem _ hpQ
      have := dvd_add (hpM.trans hmodM) hp
      simpa using this

lemma level_all {v w K : ℕ} (hwv : w < v) (hK : 2 * w < K) (ℓ : ℕ) : Level v w K ℓ := by
  induction ℓ with
  | zero => exact level_zero (by omega)
  | succ ℓ ih => exact level_succ hwv hK ih

lemma delta_sum {M v : ℕ} (q : Fin v × Fin M) (g : Fin M → Fin v → ℤ) :
    ∑ ξ, ∑ j, (if q = (j, ξ) then (1 : ℤ) else 0) * g ξ j = g q.2 q.1 := by
  classical
  rw [Finset.sum_eq_single q.2]
  · rw [Finset.sum_eq_single q.1]
    · simp
    · intro j _ hj; simp [Prod.ext_iff, Ne.symm hj]
    · simp
  · intro ξ _ hξ
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [Prod.ext_iff, Ne.symm hξ]
  · simp

end Cyc

open Cyc in
/-- **The cyclic group lemma.** For `h ≥ 3` there are `M > 8h` and a set `B` of residues
modulo `M` containing `0` such that `(h-1)B` is all of `ℤ/Mℤ`, while no difference of two
sums of `h-2` elements of `B` lies in `[2h, 6h]` modulo `M`. -/
theorem cyclic (h : ℕ) (h3 : 3 ≤ h) :
    ∃ M : ℕ, 8 * h < M ∧ ∃ B : Finset ℕ, (∀ β ∈ B, β < M) ∧ 0 ∈ B ∧
      (∀ t : ℕ, ∃ β : Fin (h - 1) → ℕ, (∀ k, β k ∈ B) ∧ (∑ k, β k) % M = t % M) ∧
      (∀ x y : Fin (h - 2) → ℕ, (∀ k, x k ∈ B) → (∀ k, y k ∈ B) → ∀ t : ℤ,
        2 * h ≤ t → t ≤ 6 * h → ¬ ((∑ k, (x k : ℤ)) - ∑ k, (y k : ℤ) ≡ t [ZMOD M])) := by
  classical
  set v := h - 1
  set w := h - 2
  obtain ⟨M, Q, f, hQ, hM, hf0, hfs, hsep⟩ :=
    level_all (v := v) (w := w) (K := 8 * h) (by omega) (by omega) (2 * w)
  have hMpos : 0 < M := by
    rw [hM]; exact Finset.prod_pos fun p hp => (hQ p hp).1.pos
  have hMQ : ∀ p ∈ Q, (p : ℤ) ∣ M := fun p hp => by
    rw [hM]; exact_mod_cast Finset.dvd_prod_of_mem _ hp
  have hM8 : 8 * h < M := by
    obtain ⟨p, hp, -⟩ := hsep 0 (by simp [Bnd]) (by simp [supp])
    have := Nat.le_of_dvd hMpos (by exact_mod_cast hMQ p hp)
    have := (hQ p hp).2
    omega
  have hMz : (0 : ℤ) < M := by exact_mod_cast hMpos
  let enc : Fin v × Fin M → ℕ := fun q => ((f q.1 q.2) % M).toNat
  have henc : ∀ q, (enc q : ℤ) = f q.1 q.2 % M := fun q =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ hMz.ne')
  refine ⟨M, hM8, Finset.univ.image enc, ?_, ?_, ?_, ?_⟩
  · intro β hβ
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hβ
    have := Int.emod_lt_of_pos (f q.1 q.2) hMz
    have h1 := henc q
    omega
  · refine Finset.mem_image.2 ⟨(⟨0, by omega⟩, ⟨0, hMpos⟩), Finset.mem_univ _, ?_⟩
    have h1 := henc (⟨0, by omega⟩, ⟨0, hMpos⟩)
    have h2 := Int.emod_eq_zero_of_dvd (hf0 hMpos ⟨0, by omega⟩)
    simp only at h1
    omega
  · intro t
    set x : Fin M := ⟨t % M, Nat.mod_lt _ hMpos⟩
    refine ⟨fun j => enc (j, x), fun j => Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    have h1 : ((∑ j, enc (j, x) : ℕ) : ℤ) ≡ t [ZMOD M] := by
      push_cast
      simp only [henc]
      have h2 : ∑ j, f j x % (M : ℤ) ≡ ∑ j, f j x [ZMOD M] := by
        refine Int.modEq_of_dvd ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.dvd_sum fun j _ => Int.ModEq.dvd (Int.mod_modEq _ _)
      refine (h2.trans (hfs x)).trans ?_
      simp only [x]
      rw [Int.natCast_mod]
      exact Int.mod_modEq _ _
    exact Int.natCast_modEq_iff.1 h1
  · intro xs ys hx hy t ht1 ht2 hcong
    have hx' : ∀ k, ∃ q, enc q = xs k := fun k => by
      obtain ⟨q, -, hq⟩ := Finset.mem_image.1 (hx k); exact ⟨q, hq⟩
    have hy' : ∀ k, ∃ q, enc q = ys k := fun k => by
      obtain ⟨q, -, hq⟩ := Finset.mem_image.1 (hy k); exact ⟨q, hq⟩
    choose lab hlab using hx'
    choose lab' hlab' using hy'
    let δ : Fin w → Fin M → Fin v → ℤ := fun k ξ j => if lab k = (j, ξ) then 1 else 0
    let δ' : Fin w → Fin M → Fin v → ℤ := fun k ξ j => if lab' k = (j, ξ) then 1 else 0
    let c : Fin M → Fin v → ℤ := fun ξ j => ∑ k, δ k ξ j - ∑ k, δ' k ξ j
    have hδ0 : ∀ k ξ j, 0 ≤ δ k ξ j := fun k ξ j => by simp only [δ]; split_ifs <;> norm_num
    have hδ0' : ∀ k ξ j, 0 ≤ δ' k ξ j := fun k ξ j => by simp only [δ']; split_ifs <;> norm_num
    have hsumδ : ∀ (g : Fin M → Fin v → ℤ), ∑ ξ, ∑ j, (∑ k, δ k ξ j) * g ξ j =
        ∑ k, g (lab k).2 (lab k).1 := by
      intro g
      calc ∑ ξ, ∑ j, (∑ k, δ k ξ j) * g ξ j = ∑ ξ, ∑ k, ∑ j, δ k ξ j * g ξ j := by
            simp only [Finset.sum_mul]; exact Finset.sum_congr rfl fun ξ _ => Finset.sum_comm
        _ = ∑ k, ∑ ξ, ∑ j, δ k ξ j * g ξ j := Finset.sum_comm
        _ = ∑ k, g (lab k).2 (lab k).1 := Finset.sum_congr rfl fun k _ => delta_sum (lab k) g
    have hsumδ' : ∀ (g : Fin M → Fin v → ℤ), ∑ ξ, ∑ j, (∑ k, δ' k ξ j) * g ξ j =
        ∑ k, g (lab' k).2 (lab' k).1 := by
      intro g
      calc ∑ ξ, ∑ j, (∑ k, δ' k ξ j) * g ξ j = ∑ ξ, ∑ k, ∑ j, δ' k ξ j * g ξ j := by
            simp only [Finset.sum_mul]; exact Finset.sum_congr rfl fun ξ _ => Finset.sum_comm
        _ = ∑ k, ∑ ξ, ∑ j, δ' k ξ j * g ξ j := Finset.sum_comm
        _ = ∑ k, g (lab' k).2 (lab' k).1 := Finset.sum_congr rfl fun k _ => delta_sum (lab' k) g
    have hssum : ssum f c = ∑ k, f (lab k).1 (lab k).2 - ∑ k, f (lab' k).1 (lab' k).2 := by
      unfold ssum
      simp only [c, sub_mul, Finset.sum_sub_distrib]
      rw [hsumδ (fun ξ j => f j ξ), hsumδ' (fun ξ j => f j ξ)]
    have hbnd : Bnd w c := by
      constructor
      · calc ∑ ξ, ∑ j, max (c ξ j) 0 ≤ ∑ ξ, ∑ j, (∑ k, δ k ξ j) * (fun _ _ => (1 : ℤ)) ξ j := by
              refine Finset.sum_le_sum fun ξ _ => Finset.sum_le_sum fun j _ => ?_
              simp only [mul_one]
              refine max_le ?_ (Finset.sum_nonneg fun k _ => hδ0 k ξ j)
              have := Finset.sum_nonneg (s := Finset.univ) fun k _ => hδ0' k ξ j
              simp only [c]; linarith
          _ = w := by rw [hsumδ]; simp
      · calc ∑ ξ, ∑ j, max (-c ξ j) 0 ≤ ∑ ξ, ∑ j, (∑ k, δ' k ξ j) * (fun _ _ => (1 : ℤ)) ξ j := by
              refine Finset.sum_le_sum fun ξ _ => Finset.sum_le_sum fun j _ => ?_
              simp only [mul_one]
              refine max_le ?_ (Finset.sum_nonneg fun k _ => hδ0' k ξ j)
              have := Finset.sum_nonneg (s := Finset.univ) fun k _ => hδ0 k ξ j
              simp only [c]; linarith
          _ = w := by rw [hsumδ']; simp
    have hsupp : (supp c).card ≤ 2 * w := by
      have hsub : supp c ⊆ Finset.univ.image (fun k => (lab k).2) ∪
          Finset.univ.image (fun k => (lab' k).2) := by
        intro ξ hξ
        by_contra hn
        rw [Finset.mem_union, not_or] at hn
        apply (Finset.mem_filter.1 hξ).2
        funext j
        have h1 : ∀ k, δ k ξ j = 0 := fun k => by
          simp only [δ]; split_ifs with he
          · exact absurd (Finset.mem_image.2 ⟨k, Finset.mem_univ _, by rw [he]⟩) hn.1
          · rfl
        have h2 : ∀ k, δ' k ξ j = 0 := fun k => by
          simp only [δ']; split_ifs with he
          · exact absurd (Finset.mem_image.2 ⟨k, Finset.mem_univ _, by rw [he]⟩) hn.2
          · rfl
        simp [c, h1, h2]
      refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
      have h1 := Finset.card_image_le (s := (Finset.univ : Finset (Fin w)))
        (f := fun k => (lab k).2)
      have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin w)))
        (f := fun k => (lab' k).2)
      simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
      omega
    obtain ⟨p, hpQ, hp⟩ := hsep c hbnd hsupp
    have hxs : ∀ k, (xs k : ℤ) ≡ f (lab k).1 (lab k).2 [ZMOD M] := fun k => by
      rw [← hlab k, henc]; exact Int.mod_modEq _ _
    have hys : ∀ k, (ys k : ℤ) ≡ f (lab' k).1 (lab' k).2 [ZMOD M] := fun k => by
      rw [← hlab' k, henc]; exact Int.mod_modEq _ _
    have hsx : (M : ℤ) ∣ (∑ k, (xs k : ℤ)) - ∑ k, f (lab k).1 (lab k).2 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun k _ => (hxs k).symm.dvd
    have hsy : (M : ℤ) ∣ (∑ k, (ys k : ℤ)) - ∑ k, f (lab' k).1 (lab' k).2 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun k _ => (hys k).symm.dvd
    have hpt : (p : ℤ) ∣ t := by
      have h1 := (hMQ p hpQ).trans hcong.symm.dvd
      have h2 := (hMQ p hpQ).trans hsx
      have h3 := (hMQ p hpQ).trans hsy
      rw [hssum] at hp
      have := dvd_sub (dvd_add (dvd_sub h2 h3) hp) h1
      convert this using 1; ring
    have := Int.le_of_dvd (by omega) hpt
    have := (hQ p hpQ).2
    omega

end GrekosOrderGrowth

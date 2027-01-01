import Conjectures.StickySubgroups.Affine
import Conjectures.StickySubgroups.Tree
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Lemma 3: the local data

The group `A` of `Affine.lean` with its action on the boxes satisfies Lemma 3 of the written proof,
and therefore gives an element `localData p` of `Data p`.
-/

namespace StickySubgroups

open Filter Topology WithZero Pointwise

variable {p : ℕ} [Fact p.Prime]

namespace AA

/-! ### `A` is a t.d.l.c. group -/

instance : T2Space (AA p) := homeo.symm.t2Space

theorem isClopen_ball (x : KK p) (n : ℤ) : IsClopen {y : KK p | vv (y - x) ≤ exp (-n)} := by
  have h0 : IsOpen {y : KK p | vv (y - x) ≤ exp (-n)} :=
    (isOpen_ball n).preimage (continuous_id.sub continuous_const)
  refine ⟨⟨isOpen_iff_mem_nhds.2 fun z hz => ?_⟩, h0⟩
  have h1 : IsOpen {y : KK p | vv (y - z) ≤ exp (-n)} :=
    (isOpen_ball n).preimage (continuous_id.sub continuous_const)
  refine mem_of_superset (h1.mem_nhds (by simp)) fun y hy hy' => hz ?_
  change vv (z - x) ≤ _
  rw [show z - x = (y - x) - (y - z) by ring]
  exact (Valuation.map_sub _ _ _).trans (max_le hy' hy)

instance : TotallyDisconnectedSpace (KK p) := by
  refine ⟨fun s _ hs x hx y hy => ?_⟩
  by_contra hne
  have h : ∃ n : ℕ, ¬vv (y - x) ≤ exp (-(n : ℤ)) := by
    by_contra! h
    exact hne (sub_eq_zero.1 (eq_zero_of_vv h)).symm
  obtain ⟨n, hn⟩ := h
  exact hn (hs.subset_isClopen (isClopen_ball x n) ⟨x, hx, by simp⟩ hy)

instance : TotallyDisconnectedSpace (AA p) := homeo.symm.totallyDisconnectedSpace

/-! ### Elements of `A` -/

/-- The homomorphism from `A` to the permutations of the coordinates. -/
def perm : AA p →* Equiv.Perm (Fin 3) where
  toFun g := g.π.σ
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The permutation matrices. -/
noncomputable def pe (σ : Equiv.Perm (Fin 3)) : AA p := ⟨0, ⟨σ, 0, rfl⟩, 0⟩

/-- The translations. -/
noncomputable def tr (b : K3 p) : AA p := da 0 rfl b

/-- The diagonal matrices. -/
noncomputable def di (k : Fin 3 → ℤ) (hk : k 0 + k 1 + k 2 = 0) : AA p := da k hk 0

theorem da_eq (k : Fin 3 → ℤ) (hk : k 0 + k 1 + k 2 = 0) (b : K3 p) : da k hk b = tr b * di k hk :=
  ext4 (add_zero _).symm (one_mul _).symm (fun i => by simp [da, tr, di])
    (fun i => by simp [da, tr, di, act])

theorem eq_mul (g : AA p) (h : g.a = 0) : g = tr g.b * (di g.π.k g.π.sum_k * pe g.π.σ) :=
  ext4 (by simp [h, da, tr, di, pe]) (by simp [da, tr, di, pe])
    (fun i => by simp [da, tr, di, pe]) (fun i => by simp [da, tr, di, pe, act])

theorem tr_add (b c : K3 p) : tr (b + c) = tr b * tr c :=
  ext4 (add_zero _).symm (one_mul _).symm (fun i => by simp [da, tr])
    (fun i => by simp [da, tr, act, uu_zero, tt_zero, add_comm])

theorem tr_zero : tr (0 : K3 p) = 1 := rfl

theorem di_add (k l : Fin 3 → ℤ) (hk : k 0 + k 1 + k 2 = 0) (hl : l 0 + l 1 + l 2 = 0) :
    (di (k + l) (by simp only [Pi.add_apply]; omega) : AA p) = di k hk * di l hl :=
  ext4 (add_zero _).symm (one_mul _).symm (fun i => by simp [da, di])
    (fun i => by simp [da, di, act])

theorem di_conj_tr (k : Fin 3 → ℤ) (hk : k 0 + k 1 + k 2 = 0) (b : K3 p) :
    di k hk * tr b * (di k hk)⁻¹ = tr fun i => tt (k i) * b i := by
  rw [mul_inv_eq_iff_eq_mul]
  refine ext4 rfl rfl (fun i => by simp [da, di, tr]) fun i => ?_
  simp [da, di, tr, act, uu_zero]

theorem di_conj_pe (k : Fin 3 → ℤ) (hk : k 0 + k 1 + k 2 = 0) (σ : Equiv.Perm (Fin 3)) :
    (di k hk * pe σ * (di k hk)⁻¹ * (pe σ)⁻¹ : AA p) =
      di (fun i => k i - k (σ⁻¹ i)) (by have := sum_perm σ⁻¹ k; omega) := by
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  refine ext4 (by simp [da, di, pe]) (by simp [da, di, pe]) (fun i => by simp [da, di, pe])
    fun i => by simp [da, di, pe, act]

/-! ### Lemma 3(a) -/

/-- The stabiliser of a box is open. -/
theorem isOpen_stabilizer (s : Box p) : IsOpen (MulAction.stabilizer (AA p) s : Set (AA p)) := by
  obtain ⟨k, hk, b, rfl⟩ := exists_bx s
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have h1 : IsOpen {g : AA p | g.π = (1 : AA p).π} := (isOpen_discrete {(1 : AA p).π}).preimage
    continuous_π
  have h2 : ∀ i, IsOpen {g : AA p | vv (g.act b i - b i) ≤ exp (-k i)} := fun i => by
    have h3 : Continuous fun g : AA p => g.act b i - b i :=
      ((continuous_apply i).comp
        (continuous_act_uncurry.comp (continuous_id.prodMk continuous_const))).sub
        continuous_const
    exact (isOpen_ball (k i)).preimage h3
  refine mem_of_superset ((h1.inter (isOpen_iInter_of_finite h2)).mem_nhds
    ⟨rfl, Set.mem_iInter.2 fun i => ?_⟩) ?_
  · change vv ((1 : AA p).act b i - b i) ≤ _
    rw [act_one]; simp
  · rintro g ⟨hg, hg'⟩
    refine MulAction.mem_stabilizer_iff.2 ((smul_bx_eq_iff g k hk b).2
      ⟨fun i => ?_, fun i => Set.mem_iInter.1 hg' i⟩)
    have hg : g.π = (1 : AA p).π := hg
    rw [hg]; simp

/-- `P` is compact. -/
theorem isCompact_P : IsCompact (MulAction.stabilizer (AA p) (o : Box p) : Set (AA p)) := by
  have h1 : IsCompact {π : Mon | π.k = 0} := by
    refine Set.Finite.isCompact ((Set.finite_univ (α := Equiv.Perm (Fin 3))).of_injOn
      (f := Mon.σ) (fun _ _ => Set.mem_univ _) fun x hx y hy h => Mon.ext h ?_)
    exact (show x.k = 0 from hx).trans (show y.k = 0 from hy).symm
  have h2 : IsCompact (o3 : Set (K3 p)) := by
    convert isCompact_univ_pi (X := fun _ : Fin 3 => KK p) fun _ => isCompact_integers (p := p)
    ext v; simp [o3]
  have h3 := homeo.isCompact_preimage.2
    ((isCompact_univ (X := ℤ_[p])).prod (h1.prod h2))
  convert h3 using 1
  ext g
  exact mem_P.trans ⟨fun h => ⟨trivial, h.1, h.2⟩, fun h => ⟨h.2.1, h.2.2⟩⟩

instance : LocallyCompactSpace (AA p) :=
  isCompact_P.locallyCompactSpace_of_mem_nhds_of_group
    ((isOpen_stabilizer o).mem_nhds (one_mem _))

/-- The element `μ ^ a : v ↦ u ^ a v`. -/
noncomputable def mua (a : ℤ_[p]) : AA p := ⟨a, ⟨1, 0, rfl⟩, 0⟩

theorem mua_smul (a : ℤ_[p]) (v : K3 p) : mua a • v = uu a • v := by
  funext i; rw [smul_apply]; simp [mua, tt_zero]

theorem mua_mem (a : ℤ_[p]) : mua a ∈ MulAction.stabilizer (AA p) (o : Box p) :=
  mem_P.2 ⟨rfl, fun i => by simp [mua]⟩

theorem mua_pow (n : ℕ) : (mua 1 : AA p) ^ n = mua (n : ℤ_[p]) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero]; rfl
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    exact ext4 rfl rfl (fun i => by simp [mua]) fun i => by simp [mua, act]

theorem trans (s s' : Box p) : ∃ q : AA p, kap q = 1 ∧ q • s = s' := by
  obtain ⟨k, hk, b, rfl⟩ := exists_bx s
  obtain ⟨l, hl, c, rfl⟩ := exists_bx s'
  have h : ∀ k hk b, (da k hk b : AA p) ∈ (kap : AA p →* _).ker := fun _ _ _ => mem_ker_kap.2 rfl
  refine ⟨da l hl c * (da k hk b)⁻¹, mul_mem (h _ _ _) (inv_mem (h _ _ _)), ?_⟩
  rw [mul_smul, ← da_smul_o k hk b, inv_smul_smul, da_smul_o]

/-- The orbits of `P` on the boxes are finite. -/
theorem orbit_finite (s : Box p) :
    (MulAction.orbit (MulAction.stabilizer (AA p) (o : Box p)) s).Finite := by
  have : CompactSpace (MulAction.stabilizer (AA p) (o : Box p)) :=
    isCompact_iff_compactSpace.1 isCompact_P
  have h : IsLocallyConstant fun q : MulAction.stabilizer (AA p) (o : Box p) => q • s := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun q => ?_
    have h1 : Continuous fun r : MulAction.stabilizer (AA p) (o : Box p) => (q⁻¹ * r : AA p) :=
      continuous_const.mul continuous_subtype_val
    refine mem_of_superset (((isOpen_stabilizer s).preimage h1).mem_nhds (by simp)) fun r hr => ?_
    have h2 : ((q : AA p)⁻¹ * r) • s = s := hr
    rw [mul_smul, inv_smul_eq_iff] at h2
    exact h2
  exact h.range_finite

/-! ### Countably many boxes -/

instance : Countable (Box p) := by
  let f : {k : Fin 3 → ℤ // k 0 + k 1 + k 2 = 0} × (Fin 3 → ℤ × Polynomial (ZMod p)) → Box p :=
    fun q => bx q.1.1 q.1.2 fun i => dd (q.2 i)
  have hf : Function.Surjective f := fun s => by
    obtain ⟨k, hk, b, rfl⟩ := exists_bx s
    choose q hq using fun i => exists_dd (b i) (k i)
    exact ⟨(⟨k, hk⟩, q), Subtype.ext (box_eq_iff.2 ⟨rfl, hq⟩).symm⟩
  exact hf.countable

/-- For fixed `k`, a sequence of distinct boxes. -/
noncomputable def sq (k : Fin 3 → ℤ) (hk : k 0 + k 1 + k 2 = 0) (n : ℕ) : Box p :=
  bx k hk fun _ => tt (-((n : ℤ) + |k 0|))

theorem vv_tt_sub {m n : ℤ} (h : m < n) : vv (tt (-n) - tt (-m) : KK p) = exp n := by
  have h1 : vv (tt (-m) : KK p) < vv (tt (-n) : KK p) := by
    rw [vv_tt, vv_tt, neg_neg, neg_neg]; exact exp_lt_exp.2 h
  exact (Valuation.map_sub_eq_of_lt_left _ h1).trans (by rw [← vv, vv_tt, neg_neg])

theorem sq_injective (k : Fin 3 → ℤ) (hk : k 0 + k 1 + k 2 = 0) :
    Function.Injective (sq k hk : ℕ → Box p) := by
  have h : ∀ m n : ℕ, m < n → sq k hk n ≠ (sq k hk m : Box p) := fun m n hmn he => by
    have h1 := (box_eq_iff.1 (congrArg Subtype.val he)).2 0
    rw [vv_tt_sub (by omega), exp_le_exp] at h1
    have := neg_abs_le (k 0)
    omega
  intro m n he
  rcases lt_trichotomy m n with h1 | h1 | h1
  · exact absurd he.symm (h _ _ h1)
  · exact h1
  · exact absurd he (h _ _ h1)

instance : Infinite (Box p) := Infinite.of_injective _ (sq_injective 0 rfl)

/-! ### Lemma 3(b) -/

/-- An element of `A` that fixes all but finitely many boxes is trivial. -/
theorem rigid (g : AA p) (hg : {s : Box p | g • s ≠ s}.Finite) : g = 1 := by
  have h0 : ∀ k hk, ∃ N : ℕ, ∀ n ≥ N, g • sq k hk n = sq k hk n := fun k hk => by
    have h1 := hg.preimage (sq_injective (p := p) k hk).injOn
    obtain ⟨N, hN⟩ := h1.bddAbove
    refine ⟨N + 1, fun n hn => ?_⟩
    by_contra h
    have := hN h
    omega
  have hk : ∀ k : Fin 3 → ℤ, k 0 + k 1 + k 2 = 0 → ∀ i, g.π.k i + k (g.π.σ⁻¹ i) = k i := by
    intro k hk
    obtain ⟨N, hN⟩ := h0 k hk
    exact ((smul_bx_eq_iff _ _ _ _).1 (hN N le_rfl)).1
  have h1 : ∀ i, g.π.k i = 0 := fun i => by simpa using hk 0 rfl i
  have h2 : g.π.σ = 1 := by
    refine inv_injective (Equiv.ext fun i => ?_)
    have h3 := hk ![1, 0, -1] rfl i
    rw [h1, zero_add] at h3
    generalize g.π.σ⁻¹ i = j at h3
    fin_cases i <;> fin_cases j <;> simp_all
  have h3 : ∀ (k : Fin 3 → ℤ), k 0 + k 1 + k 2 = 0 → ∃ N : ℕ, ∀ n ≥ N, ∀ i,
      vv ((uu g.a - 1) * tt (-((n : ℤ) + |k 0|)) + g.b i) ≤ exp (-k i) := by
    intro k hk
    obtain ⟨N, hN⟩ := h0 k hk
    refine ⟨N, fun n hn i => ?_⟩
    have h4 := ((smul_bx_eq_iff _ _ _ _).1 (hN n hn)).2 i
    rw [smul_apply, h1, tt_zero] at h4
    convert h4 using 2
    ring
  have h4 : uu g.a - 1 = 0 := by
    obtain ⟨N, hN⟩ := h3 0 rfl
    refine eq_zero_of_vv fun n => ?_
    have h5 := hN (N + n) (by omega) 0
    have h6 := hN (N + n + (N + n + 1)) (by omega) 0
    have h7 := (Valuation.map_sub (Valued.v (R := KK p)) _ _).trans (max_le h6 h5)
    set m : ℤ := ((N + n : ℕ) : ℤ)
    have e : (uu g.a - 1) * tt (-(((N + n + (N + n + 1) : ℕ) : ℤ) + |(0 : Fin 3 → ℤ) 0|)) +
        g.b 0 - ((uu g.a - 1) * tt (-(((N + n : ℕ) : ℤ) + |(0 : Fin 3 → ℤ) 0|)) + g.b 0) =
        (uu g.a - 1) * (tt (-(2 * m + 1)) - tt (-m)) := by
      rw [show ((N + n + (N + n + 1) : ℕ) : ℤ) = 2 * m + 1 by simp only [m]; push_cast; ring]
      simp only [Pi.zero_apply, abs_zero, add_zero]
      ring
    have h8 : vv ((uu g.a - 1) * (tt (-(2 * m + 1)) - tt (-m))) ≤ exp (-(0 : ℤ)) := by
      rw [← e]; exact h7
    have h9 : vv ((uu g.a - 1) * (tt (-(2 * m + 1)) - tt (-m))) =
        vv (tt (-(2 * m + 1)) * (uu g.a - 1)) := by
      have h10 := vv_tt_sub (p := p) (m := m) (n := 2 * m + 1) (by omega)
      rw [vv, map_mul, vv, map_mul, ← vv, ← vv, h10, ← vv, vv_tt, neg_neg, mul_comm]
    rw [h9, vv_tt_mul] at h8
    refine h8.trans (exp_le_exp.2 ?_)
    omega
  have h5 : ∀ i, g.b i = 0 := fun i => eq_zero_of_vv fun n => by
    have h6 : ∃ k : Fin 3 → ℤ, k 0 + k 1 + k 2 = 0 ∧ k i = n := by
      fin_cases i
      exacts [⟨![n, -n, 0], by simp, rfl⟩, ⟨![-n, n, 0], by simp, rfl⟩,
        ⟨![-n, 0, n], by simp, rfl⟩]
    obtain ⟨k, hk, hkn⟩ := h6
    obtain ⟨N, hN⟩ := h3 k hk
    have := hN N le_rfl i
    rwa [h4, zero_mul, zero_add, hkn] at this
  exact ext4 (eq_zero_of_uu (sub_eq_zero.1 h4)) h2 h1 h5

/-! ### Lemma 3(c) -/

/-- `P₀`. -/
noncomputable abbrev P0 : Subgroup (AA p) :=
  MulAction.stabilizer (AA p) (o : Box p) ⊓ (kap : AA p →* _).ker

theorem mem_P0 {g : AA p} : g ∈ P0 ↔ (g.π.k = 0 ∧ g.b ∈ o3) ∧ g.a = 0 :=
  and_congr mem_P mem_ker_kap

theorem pe_mem_P0 (σ : Equiv.Perm (Fin 3)) : (pe σ : AA p) ∈ P0 :=
  mem_P0.2 ⟨⟨rfl, fun i => by simp [pe]⟩, rfl⟩

theorem tr_mem_P0 {b : K3 p} (hb : b ∈ o3) : tr b ∈ P0 := mem_P0.2 ⟨⟨rfl, hb⟩, rfl⟩

/-- The matrix `diag(t, t⁻¹, 1)`. -/
noncomputable def d1 : AA p := di ![1, -1, 0] rfl

/-- The matrix `diag(1, t, t⁻¹)`. -/
noncomputable def d2 : AA p := di ![0, 1, -1] rfl

theorem ker_le {N : Subgroup (AA p)} (h0 : P0 ≤ N) (h1 : d1 ∈ N) (h2 : d2 ∈ N) :
    (kap : AA p →* _).ker ≤ N := by
  have hpow : ∀ (k : Fin 3 → ℤ) (hk : k 0 + k 1 + k 2 = 0), (di k hk : AA p) ∈ N →
      ∀ n : ℤ, di (n • k) (by simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, hk, mul_zero]) ∈
        N := by
    intro k hk h
    have hnat : ∀ n : ℕ, di ((n : ℤ) • k)
        (by simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, hk, mul_zero]) ∈ N := by
      intro n
      induction n with
      | zero =>
        have e : (di (((0 : ℕ) : ℤ) • k)
            (by simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, hk, mul_zero]) : AA p) = 1 :=
          ext4 rfl rfl (fun i => by simp [di, da]) fun i => rfl
        rw [e]; exact one_mem _
      | succ n ih =>
        have := mul_mem ih h
        rw [← di_add] at this
        convert this using 2
        push_cast
        rw [add_smul, one_smul]
    intro n
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · exact hnat m
    · have e : (di ((-(m : ℤ)) • k)
          (by simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, hk, mul_zero]) : AA p) =
          (di ((m : ℤ) • k)
            (by simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, hk, mul_zero]))⁻¹ :=
        eq_inv_of_mul_eq_one_left (ext4 (by simp [di, da]) (by simp [di, da])
          (fun i => by simp [di, da]) fun i => by simp [di, da, act])
      rw [e]; exact inv_mem (hnat m)
  have hdi : ∀ (k : Fin 3 → ℤ) (hk : k 0 + k 1 + k 2 = 0), di k hk ∈ N := by
    intro k hk
    have h3 := mul_mem (hpow _ rfl h1 (k 0)) (hpow _ rfl h2 (k 0 + k 1))
    rw [← di_add] at h3
    convert h3 using 2
    funext i
    fin_cases i
    · simp
    · simp
    · simp; omega
  have htr : ∀ (i : Fin 3) (x : KK p), tr (Pi.single i x) ∈ N := by
    intro i x
    obtain ⟨n, hn⟩ : ∃ n : ℕ, vv x ≤ exp (n : ℤ) := by
      refine ⟨(log (vv x)).toNat, le_exp_of_log_le ?_⟩
      omega
    have h6 : ∃ k : Fin 3 → ℤ, k 0 + k 1 + k 2 = 0 ∧ k i = -n := by
      fin_cases i
      exacts [⟨![-n, n, 0], by simp, rfl⟩, ⟨![n, -n, 0], by simp, rfl⟩,
        ⟨![n, 0, -n], by simp, rfl⟩]
    obtain ⟨k, hk, hkn⟩ := h6
    have h7 : (Pi.single i (tt n * x) : K3 p) ∈ o3 := fun j => by
      by_cases hj : j = i
      · subst hj
        rw [Pi.single_eq_same]
        have := (vv_tt_mul (n : ℤ) x (m := 0)).2 (by simpa using hn)
        simpa using this
      · rw [Pi.single_eq_of_ne hj]; simp
    have h8 := mul_mem (mul_mem (hdi k hk) (h0 (tr_mem_P0 h7))) (inv_mem (hdi k hk))
    rw [di_conj_tr] at h8
    convert h8 using 2
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Pi.single_eq_same, Pi.single_eq_same, ← mul_assoc, hkn, ← tt_add, neg_add_cancel,
        tt_zero, one_mul]
    · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, mul_zero]
  intro g hg
  rw [eq_mul g (mem_ker_kap.1 hg)]
  refine mul_mem ?_ (mul_mem (hdi _ _) (h0 (pe_mem_P0 _)))
  have e : g.b = Pi.single 0 (g.b 0) + Pi.single 1 (g.b 1) + Pi.single 2 (g.b 2) := by
    funext i; fin_cases i <;> simp
  rw [e, tr_add, tr_add]
  exact mul_mem (mul_mem (htr _ _) (htr _ _)) (htr _ _)

/-- `A₀` is generated by `P₀` and a finite set. -/
theorem gen_fin : ∃ F : Finset (AA p),
    (kap : AA p →* _).ker = Subgroup.closure (((P0 : Subgroup (AA p)) : Set (AA p)) ∪ F) := by
  classical
  refine ⟨{d1, d2}, le_antisymm (ker_le ?_ ?_ ?_) ((Subgroup.closure_le _).2 ?_)⟩
  · exact fun g hg => Subgroup.subset_closure (Or.inl hg)
  · exact Subgroup.subset_closure (Or.inr (by simp))
  · exact Subgroup.subset_closure (Or.inr (by simp))
  · rintro g (hg | hg)
    · exact hg.2
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl <;> exact mem_ker_kap.2 rfl

/-- `A₀` is generated by the conjugates of `P₀` in `A₀`. -/
theorem gen_conj : Subgroup.normalClosure
    (((MulAction.stabilizer (AA p) (o : Box p)).subgroupOf (kap : AA p →* _).ker :
      Subgroup (kap : AA p →* _).ker) : Set (kap : AA p →* _).ker) = ⊤ := by
  set M := Subgroup.normalClosure
    (((MulAction.stabilizer (AA p) (o : Box p)).subgroupOf (kap : AA p →* _).ker :
      Subgroup (kap : AA p →* _).ker) : Set (kap : AA p →* _).ker) with hM
  have h0 : ∀ q : (kap : AA p →* _).ker, (q : AA p) ∈ P0 → q ∈ M := fun q hq =>
    Subgroup.subset_normalClosure hq.1
  have hcomm : ∀ (k : Fin 3 → ℤ) (hk : k 0 + k 1 + k 2 = 0) (σ : Equiv.Perm (Fin 3)),
      di (fun i => k i - k (σ⁻¹ i)) (by have := sum_perm σ⁻¹ k; omega) ∈
        M.map (kap : AA p →* _).ker.subtype := by
    intro k hk σ
    let d : (kap : AA p →* _).ker := ⟨di k hk, mem_ker_kap.2 rfl⟩
    let q : (kap : AA p →* _).ker := ⟨pe σ, mem_ker_kap.2 rfl⟩
    have hq : q ∈ M := h0 q (pe_mem_P0 σ)
    exact ⟨d * q * d⁻¹ * q⁻¹,
      mul_mem (Subgroup.normalClosure_normal.conj_mem q hq d) (inv_mem hq),
      di_conj_pe k hk σ⟩
  have h : (kap : AA p →* _).ker ≤ M.map (kap : AA p →* _).ker.subtype := by
    refine ker_le (fun g hg => ⟨⟨g, hg.2⟩, h0 _ hg, rfl⟩) ?_ ?_
    · have h1 := hcomm ![1, 0, -1] rfl (Equiv.swap 0 1)
      convert h1 using 1
      refine ext4 rfl rfl (fun i => ?_) fun i => rfl
      change (![1, -1, 0] : Fin 3 → ℤ) i = ![1, 0, -1] i - ![1, 0, -1] ((Equiv.swap 0 1)⁻¹ i)
      revert i; decide
    · have h1 := hcomm ![-1, 1, 0] rfl (Equiv.swap 1 2)
      convert h1 using 1
      refine ext4 rfl rfl (fun i => ?_) fun i => rfl
      change (![0, 1, -1] : Fin 3 → ℤ) i = ![-1, 1, 0] i - ![-1, 1, 0] ((Equiv.swap 1 2)⁻¹ i)
      revert i; decide
  refine eq_top_iff.2 fun q _ => ?_
  obtain ⟨r, hr, he⟩ := h q.2
  rwa [← Subtype.ext he]

/-! ### Lemma 3(d) -/

theorem p_nsmul (b : K3 p) : p • b = 0 := by
  have h : ((p : ℕ) : KK p) = 0 := by
    rw [← map_natCast (HahnSeries.C : ZMod p →+* KK p), CharP.cast_eq_zero, map_zero]
  funext i
  rw [Pi.smul_apply, nsmul_eq_mul, h, zero_mul, Pi.zero_apply]

/-- Every element of `P₀` has finite order. -/
theorem isOfFinOrder_of_mem_P0 {g : AA p} (hg : g ∈ P0) : IsOfFinOrder g := by
  have h1 := mem_P0.1 (pow_mem hg 6)
  have h2 : (g ^ 6).π.σ = 1 := by
    have h3 : (g ^ 6).π.σ = perm g ^ 6 := map_pow perm g 6
    have h4 : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by rw [Fintype.card_perm]; rfl
    rw [h3, ← h4, pow_card_eq_one]
  have h3 : g ^ 6 = tr (g ^ 6).b := ext4 h1.2 h2 (fun i => congrFun h1.1.1 i) fun i => rfl
  have h4 : ∀ (n : ℕ) (b : K3 p), tr b ^ n = tr (n • b) := fun n b => by
    induction n with
    | zero => rw [pow_zero, zero_smul, tr_zero]
    | succ n ih => rw [pow_succ, ih, ← tr_add, succ_nsmul]
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨6 * p, mul_pos (by norm_num) (Fact.out : p.Prime).pos, ?_⟩
  rw [pow_mul, h3, h4, p_nsmul, tr_zero]

/-- Every element of finite order of `A` lies in `A₀`. -/
theorem mem_ker_of_isOfFinOrder {g : AA p} (hg : IsOfFinOrder g) : g ∈ (kap : AA p →* _).ker := by
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 hg
  have h1 : n • g.a = 0 := by
    have h2 : kap g ^ n = 1 := by rw [← map_pow, h, map_one]
    exact congrArg Multiplicative.toAdd h2
  exact mem_ker_kap.2 ((smul_eq_zero.1 h1).resolve_left hn.ne')

end AA

open AA in
/-- The local data of Section 2 of the written proof. -/
noncomputable def localData (p : ℕ) [Fact p.Prime] : Data p where
  A := AA p
  B := Box p
  o := o
  κ := kap
  κ_cont := continuous_kap
  stab_open := isOpen_stabilizer
  P_compact := isCompact_P
  P_surj a := ⟨mua a.toAdd, mua_mem _, rfl⟩
  trans := AA.trans
  orbit_fin := orbit_finite
  rigid := rigid
  gen_fin := gen_fin
  gen_conj := gen_conj
  P0_ne h := by
    have h1 : (pe (Equiv.swap 0 1) : AA p) = 1 := Subgroup.mem_bot.1 (h ▸ pe_mem_P0 _)
    have h2 : Equiv.swap (0 : Fin 3) 1 = 1 := congrArg (fun g : AA p => g.π.σ) h1
    exact absurd h2 (by decide)
  μ := mua 1
  μ_mem := mua_mem 1
  κ_μ := rfl

/-- `μ ^ (p ^ m) → 1` in `A`. -/
theorem tendsto_μ (p : ℕ) [Fact p.Prime] :
    Tendsto (fun m : ℕ => (localData p).μ ^ p ^ m) atTop (𝓝 1) := by
  have h1 : Continuous (AA.mua : ℤ_[p] → AA p) :=
    AA.continuous_mk continuous_id continuous_const continuous_const
  have h2 : Tendsto (fun m : ℕ => ((p ^ m : ℕ) : ℤ_[p])) atTop (𝓝 0) := by
    have h3 : ‖(p : ℤ_[p])‖ < 1 := by
      rw [PadicInt.norm_p]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    simpa using tendsto_pow_atTop_nhds_zero_of_norm_lt_one h3
  exact ((h1.tendsto 0).comp h2).congr fun m => (AA.mua_pow _).symm

end StickySubgroups

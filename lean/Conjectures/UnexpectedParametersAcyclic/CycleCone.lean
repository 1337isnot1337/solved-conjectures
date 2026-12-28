import Mathlib.Data.ZMod.Basic
import Conjectures.UnexpectedParametersAcyclic.Cones

/-!
# The cone over a cycle
-/

namespace UnexpectedParametersAcyclic

open Finset MvPolynomial HollebenSkeletonQuestions

/-- The cycle with the vertices `0, 1, …, n - 1` in this order. -/
def cycle (n : ℕ) : PreAbstractSimplicialComplex (ZMod n) where
  faces := {t | t.Nonempty ∧ ∃ i, t ⊆ {i, i + 1}}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ hts ht => ⟨ht, hs.2.imp fun _ h => hts.trans h⟩⟩

/-- The cone over the cycle with `n` vertices. -/
abbrev cycleCone (n : ℕ) : PreAbstractSimplicialComplex (Unit ⊕ ZMod n) :=
  join (⊤ : PreAbstractSimplicialComplex Unit) (cycle n)

variable {n : ℕ}

theorem isFace_cycle {t : Finset (ZMod n)} : IsFace (cycle n) t ↔ ∃ i, t ⊆ {i, i + 1} := by
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simp [IsFace]
  · exact ⟨fun h => (h.resolve_left ht.ne_empty).2, fun h => .inr ⟨ht, h⟩⟩

theorem isFace_cycleCone {t : Finset (Unit ⊕ ZMod n)} :
    IsFace (cycleCone n) t ↔ ∃ i, t.toRight ⊆ {i, i + 1} := by
  rw [isFace_join, isFace_cycle]
  refine and_iff_right ?_
  rcases t.toLeft.eq_empty_or_nonempty with h | h
  · exact .inl h
  · exact .inr h

theorem natCast_ne_natCast {a b : ℕ} (ha : a < n) (hb : b < n) (h : a ≠ b) :
    (a : ZMod n) ≠ b := fun e => by
  have := (ZMod.natCast_eq_natCast_iff' a b n).mp e
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact h this

theorem add_one_ne (hn : 3 ≤ n) (i : ZMod n) : i + 1 ≠ i := fun h => by
  have := natCast_ne_natCast (n := n) (a := 1) (b := 0) (by omega) (by omega) one_ne_zero
  push_cast at this
  exact this (by simpa using h)

theorem add_two_ne (hn : 3 ≤ n) (i : ZMod n) : i + 1 + 1 ≠ i := fun h => by
  have := natCast_ne_natCast (n := n) (a := 2) (b := 0) (by omega) (by omega) two_ne_zero
  push_cast at this
  refine this ?_
  rw [add_assoc] at h
  have h2 : (1 : ZMod n) + 1 = 0 := by simpa using h
  rw [← h2]; norm_num

/-! ### Homology -/

theorem cmUpTo_one {V K : Type*} [Fintype V] [DecidableEq V] [Field K] {ε : V → Finset V → K}
    (hε : Inc ε) {D : Set (Finset V)} {v : V} (hv : {v} ∈ D) : CMUpTo ε D 1 := by
  intro σ _ j hj
  obtain rfl : j = 0 := by omega
  obtain rfl : σ = ∅ := card_eq_zero.mp (by omega)
  exact exactAt_zero hε (v := v) ⟨disjoint_empty_right _, by simpa using hv⟩

/-- The path with the vertices `0, …, k - 1`. -/
def pathFamily (n k : ℕ) : Set (Finset (Unit ⊕ ZMod n)) :=
  {t | ∃ i : ℕ, i + 1 < k ∧ t ⊆ {.inr (i : ZMod n), .inr ((i + 1 : ℕ) : ZMod n)}}

theorem down_pathFamily (k : ℕ) : Down (pathFamily n k) :=
  fun _ ⟨i, h1, h2⟩ _ h => ⟨i, h1, h.trans h2⟩

theorem cmUpTo_pathFamily [NeZero n] {K : Type*} [Field K]
    {ε : Unit ⊕ ZMod n → Finset (Unit ⊕ ZMod n) → K} (hε : Inc ε) {k : ℕ} (hk : 2 ≤ k)
    (hkn : k ≤ n) : CMUpTo ε (pathFamily n k) 2 := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine CMUpTo.cone hε (v := .inr ((0 : ℕ) : ZMod n)) ?_
      (cmUpTo_one hε (v := .inr ((1 : ℕ) : ZMod n)) ?_)
    · rintro t ⟨i, h1, h2⟩
      obtain rfl : i = 0 := by omega
      exact ⟨0, h1, insert_subset (mem_insert_self _ _) h2⟩
    · refine mem_lnk_singleton.mpr ⟨?_, 0, by omega, le_rfl⟩
      rw [mem_singleton, Sum.inr.injEq]
      exact natCast_ne_natCast (by omega) (by omega) (by omega)
  | succ k hk ih =>
    refine CMUpTo.of_del_lnk hε (down_pathFamily _) (v := .inr (k : ZMod n)) ?_
      (cmUpTo_one hε (v := .inr ((k - 1 : ℕ) : ZMod n)) ?_)
    · have : del (pathFamily n (k + 1)) (.inr (k : ZMod n)) = pathFamily n k := by
        ext t
        constructor
        · rintro ⟨⟨i, h1, h2⟩, h3⟩
          rcases Nat.lt_or_ge (i + 1) k with h | h
          · exact ⟨i, h, h2⟩
          · obtain rfl : k = i + 1 := by omega
            refine ⟨i - 1, by omega, fun x hx => ?_⟩
            rcases mem_insert.mp (h2 hx) with h | h
            · rw [show i - 1 + 1 = i by omega, h]; simp
            · rw [mem_singleton] at h
              exact absurd (h ▸ hx) h3
        · rintro ⟨i, h1, h2⟩
          refine ⟨⟨i, by omega, h2⟩, fun h => ?_⟩
          have := h2 h
          rw [mem_insert, mem_singleton, Sum.inr.injEq, Sum.inr.injEq] at this
          rcases this with h | h
          · exact natCast_ne_natCast (by omega) (by omega) (by omega) h
          · exact natCast_ne_natCast (by omega) (by omega) (by omega) h
      rw [this]
      exact ih (by omega)
    · refine mem_lnk_singleton.mpr ⟨?_, k - 1, by omega, ?_⟩
      · rw [mem_singleton, Sum.inr.injEq]
        exact natCast_ne_natCast (by omega) (by omega) (by omega)
      · rw [show k - 1 + 1 = k by omega, pair_comm]

theorem cohenMacaulay_cycleCone [NeZero n] (K : Type*) [Field K] (hn : 3 ≤ n) :
    CohenMacaulay K (cycleCone n) := by
  obtain ⟨ε, hε⟩ : ∃ ε : Unit ⊕ ZMod n → Finset (Unit ⊕ ZMod n) → K, Inc ε :=
    ⟨_, inc_orderSign (LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective)⟩
  rw [cohenMacaulay_iff hε]
  let D : Set (Finset (Unit ⊕ ZMod n)) := {t | ∃ i, t ⊆ {.inr i, .inr (i + 1)}}
  have hD : Down D := fun _ ⟨i, h⟩ _ hts => ⟨i, hts.trans h⟩
  have h1 : lnk (faces (cycleCone n)) {.inl ()} = D := by
    ext t
    rw [mem_lnk_singleton]
    simp only [faces, Set.mem_ofPred_eq, isFace_cycleCone, D]
    constructor
    · rintro ⟨h2, i, h3⟩
      refine ⟨i, fun x hx => ?_⟩
      rcases x with ⟨⟩ | j
      · exact absurd hx h2
      · have := h3 (mem_toRight.mpr (mem_insert_of_mem hx))
        simpa using this
    · rintro ⟨i, h⟩
      refine ⟨fun h2 => by simpa using h h2, i, fun j hj => ?_⟩
      have := mem_toRight.mp hj
      rw [mem_insert] at this
      simpa using h (this.resolve_left (by simp))
  have hcast : ((n - 1 : ℕ) : ZMod n) + 1 = 0 := by
    have : ((n - 1 + 1 : ℕ) : ZMod n) = 0 := by
      rw [show n - 1 + 1 = n by omega, ZMod.natCast_self]
    exact_mod_cast this
  have h2 : CMUpTo ε D 2 := by
    refine CMUpTo.of_del_lnk hε hD (v := .inr ((n - 1 : ℕ) : ZMod n)) ?_
      (cmUpTo_one hε (v := .inr (((n - 1 : ℕ) : ZMod n) + 1)) ?_)
    · have : del D (.inr ((n - 1 : ℕ) : ZMod n)) = pathFamily n (n - 1) := by
        ext t
        constructor
        · rintro ⟨⟨i, h2⟩, h3⟩
          obtain ⟨j, hj, rfl⟩ : ∃ j < n, (j : ZMod n) = i :=
            ⟨i.val, ZMod.val_lt i, ZMod.natCast_zmod_val i⟩
          rcases Nat.lt_or_ge (j + 1) (n - 1) with h | h
          · exact ⟨j, h, by push_cast; exact h2⟩
          rcases (by omega : j = n - 2 ∨ j = n - 1) with rfl | rfl
          · refine ⟨n - 3, by omega, fun x hx => ?_⟩
            rcases mem_insert.mp (h2 hx) with h | h
            · rw [show n - 3 + 1 = n - 2 by omega, h]; simp
            · rw [mem_singleton] at h
              refine absurd hx ?_
              rwa [h, show ((n - 2 : ℕ) : ZMod n) + 1 = ((n - 1 : ℕ) : ZMod n) by
                rw [show n - 1 = n - 2 + 1 by omega]; push_cast; rfl]
          · refine ⟨0, by omega, fun x hx => ?_⟩
            rcases mem_insert.mp (h2 hx) with h | h
            · exact absurd (h ▸ hx) h3
            · rw [mem_singleton, hcast] at h
              rw [h]; simp
        · rintro ⟨i, h1, h2⟩
          refine ⟨⟨i, by push_cast at h2; exact h2⟩, fun h => ?_⟩
          have := h2 h
          rw [mem_insert, mem_singleton, Sum.inr.injEq, Sum.inr.injEq] at this
          rcases this with h | h
          · exact natCast_ne_natCast (by omega) (by omega) (by omega) h
          · exact natCast_ne_natCast (by omega) (by omega) (by omega) h
      rw [this]
      exact cmUpTo_pathFamily hε (by omega) (by omega)
    · refine mem_lnk_singleton.mpr ⟨?_, _, le_rfl⟩
      rw [mem_singleton, Sum.inr.injEq]
      exact (add_one_ne hn _).symm
  have h3 : CMUpTo ε (faces (cycleCone n)) (2 + 1) :=
    CMUpTo.cone hε (isCone_join_top () _).insert_mem (by rwa [h1])
  refine h3.cmFamily fun t ht => ?_
  obtain ⟨i, hi⟩ := isFace_cycleCone.mp ht
  have h4 := (card_le_card hi).trans card_le_two
  have h5 := card_le_univ t.toLeft
  have := card_toLeft_add_card_toRight (u := t)
  simp only [Fintype.card_unit] at h5
  omega

/-! ### Numbers of faces -/

theorem card_le_of_cycle {t : Finset (ZMod n)} (h : IsFace (cycle n) t) : #t ≤ 2 := by
  obtain ⟨i, hi⟩ := isFace_cycle.mp h
  exact (card_le_card hi).trans card_le_two

theorem faceCount_cycle [NeZero n] (hn : 3 ≤ n) :
    faceCount (cycle n) 0 = 1 ∧ faceCount (cycle n) 1 = n ∧ faceCount (cycle n) 2 = n := by
  refine ⟨?_, ?_, ?_⟩
  · rw [faceCount, Set.ncard_eq_one]
    refine ⟨∅, ?_⟩
    ext t
    simp only [Set.mem_ofPred_eq, card_eq_zero, Set.mem_singleton_iff]
    exact ⟨fun h => h.2, fun h => ⟨.inl h, h⟩⟩
  · have : {t | IsFace (cycle n) t ∧ #t = 1} = Set.range fun i : ZMod n => {i} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_range, isFace_cycle]
      constructor
      · rintro ⟨-, h⟩
        obtain ⟨i, rfl⟩ := card_eq_one.mp h
        exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨⟨i, by simp⟩, card_singleton _⟩
    rw [faceCount, this, Set.ncard_range_of_injective singleton_injective, Nat.card_zmod]
  · have : {t | IsFace (cycle n) t ∧ #t = 2} = Set.range fun i : ZMod n => {i, i + 1} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_range, isFace_cycle]
      constructor
      · rintro ⟨⟨i, hi⟩, h⟩
        exact ⟨i, (eq_of_subset_of_card_le hi (by rw [h]; exact card_le_two)).symm⟩
      · rintro ⟨i, rfl⟩
        exact ⟨⟨i, le_rfl⟩, card_pair (add_one_ne hn i).symm⟩
    rw [faceCount, this, Set.ncard_range_of_injective, Nat.card_zmod]
    intro i j h
    simp only at h
    have h1 : i ∈ ({j, j + 1} : Finset (ZMod n)) := h ▸ mem_insert_self _ _
    have h2 : i + 1 ∈ ({j, j + 1} : Finset (ZMod n)) :=
      h ▸ mem_insert_of_mem (mem_singleton_self _)
    rw [mem_insert, mem_singleton] at h1 h2
    rcases h1 with h1 | rfl
    · exact h1
    · exact (h2.elim (add_two_ne hn j) (add_one_ne hn _)).elim

theorem faceSum_cycleCone [NeZero n] (hn : 3 ≤ n) {R : Type*} [CommSemiring R] (f : ℕ → R) :
    faceSum (cycleCone n) f = f 0 + (n + 1) * f 1 + 2 * n * f 2 + n * f 3 := by
  obtain ⟨h0, h1, h2⟩ := faceCount_cycle hn
  rw [faceSum_join, faceSum_top]
  simp only [faceSum_eq fun s h => Nat.lt_succ_of_le (card_le_of_cycle h), Fintype.card_unit,
    sum_range_succ, sum_range_zero, h0, h1, h2, Nat.choose_zero_right, Nat.choose_self, one_smul]
  push_cast
  ring

theorem card_le_of_cycleCone {t : Finset (Unit ⊕ ZMod n)} (ht : t ∈ cycleCone n) :
    #t ≤ 2 + 1 := by
  have h1 := card_le_of_cycle ht.2.2
  have h2 := card_le_univ t.toLeft
  rw [Fintype.card_unit] at h2
  have := card_toLeft_add_card_toRight (u := t)
  omega

theorem dim_cycleCone (hn : 3 ≤ n) : dim (cycleCone n) = 2 := by
  refine dim_eq (fun t ht => card_le_of_cycleCone ht) ?_
  refine ⟨({()} : Finset Unit).disjSum {0, 0 + 1}, ?_, ?_⟩
  · refine (isFace_cycleCone.mpr ⟨0, by simp⟩).resolve_left ?_
    exact Nonempty.ne_empty ⟨.inl (), by simp⟩
  · rw [card_disjSum, card_pair (add_one_ne hn 0).symm, card_singleton]

theorem natDegree_hPolynomial_cycleCone [NeZero n] (hn : 3 ≤ n) :
    (hPolynomial (cycleCone n) 2).natDegree = 2 := by
  have : hPolynomial (cycleCone n) 2 = Polynomial.C 1 * Polynomial.X ^ 2 +
      Polynomial.C ((n : ℤ) - 2) * Polynomial.X + Polynomial.C 1 := by
    rw [hPolynomial_eq_faceSum fun t ht => card_le_of_cycleCone ht, faceSum_cycleCone hn]
    simp only [map_sub, map_natCast, map_one, map_ofNat]
    ring
  rw [this]
  exact Polynomial.natDegree_quadratic one_ne_zero

theorem powerDim_cycleCone [NeZero n] (hn : 3 ≤ n) (K : Type*) [Field K] :
    powerDim K (cycleCone n) 3 3 = 5 * n ∧ powerDim K (cycleCone n) 3 4 = 5 * n := by
  have h1 : expSeries (· < 3) = PowerSeries.X + PowerSeries.X ^ 2 := by
    ext j
    rw [expSeries, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    split_ifs <;> omega
  have h2 : (faceSum (cycleCone n) fun k => expSeries (· < 3) ^ k) =
      PowerSeries.C 1 * PowerSeries.X ^ 0 + PowerSeries.C (n + 1 : ℤ) * PowerSeries.X ^ 1 +
      PowerSeries.C (3 * n + 1 : ℤ) * PowerSeries.X ^ 2 +
      PowerSeries.C (5 * n : ℤ) * PowerSeries.X ^ 3 +
      PowerSeries.C (5 * n : ℤ) * PowerSeries.X ^ 4 +
      PowerSeries.C (3 * n : ℤ) * PowerSeries.X ^ 5 +
      PowerSeries.C (n : ℤ) * PowerSeries.X ^ 6 := by
    rw [faceSum_cycleCone hn, h1]
    simp only [map_add, map_mul, map_natCast, map_one, map_ofNat]
    ring
  have h3 : ∀ (c0 c1 c2 c3 c4 c5 c6 : ℤ) (j : ℕ), PowerSeries.coeff j
      (PowerSeries.C c0 * PowerSeries.X ^ 0 + PowerSeries.C c1 * PowerSeries.X ^ 1 +
        PowerSeries.C c2 * PowerSeries.X ^ 2 + PowerSeries.C c3 * PowerSeries.X ^ 3 +
        PowerSeries.C c4 * PowerSeries.X ^ 4 + PowerSeries.C c5 * PowerSeries.X ^ 5 +
        PowerSeries.C c6 * PowerSeries.X ^ 6) =
      c0 * (if j = 0 then 1 else 0) + c1 * (if j = 1 then 1 else 0) +
        c2 * (if j = 2 then 1 else 0) + c3 * (if j = 3 then 1 else 0) +
        c4 * (if j = 4 then 1 else 0) + c5 * (if j = 5 then 1 else 0) +
        c6 * (if j = 6 then 1 else 0) := by
    intros
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  have h4 := powerDim_eq K (cycleCone n) (a := 3) (by omega)
  simp only [h2, h3] at h4
  constructor
  · have := h4 3; simp at this; exact_mod_cast this
  · have := h4 4; simp at this; exact_mod_cast this

/-! ### The system of parameters -/

section Even

variable {m : ℕ}

/-- The parity of a vertex of the cycle with `2 m` vertices. -/
def parity (m : ℕ) : ZMod (2 * m) →+* ZMod 2 := ZMod.castHom (dvd_mul_right 2 m) (ZMod 2)

variable [NeZero (2 * m)]

/-- The sum of the vertices of the cycle with a given parity. -/
noncomputable def paritySum (K : Type*) [Field K] (m : ℕ) [NeZero (2 * m)] (c : ZMod 2) :
    MvPolynomial (Unit ⊕ ZMod (2 * m)) K :=
  ∑ i : ZMod (2 * m) with parity m i = c, X (.inr i)

/-- The elements `L`, `u_1 ^ 2` and `u_2 ^ 2`, where `u_1` and `u_2` are the sums of the odd and of
the even vertices. -/
noncomputable def discSystem (K : Type*) [Field K] (m : ℕ) [NeZero (2 * m)] :
    Fin (2 + 1) → MvPolynomial (Unit ⊕ ZMod (2 * m)) K :=
  ![sumX _ K, paritySum K m 1 ^ 2, paritySum K m 0 ^ 2]

/-- The degrees `1`, `2` and `2`. -/
def discDegrees : Fin (2 + 1) → ℕ := ![1, 2, 2]

theorem paritySum_isHomogeneous (K : Type*) [Field K] (c : ZMod 2) :
    (paritySum K m c).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_X K _

/-- The system of parameters of the cone over a cycle with `2 m` vertices. -/
theorem isUnexpected_cycleCone (K : Type*) [Field K] (hm : 2 ≤ m) :
    IsUnexpected (cycleCone (2 * m)) 2 3 4 discDegrees (discSystem K m) := by
  have hL : sumX _ K ∈ parameterIdeal (cycleCone (2 * m)) (discSystem K m) :=
    mem_parameterIdeal (Δ := cycleCone (2 * m)) (discSystem K m) 0
  have hu1 : paritySum K m 1 ^ 2 ∈ parameterIdeal (cycleCone (2 * m)) (discSystem K m) :=
    mem_parameterIdeal (Δ := cycleCone (2 * m)) (discSystem K m) 1
  have hu0 : paritySum K m 0 ^ 2 ∈ parameterIdeal (cycleCone (2 * m)) (discSystem K m) :=
    mem_parameterIdeal (Δ := cycleCone (2 * m)) (discSystem K m) 2
  have hpow : ∀ x, X x ^ 3 ∈ parameterIdeal (cycleCone (2 * m)) (discSystem K m) := by
    rintro (⟨⟩ | i)
    · have h1 : (X (.inl ()) : MvPolynomial (Unit ⊕ ZMod (2 * m)) K) =
          sumX _ K - (paritySum K m 0 + paritySum K m 1) := by
        have h2 : paritySum K m 0 + paritySum K m 1 =
            ∑ i : ZMod (2 * m), (X (.inr i) : MvPolynomial (Unit ⊕ ZMod (2 * m)) K) := by
          rw [← sum_fiberwise univ (parity m)]
          exact (Fin.sum_univ_two (paritySum K m)).symm
        rw [h2, sumX, Fintype.sum_sum_type]
        simp
      have h3 : (X (.inl ()) ^ 3 : MvPolynomial (Unit ⊕ ZMod (2 * m)) K) =
          (X (.inl ()) ^ 2 - X (.inl ()) * (paritySum K m 0 + paritySum K m 1) +
            (paritySum K m 0 + paritySum K m 1) ^ 2) * sumX _ K -
          ((paritySum K m 1 + 3 * paritySum K m 0) * paritySum K m 1 ^ 2 +
            (3 * paritySum K m 1 + paritySum K m 0) * paritySum K m 0 ^ 2) := by
        have h4 : sumX _ K = X (.inl ()) + (paritySum K m 0 + paritySum K m 1) := by rw [h1]; ring
        rw [h4]; ring
      rw [h3]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hL)
        (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hu1) (Ideal.mul_mem_left _ _ hu0))
    · have hu : paritySum K m (parity m i) ^ 2 ∈
          parameterIdeal (cycleCone (2 * m)) (discSystem K m) := by
        have : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
        rcases this (parity m i) with h | h <;> rw [h] <;> assumption
      have h1 := X_sq_sub_mem (K := K) (Δ := cycleCone (2 * m)) (v := .inr i)
        (S := (univ.filter fun j => parity m j = parity m i).map Function.Embedding.inr)
        (by simp) (by
          intro u hu hne h
          obtain ⟨j, hj, rfl⟩ := mem_map.mp hu
          have hj : parity m j = parity m i := by simpa using hj
          have hne : j ≠ i := fun e => hne (e ▸ rfl)
          obtain ⟨k, hk⟩ := isFace_cycleCone.mp (.inr h)
          have h1 : i = k ∨ i = k + 1 := by
            simpa using hk (mem_toRight.mpr (mem_insert_self _ _))
          have h2 : j = k ∨ j = k + 1 := by
            simpa using hk (mem_toRight.mpr (mem_insert_of_mem (mem_singleton_self _)))
          have h3 : ∀ c : ZMod 2, c + 1 ≠ c := by decide
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact hne rfl
          · rw [map_add, map_one] at hj; exact h3 _ hj
          · rw [map_add, map_one] at hj; exact h3 _ hj.symm
          · exact hne rfl)
      rw [sum_map] at h1
      have h2 : (X (.inr i) ^ 3 : MvPolynomial (Unit ⊕ ZMod (2 * m)) K) =
          (X (.inr i) + paritySum K m (parity m i)) *
            (X (.inr i) ^ 2 - X (.inr i) * paritySum K m (parity m i)) +
          X (.inr i) * paritySum K m (parity m i) ^ 2 := by ring
      rw [h2]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (le_parameterIdeal _ h1))
        (Ideal.mul_mem_left _ _ hu)
  obtain ⟨h3, h4⟩ := powerDim_cycleCone (n := 2 * m) (by omega) K
  refine ⟨?_, finite_quotient hpow, ?_, hL, hpow, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨sumX_isHomogeneous _ K, one_pos⟩
    · exact ⟨(paritySum_isHomogeneous K 1).pow 2, two_pos⟩
    · exact ⟨(paritySum_isHomogeneous K 0).pow 2, two_pos⟩
  · rw [natDegree_hPolynomial_cycleCone (by omega)]
    simp [discDegrees, Fin.sum_univ_succ]
  · rw [ite_eq_right (by omega), h4, h3]

end Even

end UnexpectedParametersAcyclic

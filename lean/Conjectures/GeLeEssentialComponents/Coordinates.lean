import Conjectures.GeLeEssentialComponents.Counting
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The triangular coordinates of the polynomial argument

Row `j` of the coordinate map is `x ↦ [t^j] M_j(t) x(t)`, where `M_j` is a product of
powers of polynomials with constant term one, read off from the base-`q` digits of `j`
(`polynomial.md`, section *A triangular map that makes the shifts sparse*). Digits are
grouped into consecutive blocks; block `β` has type `v₂(β+1)`, and a block of type `i`
treats every polynomial with constant term one and degree at most `edeg i`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GeLeEssentialComponents

open Polynomial Finset

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- Degree bound of the polynomials treated by blocks of type `i`. -/
def edeg (i : ℕ) : ℕ := Nat.log (Fintype.card F ^ 4) i

/-- Coefficient vectors indexing the treated polynomials. -/
abbrev Gen (i : ℕ) : Type _ := Fin (edeg F i) → F

variable {F} in
/-- The polynomial `1 + c₀ t + c₁ t² + ⋯` with constant term one. -/
noncomputable def genPoly {i : ℕ} (c : Gen F i) : F[X] :=
  1 + ∑ k : Fin (edeg F i), C (c k) * X ^ (k.1 + 1)

/-- Number of treated polynomials in a block of type `i`. -/
def Ngen (i : ℕ) : ℕ := Fintype.card F ^ edeg F i

/-- Bound for the sum of their degrees. -/
def Dsum (i : ℕ) : ℕ := edeg F i * Ngen F i

/-- The base `B = q^(D+2)` of the digits in a block of type `i`. -/
def Bb (i : ℕ) : ℕ := Fintype.card F ^ (Dsum F i + 2)

/-- Number of base-`q` digits in a block of type `i`: `N+2` base-`B` digits. -/
def Len (i : ℕ) : ℕ := (Ngen F i + 2) * (Dsum F i + 2)

/-- The type of block `β`. -/
def typ (β : ℕ) : ℕ := padicValNat 2 (β + 1)

/-- The first base-`q` position of block `β`. -/
def vpos (β : ℕ) : ℕ := ∑ γ ∈ range β, Len F (typ γ)

/-- An ordering of the treated polynomials. -/
noncomputable def idx (i : ℕ) : Gen F i ≃ Fin (Ngen F i) :=
  Fintype.equivFinOfCardEq (by simp [Ngen, Gen])

/-- The exponent multiplier `R = q^v B^N` of a block of type `i` at position `v`. -/
def RvAt (i v : ℕ) : ℕ := Fintype.card F ^ v * Bb F i ^ Ngen F i

/-- The digit attached to the polynomial `c` in a block of type `i` at position `v`. -/
noncomputable def digitAt (i v : ℕ) (c : Gen F i) (j : ℕ) : ℕ :=
  j / (Fintype.card F ^ v * Bb F i ^ (idx F i c : ℕ)) % Bb F i

/-- The factor contributed by a block of type `i` at position `v`. -/
noncomputable def factorAt (i v j : ℕ) : F[X] :=
  ∏ c : Gen F i, genPoly c ^ (RvAt F i v * digitAt F i v c j)

/-- The row multiplier `M_j`. -/
noncomputable def Mrow (j : ℕ) : F[X] := ∏ β ∈ range (j + 1), factorAt F (typ β) (vpos F β) j

/-- Row `j` of the coordinate map. -/
noncomputable def T (j : ℕ) (x : F[X]) : F := (Mrow F j * x).coeff j

/-- The first `n` coordinates. -/
noncomputable def Φ (n : ℕ) (x : F[X]) : Fin n → F := fun j => T F j x

/-- Number of nonzero coordinates among the first `n`. -/
noncomputable def W (n : ℕ) (x : F[X]) : ℕ := #{j ∈ range n | T F j x ≠ 0}

/-! ### Basic facts -/

variable {F}

theorem q_ge_two : 2 ≤ Fintype.card F := Fintype.one_lt_card

theorem q_pos : 0 < Fintype.card F := Fintype.card_pos

theorem genPoly_eval_zero {i : ℕ} (c : Gen F i) : (genPoly c).eval 0 = 1 := by
  simp [genPoly, eval_finsetSum]

theorem genPoly_coeff_zero {i : ℕ} (c : Gen F i) : (genPoly c).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, genPoly_eval_zero]

theorem genPoly_natDegree_le {i : ℕ} (c : Gen F i) : (genPoly c).natDegree ≤ edeg F i := by
  unfold genPoly
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  refine (natDegree_sum_le_of_forall_le _ _ fun k _ => ?_)
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]; exact k.2

theorem X_dvd_genPoly_sub_one {i : ℕ} (c : Gen F i) : X ∣ genPoly c - 1 := by
  rw [X_dvd_iff, coeff_sub, genPoly_coeff_zero, coeff_one_zero, sub_self]

theorem Mrow_eval_zero (j : ℕ) : (Mrow F j).eval 0 = 1 := by
  simp [Mrow, factorAt, eval_prod, eval_pow, genPoly_eval_zero]

theorem Mrow_coeff_zero (j : ℕ) : (Mrow F j).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, Mrow_eval_zero]

theorem T_add (j : ℕ) (x y : F[X]) : T F j (x + y) = T F j x + T F j y := by
  simp [T, mul_add]

theorem T_sub (j : ℕ) (x y : F[X]) : T F j (x - y) = T F j x - T F j y := by
  simp [T, mul_sub]

theorem T_zero' (j : ℕ) : T F j 0 = 0 := by simp [T]

theorem T_congr {j : ℕ} {x y : F[X]} (h : X ^ (j + 1) ∣ x - y) : T F j x = T F j y := by
  have h2 : X ^ (j + 1) ∣ Mrow F j * (x - y) := dvd_mul_of_dvd_right h _
  rw [X_pow_dvd_iff] at h2
  have := h2 j (Nat.lt_succ_self j)
  rw [mul_sub, coeff_sub, sub_eq_zero] at this
  exact this

theorem Φ_congr {n : ℕ} {x y : F[X]} (h : X ^ n ∣ x - y) : Φ F n x = Φ F n y := by
  funext j
  exact T_congr ((pow_dvd_pow X (Nat.succ_le_of_lt j.2)).trans h)

theorem Φ_add (n : ℕ) (x y : F[X]) : Φ F n (x + y) = Φ F n x + Φ F n y := by
  funext j; exact T_add _ _ _

theorem Φ_sub (n : ℕ) (x y : F[X]) : Φ F n (x - y) = Φ F n x - Φ F n y := by
  funext j; exact T_sub _ _ _

theorem Φ_zero (n : ℕ) : Φ F n 0 = 0 := by funext j; exact T_zero' _

theorem wt_Φ (n : ℕ) (x : F[X]) : wt (Φ F n x) = W F n x := by
  rw [wt_eq_sum, W, card_filter, ← Fin.sum_univ_eq_sum_range (fun j => if T F j x ≠ 0 then 1 else 0)]
  rfl

theorem W_mono {l n : ℕ} (h : l ≤ n) (x : F[X]) : W F l x ≤ W F n x :=
  card_le_card (filter_subset_filter _ (range_subset_range.mpr h))

theorem W_le_add {l n : ℕ} (h : l ≤ n) (x : F[X]) : W F n x ≤ W F l x + (n - l) := by
  unfold W
  have : range n = range l ∪ Ico l n := by
    ext j; simp only [mem_range, mem_union, mem_Ico]; omega
  rw [this, filter_union]
  refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  exact (card_filter_le _ _).trans (by simp)

/-- On a coordinate below the trailing degree, a row reads the coefficient itself. -/
theorem T_eq_coeff_of_low {j : ℕ} {x : F[X]} (h : ∀ k < j, x.coeff k = 0) :
    T F j x = x.coeff j := by
  unfold T
  rw [coeff_mul, sum_eq_single (0, j)]
  · simp [Mrow_coeff_zero]
  · intro p hp hne
    rw [mem_antidiagonal] at hp
    have : p.2 < j := by
      rcases p with ⟨a, b⟩
      simp only at hp ⊢
      by_contra hb
      have : a = 0 := by omega
      exact hne (by rw [this]; simp; omega)
    rw [h _ this, mul_zero]
  · intro h; exact absurd (mem_antidiagonal.mpr (by simp)) h

/-- The first `n` coordinates are injective on polynomials of degree less than `n`. -/
theorem Φ_injOn (n : ℕ) {x y : F[X]} (hx : x.degree < n) (hy : y.degree < n)
    (h : Φ F n x = Φ F n y) : x = y := by
  by_contra hne
  set z := x - y with hz
  have hz0 : z ≠ 0 := sub_ne_zero.mpr hne
  have hzd : z.degree < n := (degree_sub_le x y).trans_lt (max_lt hx hy)
  have hΦ : Φ F n z = 0 := by rw [Φ_sub, h, sub_self]
  set b := z.natTrailingDegree
  have hb : b < n := by
    have h1 : b ≤ z.natDegree := natTrailingDegree_le_natDegree z
    have h2 : z.natDegree < n := (natDegree_lt_iff_degree_lt hz0).mpr hzd
    omega
  have hlow : ∀ k < b, z.coeff k = 0 := fun k hk => coeff_eq_zero_of_lt_natTrailingDegree hk
  have := congrFun hΦ ⟨b, hb⟩
  simp only [Φ, Pi.zero_apply] at this
  rw [T_eq_coeff_of_low hlow] at this
  exact (trailingCoeff_nonzero_iff_nonzero.mpr hz0) this

/-! ### Polynomials of degree less than `n` -/

variable (F) in
/-- The polynomials of degree less than `n`, as a finset. -/
noncomputable def Vfin (n : ℕ) : Finset F[X] :=
  (univ : Finset (Fin n → F)).image fun z => ((degreeLTEquiv F n).symm z : F[X])

theorem mem_Vfin {n : ℕ} {x : F[X]} : x ∈ Vfin F n ↔ x.degree < n := by
  unfold Vfin
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨z, rfl⟩; exact mem_degreeLT.mp ((degreeLTEquiv F n).symm z).2
  · intro h
    refine ⟨degreeLTEquiv F n ⟨x, mem_degreeLT.mpr h⟩, ?_⟩
    simp

theorem card_Vfin (n : ℕ) : (Vfin F n).card = Fintype.card F ^ n := by
  unfold Vfin
  rw [card_image_of_injective _ (fun z w h => (degreeLTEquiv F n).symm.injective
    (Subtype.ext h)), card_univ, Fintype.card_fun, Fintype.card_fin]

theorem Φ_image_Vfin (n : ℕ) : (Vfin F n).image (Φ F n) = univ := by
  have hinj : Set.InjOn (Φ F n) (Vfin F n : Set F[X]) := fun x hx y hy h =>
    Φ_injOn n (mem_Vfin.mp hx) (mem_Vfin.mp hy) h
  apply eq_univ_of_card
  rw [card_image_of_injOn hinj, card_Vfin, Fintype.card_fun, Fintype.card_fin]

/-- Counting through the coordinate bijection. -/
theorem card_Vfin_filter_Φ (n : ℕ) (P : (Fin n → F) → Prop) [DecidablePred P] :
    #{x ∈ Vfin F n | P (Φ F n x)} = #{z : Fin n → F | P z} := by
  have hinj : Set.InjOn (Φ F n) (Vfin F n : Set F[X]) := fun x hx y hy h =>
    Φ_injOn n (mem_Vfin.mp hx) (mem_Vfin.mp hy) h
  rw [← card_image_of_injOn (hinj.mono (coe_subset.mpr (filter_subset _ _))), ← filter_image,
    Φ_image_Vfin]

/-! ### Block arithmetic -/

theorem Bb_ge (i : ℕ) : Dsum F i + 2 ≤ Bb F i :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left q_ge_two _)

theorem Bb_pos (i : ℕ) : 0 < Bb F i := by have := Bb_ge (F := F) i; omega

theorem Ngen_pos (i : ℕ) : 0 < Ngen F i := pow_pos q_pos _

theorem pow_Len (i : ℕ) : Fintype.card F ^ Len F i = Bb F i ^ (Ngen F i + 2) := by
  unfold Len Bb; rw [← pow_mul, mul_comm]

theorem Len_ge (i : ℕ) : 4 ≤ Len F i := by
  unfold Len; have := Ngen_pos (F := F) i; nlinarith

theorem vpos_succ (β : ℕ) : vpos F (β + 1) = vpos F β + Len F (typ β) := sum_range_succ _ _

theorem vpos_ge (β : ℕ) : β ≤ vpos F β := by
  induction β with
  | zero => simp
  | succ β ih => rw [vpos_succ]; have := Len_ge (F := F) (typ β); omega

theorem vpos_strictMono : StrictMono (vpos F) :=
  strictMono_nat_of_lt_succ fun β => by rw [vpos_succ]; have := Len_ge (F := F) (typ β); omega

theorem pow_eq_expand (P : F[X]) (e : ℕ) :
    P ^ (Fintype.card F ^ e) = expand F (Fintype.card F ^ e) P := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, expand_mul, FiniteField.Polynomial.expand_card, map_pow, ← ih, ← pow_mul]

/-- The key coefficient computation: a product `U(t) V(t^Q)` has no coefficient at
degrees whose residue modulo `Q` exceeds `deg U`. -/
theorem coeff_mul_expand_eq_zero (U V : F[X]) {Q m : ℕ} (hQ : 0 < Q)
    (h : U.natDegree < m % Q) : (U * expand F Q V).coeff m = 0 := by
  rw [coeff_mul]
  apply sum_eq_zero
  rintro ⟨u, w⟩ hp
  rw [mem_antidiagonal] at hp
  simp only
  rw [coeff_expand hQ]
  split_ifs with hd
  · obtain ⟨k, rfl⟩ := hd
    have : m % Q = u % Q := by rw [← hp, Nat.add_mul_mod_self_left]
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le h (this ▸ Nat.mod_le u Q)), zero_mul]
  · rw [mul_zero]

theorem digitAt_lt (i v : ℕ) (c : Gen F i) (j : ℕ) : digitAt F i v c j < Bb F i :=
  Nat.mod_lt _ (Bb_pos i)

theorem digitAt_eq_zero_of_lt {i v j : ℕ} (c : Gen F i) (h : j < Fintype.card F ^ v) :
    digitAt F i v c j = 0 := by
  unfold digitAt
  rw [Nat.div_eq_of_lt, Nat.zero_mod]
  exact lt_of_lt_of_le h (Nat.le_mul_of_pos_right _ (pow_pos (Bb_pos i) _))

theorem factorAt_eq_one_of_lt {i v j : ℕ} (h : j < Fintype.card F ^ v) : factorAt F i v j = 1 := by
  unfold factorAt
  apply prod_eq_one
  intro c _
  rw [digitAt_eq_zero_of_lt c h, mul_zero, pow_zero]

theorem Mrow_eq_prod {j K : ℕ} (hK : j + 1 ≤ K) :
    Mrow F j = ∏ β ∈ range K, factorAt F (typ β) (vpos F β) j := by
  unfold Mrow
  rw [← prod_range_mul_prod_Ico _ hK]
  rw [prod_eq_one (s := Ico (j + 1) K), mul_one]
  intro β hβ
  rw [mem_Ico] at hβ
  apply factorAt_eq_one_of_lt
  calc j < β := hβ.1
    _ < 2 ^ β := Nat.lt_two_pow_self
    _ ≤ Fintype.card F ^ β := Nat.pow_le_pow_left q_ge_two _
    _ ≤ Fintype.card F ^ vpos F β := Nat.pow_le_pow_right q_pos (vpos_ge β)

theorem natDegree_factorAt_le (i v j : ℕ) :
    (factorAt F i v j).natDegree ≤ RvAt F i v * (Bb F i - 1) * Dsum F i := by
  unfold factorAt
  refine le_trans (natDegree_prod_le _ _) ?_
  calc ∑ c : Gen F i, (genPoly c ^ (RvAt F i v * digitAt F i v c j)).natDegree
      ≤ ∑ _c : Gen F i, RvAt F i v * (Bb F i - 1) * edeg F i := by
        apply sum_le_sum; intro c _
        refine natDegree_pow_le.trans ?_
        have h1 := genPoly_natDegree_le c
        have h2 : digitAt F i v c j ≤ Bb F i - 1 := by have := digitAt_lt i v c j; omega
        show RvAt F i v * digitAt F i v c j * (genPoly c).natDegree
            ≤ RvAt F i v * (Bb F i - 1) * edeg F i
        gcongr
    _ = RvAt F i v * (Bb F i - 1) * Dsum F i := by
        rw [sum_const, card_univ, smul_eq_mul, Dsum]
        have : Fintype.card (Gen F i) = Ngen F i := by simp [Ngen, Gen]
        rw [this]; ring

/-- All blocks before `β` contribute degree less than `q^(vpos β)`. -/
theorem natDegree_prefix_lt (β j : ℕ) :
    (∏ γ ∈ range β, factorAt F (typ γ) (vpos F γ) j).natDegree + 1 ≤ Fintype.card F ^ vpos F β := by
  induction β with
  | zero => simp [vpos]
  | succ β ih =>
    rw [prod_range_succ]
    refine (Nat.add_le_add_right natDegree_mul_le 1).trans ?_
    have hf := natDegree_factorAt_le (F := F) (typ β) (vpos F β) j
    rw [vpos_succ, pow_add, pow_Len]
    set P := Fintype.card F ^ vpos F β
    set B := Bb F (typ β)
    set N := Ngen F (typ β)
    set D := Dsum F (typ β)
    have hB : D + 2 ≤ B := Bb_ge _
    have hR : RvAt F (typ β) (vpos F β) = P * B ^ N := rfl
    rw [hR] at hf
    have key : (B - 1) * D + 1 ≤ B * B := by
      obtain ⟨e, he⟩ : ∃ e, B = D + 2 + e := ⟨B - (D + 2), by omega⟩
      rw [he]
      have : D + 2 + e - 1 = D + 1 + e := by omega
      rw [this]; nlinarith
    have hBN : 1 ≤ B ^ N := Nat.one_le_pow _ _ (by omega)
    calc _ ≤ P + P * B ^ N * (B - 1) * D := by omega
      _ = P * (B ^ N * ((B - 1) * D) + 1) := by ring
      _ ≤ P * (B ^ N * ((B - 1) * D) + B ^ N) := by gcongr
      _ = P * (B ^ N * ((B - 1) * D + 1)) := by ring
      _ ≤ P * (B ^ N * (B * B)) := by gcongr
      _ = P * B ^ (N + 2) := by ring

/-! ### Why a block forces a zero coordinate -/

variable (F) in
/-- Condition (2) of the written proof for the block of type `i` at position `v`, the shift
`c₀ t^a ∏ P_c^{b_c}` and the row `j`. -/
def good (i v a : ℕ) (b : Gen F i → ℕ) (j : ℕ) : Prop :=
  (∀ c, (b c / RvAt F i v + digitAt F i v c j) % Bb F i = 0) ∧
    (((Dsum F i + 1) * RvAt F i v : ℕ) : ℤ) ≤ ((j : ℤ) - a) % ((RvAt F i v * Bb F i : ℕ) : ℤ)

noncomputable instance good_dec (i v a : ℕ) (b : Gen F i → ℕ) : DecidablePred (good F i v a b) :=
  fun j => by unfold good; infer_instance

/-- The product shape of the shifts handled by blocks of type `i`. -/
noncomputable def shiftPoly {i : ℕ} (c0 : F) (a : ℕ) (b : Gen F i → ℕ) : F[X] :=
  C c0 * X ^ a * ∏ c, genPoly c ^ b c

theorem Q_eq_pow (i v : ℕ) :
    RvAt F i v * Bb F i = Fintype.card F ^ (v + (Dsum F i + 2) * (Ngen F i + 1)) := by
  unfold RvAt Bb; rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring

theorem Q_dvd_later {β γ : ℕ} (h : β + 1 ≤ γ) :
    RvAt F (typ β) (vpos F β) * Bb F (typ β) ∣ RvAt F (typ γ) (vpos F γ) := by
  rw [Q_eq_pow]
  refine dvd_mul_of_dvd_left (pow_dvd_pow _ ?_) _
  have h1 : vpos F (β + 1) ≤ vpos F γ := vpos_strictMono.monotone h
  rw [vpos_succ] at h1
  have : (Dsum F (typ β) + 2) * (Ngen F (typ β) + 1) ≤ Len F (typ β) := by
    unfold Len; rw [mul_comm]; gcongr; omega
  omega

/-- **Whenever (2) holds, the coordinate vanishes.** -/
theorem T_eq_zero_of_good {i : ℕ} (β : ℕ) (_hβ : typ β = i) (c0 : F) (a : ℕ)
    (b : Gen F i → ℕ) (j : ℕ) (hg : good F i (vpos F β) a b j) :
    T F j (shiftPoly c0 a b) = 0 := by
  subst _hβ
  set v := vpos F β
  set R := RvAt F (typ β) v with hR
  set B := Bb F (typ β) with hB
  set Q := R * B with hQ
  have hBpos : 0 < B := Bb_pos (typ β)
  have hRv : Fintype.card F ^ v ≤ R := Nat.le_mul_of_pos_right _ (pow_pos hBpos _)
  have hRpos : 0 < R := lt_of_lt_of_le (pow_pos q_pos _) hRv
  have hQpos : 0 < Q := Nat.mul_pos hRpos hBpos
  set K := max (j + 1) (β + 1)
  set f : ℕ → F[X] := fun γ => factorAt F (typ γ) (vpos F γ) j with hf
  -- the later blocks are `Q`-th powers
  set Wl : F[X] := ∏ γ ∈ Ico (β + 1) K,
    ∏ c : Gen F (typ γ), genPoly c ^ (RvAt F (typ γ) (vpos F γ) / Q * digitAt F (typ γ) (vpos F γ) c j)
  have hlater : ∏ γ ∈ Ico (β + 1) K, f γ = Wl ^ Q := by
    rw [← prod_pow]
    apply prod_congr rfl
    intro γ hγ
    rw [mem_Ico] at hγ
    simp only [hf, factorAt]
    rw [← prod_pow]
    apply prod_congr rfl
    intro c _
    rw [← pow_mul]
    congr 1
    have := Nat.div_mul_cancel (Q_dvd_later (F := F) hγ.1)
    calc RvAt F (typ γ) (vpos F γ) * digitAt F (typ γ) (vpos F γ) c j
        = (RvAt F (typ γ) (vpos F γ) / Q * Q) * digitAt F (typ γ) (vpos F γ) c j := by rw [this]
      _ = _ := by ring
  -- the current block
  set k : Gen F (typ β) → ℕ := fun c => (b c / R + digitAt F (typ β) v c j) / B with hk
  have hexp : ∀ c, R * digitAt F (typ β) v c j + b c = b c % R + Q * k c := by
    intro c
    have h1 := hg.1 c
    have h2 : b c / R + digitAt F (typ β) v c j = B * k c := by
      have := Nat.mod_add_div (b c / R + digitAt F (typ β) v c j) B
      rw [h1, zero_add] at this
      exact this.symm
    have h3 := Nat.mod_add_div (b c) R
    calc R * digitAt F (typ β) v c j + b c = b c % R + R * (b c / R + digitAt F (typ β) v c j) := by
          rw [mul_add]; omega
      _ = b c % R + Q * k c := by rw [h2, hQ]; ring
  set U₀ := ∏ γ ∈ range β, f γ with hU₀
  set U := U₀ * ∏ c, genPoly c ^ (b c % R) with hU
  set Wt := (∏ c, genPoly c ^ k c) * Wl with hWt
  have hcur : f β * ∏ c, genPoly c ^ b c = (∏ c, genPoly c ^ (b c % R)) * (∏ c, genPoly c ^ k c) ^ Q := by
    simp only [hf, factorAt]
    rw [← prod_mul_distrib, ← prod_pow, ← prod_mul_distrib]
    apply prod_congr rfl
    intro c _
    rw [← pow_add, hexp c, pow_add, ← pow_mul, mul_comm Q]
  have hM : Mrow F j = U₀ * f β * ∏ γ ∈ Ico (β + 1) K, f γ := by
    rw [Mrow_eq_prod (le_max_left _ _), ← prod_range_mul_prod_Ico _ (le_max_right (j+1) (β+1)),
      prod_range_succ]
  have hprod : Mrow F j * shiftPoly c0 a b = X ^ a * (C c0 * (U * expand F Q Wt)) := by
    have hQe : Q = Fintype.card F ^ (v + (Dsum F (typ β) + 2) * (Ngen F (typ β) + 1)) := Q_eq_pow (typ β) v
    have hexpand : expand F Q Wt = Wt ^ Q := by rw [hQe, pow_eq_expand]
    rw [hexpand, hM, hlater, shiftPoly]
    calc U₀ * f β * Wl ^ Q * (C c0 * X ^ a * ∏ c, genPoly c ^ b c)
        = X ^ a * (C c0 * (U₀ * (f β * ∏ c, genPoly c ^ b c) * Wl ^ Q)) := by ring
      _ = _ := by rw [hcur, hU, hWt, mul_pow]; ring
  unfold T
  rw [hprod, coeff_X_pow_mul']
  split_ifs with haj
  · rw [coeff_C_mul]
    -- degree of `U`
    have hdegU : U.natDegree < (j - a) % Q := by
      have h1 : U₀.natDegree + 1 ≤ Fintype.card F ^ v := natDegree_prefix_lt β j
      have h2 : (∏ c, genPoly c ^ (b c % R)).natDegree ≤ (R - 1) * Dsum F (typ β) := by
        refine le_trans (natDegree_prod_le _ _) ?_
        calc ∑ c : Gen F (typ β), (genPoly c ^ (b c % R)).natDegree
            ≤ ∑ _c : Gen F (typ β), (R - 1) * edeg F (typ β) := by
              apply sum_le_sum; intro c _
              refine natDegree_pow_le.trans ?_
              have := genPoly_natDegree_le c
              have : b c % R ≤ R - 1 := by have := Nat.mod_lt (b c) hRpos; omega
              gcongr
          _ = (R - 1) * Dsum F (typ β) := by
              rw [sum_const, card_univ, smul_eq_mul, Dsum]
              have : Fintype.card (Gen F (typ β)) = Ngen F (typ β) := by simp [Ngen, Gen]
              rw [this]; ring
      have h3 : U.natDegree ≤ U₀.natDegree + (R - 1) * Dsum F (typ β) :=
        natDegree_mul_le.trans (Nat.add_le_add_left h2 _)
      have h4 : (Dsum F (typ β) + 1) * R ≤ (j - a) % Q := by
        have := hg.2
        rw [show ((j : ℤ) - a) = ((j - a : ℕ) : ℤ) by push_cast [haj]; ring] at this
        exact_mod_cast this
      have h5 : (R - 1) * Dsum F (typ β) + R ≤ (Dsum F (typ β) + 1) * R := by
        rw [Nat.sub_mul, one_mul]; nlinarith [Nat.sub_le (R * Dsum F (typ β)) (Dsum F (typ β))]
      omega
    rw [coeff_mul_expand_eq_zero U Wt hQpos hdegU, mul_zero]
  · rfl

/-! ### Locality and the conditional probability of a block -/

theorem mod_div_mod_of_dvd (j P x y : ℕ) (h : x * y ∣ P) : j % P / x % y = j / x % y := by
  obtain ⟨t, rfl⟩ := h
  rw [mul_assoc, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_mul_right y t)]

theorem blockPow_dvd {i v M : ℕ} (hM : v + Len F i ≤ M) {k : ℕ} (hk : k ≤ Ngen F i + 2) :
    Fintype.card F ^ v * Bb F i ^ k ∣ Fintype.card F ^ M := by
  have : Fintype.card F ^ v * Bb F i ^ (Ngen F i + 2) = Fintype.card F ^ (v + Len F i) := by
    rw [pow_add (Fintype.card F) v, pow_Len]
  exact (mul_dvd_mul_left _ (pow_dvd_pow _ hk)).trans (this ▸ pow_dvd_pow _ hM)

theorem digitAt_mod {i v M : ℕ} (hM : v + Len F i ≤ M) (c : Gen F i) (j : ℕ) :
    digitAt F i v c (j % Fintype.card F ^ M) = digitAt F i v c j := by
  unfold digitAt
  apply mod_div_mod_of_dvd
  rw [mul_assoc, ← pow_succ]
  exact blockPow_dvd hM (by have := (idx F i c).2; omega)

theorem good_mod {i v M a : ℕ} (b : Gen F i → ℕ) (hM : v + Len F i ≤ M) (j : ℕ) :
    good F i v a b (j % Fintype.card F ^ M) ↔ good F i v a b j := by
  unfold good
  simp only [digitAt_mod hM]
  have hQ : ((RvAt F i v * Bb F i : ℕ) : ℤ) ∣ ((Fintype.card F ^ M : ℕ) : ℤ) := by
    apply Int.natCast_dvd_natCast.mpr
    have := blockPow_dvd (F := F) hM (k := Ngen F i + 1) (by omega)
    unfold RvAt; rw [mul_assoc, ← pow_succ]; exact this
  have : (((j % Fintype.card F ^ M : ℕ) : ℤ) - a) % ((RvAt F i v * Bb F i : ℕ) : ℤ) =
      ((j : ℤ) - a) % ((RvAt F i v * Bb F i : ℕ) : ℤ) := by
    rw [Int.sub_emod, Int.natCast_mod, Int.emod_emod_of_dvd _ hQ, ← Int.sub_emod]
  rw [this]

theorem t0_spec (B : ℕ) (_hB : 0 < B) (m : ℤ) (u : ℕ) (hu : u < B) :
    (m + ((u : ℤ) - m) % B) % B = u := by
  rw [Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.add_emod]
  rw [show m + ((u : ℤ) - m) = u by ring]
  exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hu)

theorem add_target_mod (x B : ℕ) (hB : 0 < B) : (x + (B - x % B) % B) % B = 0 := by
  rw [Nat.add_mod, Nat.mod_mod]
  have hr := Nat.mod_lt x hB
  rcases Nat.eq_zero_or_pos (x % B) with h0 | hpos
  · rw [h0]; simp
  · rw [Nat.mod_eq_of_lt (show B - x % B < B by omega), show x % B + (B - x % B) = B by omega,
      Nat.mod_self]

/-- Given the lower digits, at least `(B-D-1)B` of the `B^(N+2)` values of the block satisfy
condition (2). -/
theorem good_count {i v a : ℕ} (b : Gen F i → ℕ) {lo : ℕ} (hlo : lo < Fintype.card F ^ v) :
    (Bb F i - (Dsum F i + 1)) * Bb F i ≤
      #{t ∈ range (Fintype.card F ^ Len F i) | good F i v a b (lo + Fintype.card F ^ v * t)} := by
  set B := Bb F i with hB
  set N := Ngen F i with hN
  set D := Dsum F i with hD
  set R := RvAt F i v with hR
  set P := Fintype.card F ^ v with hP
  have hBpos : 0 < B := Bb_pos i
  have hPpos : 0 < P := pow_pos q_pos _
  have hRdef : R = P * B ^ N := rfl
  have hRpos : 0 < R := Nat.mul_pos hPpos (pow_pos hBpos _)
  -- the prescribed generator digits
  set target : Gen F i → ℕ := fun c => (B - (b c / R) % B) % B with htarget
  set g : Fin N → Fin B := fun k => ⟨target ((idx F i).symm k), Nat.mod_lt _ hBpos⟩ with hg
  set X0 : ℕ := (finFunctionFinEquiv g : ℕ) with hX0
  have hX0lt : X0 < B ^ N := (finFunctionFinEquiv g).2
  have hX0dig : ∀ k : Fin N, X0 / B ^ (k : ℕ) % B = target ((idx F i).symm k) := by
    intro k
    have := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv g) k
    rw [Equiv.symm_apply_apply] at this
    rw [hX0, ← this]
  set c1 : ℤ := (lo : ℤ) + P * X0 - a with hc1
  set t0 : ℕ → ℕ := fun u => (((u : ℤ) - c1 / R) % B).toNat with ht0
  have ht0Z : ∀ u, ((t0 u : ℕ) : ℤ) = ((u : ℤ) - c1 / R) % B := fun u =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hBpos.ne'))
  have ht0lt : ∀ u, t0 u < B := by
    intro u
    have := Int.emod_lt_of_pos ((u : ℤ) - c1 / R) (show (0:ℤ) < B by exact_mod_cast hBpos)
    have h2 := ht0Z u
    omega
  have ht0spec : ∀ u, u < B → (c1 / R + t0 u) % B = u := by
    intro u hu; rw [ht0Z]; exact t0_spec B hBpos _ u hu
  set φ : ℕ × ℕ → ℕ := fun p => X0 + B ^ N * (t0 p.1 + B * p.2) with hφ
  have hcard : ((Ico (D + 1) B) ×ˢ (range B)).card = (B - (D + 1)) * B := by
    rw [card_product, Nat.card_Ico, card_range]
  rw [← hcard]
  apply card_le_card_of_injOn φ
  · intro p hp
    rw [coe_product, Set.mem_prod, mem_coe, mem_coe, mem_Ico, mem_range] at hp
    rw [mem_coe, mem_filter, mem_range]
    obtain ⟨⟨hu1, hu2⟩, hf⟩ := hp
    have hsmall : t0 p.1 + B * p.2 + 1 ≤ B * B := by
      have := ht0lt p.1; nlinarith
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_Len]
      calc φ p < B ^ N + B ^ N * (t0 p.1 + B * p.2) := by simp only [hφ]; omega
        _ = B ^ N * (t0 p.1 + B * p.2 + 1) := by ring
        _ ≤ B ^ N * (B * B) := Nat.mul_le_mul_left _ hsmall
        _ = B ^ (N + 2) := by ring
    · intro c
      have hdig : digitAt F i v c (lo + P * φ p) = target c := by
        unfold digitAt
        rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hPpos, Nat.div_eq_of_lt hlo,
          zero_add]
        set k := ((idx F i) c : ℕ)
        have hk : k < N := ((idx F i) c).2
        have : φ p = X0 + B ^ k * (B * (B ^ (N - k - 1) * (t0 p.1 + B * p.2))) := by
          simp only [hφ]
          congr 1
          rw [← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_add]
          congr 2; omega
        rw [this, Nat.add_mul_div_left _ _ (pow_pos hBpos _), Nat.add_mul_mod_self_left]
        have := hX0dig ((idx F i) c)
        rw [Equiv.symm_apply_apply] at this
        exact this
      rw [hdig]
      exact add_target_mod _ B hBpos
    · -- the test digit
      set u := p.1
      have hj : ((lo + P * φ p : ℕ) : ℤ) - a = c1 + R * t0 u + (R * B) * p.2 := by
        simp only [hφ, hc1, hRdef]; push_cast; ring
      rw [hj]
      push_cast
      rw [Int.add_mul_emod_self_left]
      set m := c1 / R
      set r := c1 % R
      have hc1eq : c1 = R * m + r := (Int.mul_ediv_add_emod c1 R).symm
      have hr0 : 0 ≤ r := Int.emod_nonneg _ (by exact_mod_cast hRpos.ne')
      have hrR : r < R := Int.emod_lt_of_pos _ (by exact_mod_cast hRpos)
      set w := (m + t0 u) / B
      have hw : m + t0 u = B * w + u := by
        have := (Int.mul_ediv_add_emod (m + t0 u) B).symm
        rw [ht0spec u hu2] at this
        exact this
      have : c1 + R * t0 u = (R * u + r) + R * B * w := by
        rw [hc1eq]; linear_combination (R : ℤ) * hw
      rw [this, Int.add_mul_emod_self_left]
      have hu2' : (u : ℤ) + 1 ≤ B := by exact_mod_cast hu2
      rw [Int.emod_eq_of_lt (by positivity) (by nlinarith)]
      have hu1' : (D : ℤ) + 1 ≤ u := by exact_mod_cast hu1
      nlinarith
  · intro p hp p' hp' h
    rw [coe_product, Set.mem_prod, mem_coe, mem_coe, mem_Ico, mem_range] at hp hp'
    simp only [hφ] at h
    have h1 : t0 p.1 + B * p.2 = t0 p'.1 + B * p'.2 := by
      have := Nat.add_left_cancel h
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hBpos _) this
    have h2 : t0 p.1 = t0 p'.1 := by
      have e1 := congrArg (· % B) h1
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ht0lt _)] at e1
      exact e1
    have h3 : p.2 = p'.2 := by
      rw [h2] at h1; exact Nat.eq_of_mul_eq_mul_left hBpos (Nat.add_left_cancel h1)
    have h4 : p.1 = p'.1 := by
      have := ht0spec p.1 hp.1.2
      rw [h2, ht0spec p'.1 hp'.1.2] at this
      exact_mod_cast this.symm
    exact Prod.ext h4 h3

/-! ### Conditional multiplication of the failure probabilities -/

theorem card_decomp (b₁ L K : ℕ) (hb : 0 < b₁) (P : ℕ → Prop) [DecidablePred P]
    (Ψ : ℕ → ℕ → Prop) [∀ lo, DecidablePred (Ψ lo)]
    (hK : ∀ lo < b₁, P lo → #{t ∈ range L | Ψ lo t} ≤ K) :
    #{j ∈ range (b₁ * L) | P (j % b₁) ∧ Ψ (j % b₁) (j / b₁)} ≤ #{lo ∈ range b₁ | P lo} * K := by
  rw [card_eq_sum_card_fiberwise (f := fun j => j % b₁) (t := range b₁)]
  · calc ∑ lo ∈ range b₁, #{j ∈ {j ∈ range (b₁ * L) | P (j % b₁) ∧ Ψ (j % b₁) (j / b₁)} |
          j % b₁ = lo}
        ≤ ∑ lo ∈ range b₁, if P lo then K else 0 := by
          apply sum_le_sum
          intro lo hlo
          rw [mem_range] at hlo
          split_ifs with hP
          · refine le_trans ?_ (hK lo hlo hP)
            apply card_le_card_of_injOn (fun j => j / b₁)
            · intro j hj
              rw [mem_coe, mem_filter, mem_filter, mem_range] at hj
              rw [mem_coe, mem_filter, mem_range]
              obtain ⟨⟨hj1, _, hj3⟩, hj4⟩ := hj
              refine ⟨Nat.div_lt_of_lt_mul hj1, ?_⟩
              rw [hj4] at hj3; exact hj3
            · intro j hj j' hj' h
              rw [mem_coe, mem_filter] at hj hj'
              rw [← Nat.mod_add_div j b₁, ← Nat.mod_add_div j' b₁, hj.2, hj'.2]
              simp only at h; rw [h]
          · apply le_of_eq
            rw [card_eq_zero, filter_eq_empty_iff]
            intro j hj hj'
            simp only [mem_filter] at hj
            exact hP (hj' ▸ hj.2.1)
      _ = #{lo ∈ range b₁ | P lo} * K := by rw [← sum_filter, sum_const, smul_eq_mul]
  · intro j _; simp only [coe_range, Set.mem_Iio]; exact Nat.mod_lt j hb

section Bad

variable {i a : ℕ} (b : Gen F i → ℕ)

variable (F) in
/-- No completed block of type `i` up to position `M` satisfies (2). -/
def bad (i a : ℕ) (b : Gen F i → ℕ) (M j : ℕ) : Prop :=
  ∀ β, typ β = i → vpos F (β + 1) ≤ M → ¬ good F i (vpos F β) a b j

noncomputable instance bad_dec (M : ℕ) : DecidablePred (bad F i a b M) :=
  fun _ => Classical.dec _

variable (F) in
/-- Number of completed blocks of type `i` up to position `M`. -/
def cnt (i M : ℕ) : ℕ := #{β ∈ range M | typ β = i ∧ vpos F (β + 1) ≤ M}

variable (a) in
/-- The failure count. -/
noncomputable def Ecount (M : ℕ) : ℕ := #{j ∈ range (Fintype.card F ^ M) | bad F i a b M j}

theorem bad_mod {M M' : ℕ} (h : M ≤ M') (j : ℕ) :
    bad F i a b M (j % Fintype.card F ^ M') ↔ bad F i a b M j := by
  unfold bad
  apply forall_congr'; intro β
  apply imp_congr_right; intro hβ
  apply imp_congr_right; intro hv
  rw [vpos_succ, hβ] at hv
  rw [good_mod b (le_trans hv h)]

/-- The conditional failure proportion `1-ρ` for one block of type `i`. -/
noncomputable def oneMinusRho (i : ℕ) : ℝ :=
  1 - ((Bb F i - (Dsum F i + 1)) * Bb F i : ℕ) / (Fintype.card F ^ Len F i : ℝ)

theorem goodMass_le (i : ℕ) : (Bb F i - (Dsum F i + 1)) * Bb F i ≤ Fintype.card F ^ Len F i := by
  rw [pow_Len]
  calc (Bb F i - (Dsum F i + 1)) * Bb F i ≤ Bb F i * Bb F i := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ ≤ Bb F i ^ Ngen F i * (Bb F i * Bb F i) :=
        Nat.le_mul_of_pos_left _ (pow_pos (Bb_pos i) _)
    _ = Bb F i ^ (Ngen F i + 2) := by ring

theorem oneMinusRho_nonneg (i : ℕ) : 0 ≤ oneMinusRho (F := F) i := by
  unfold oneMinusRho
  have h := goodMass_le (F := F) i
  have hpos : (0:ℝ) < Fintype.card F ^ Len F i := by positivity
  rw [sub_nonneg, div_le_one hpos]; exact_mod_cast h

theorem oneMinusRho_lt_one (i : ℕ) : oneMinusRho (F := F) i < 1 := by
  unfold oneMinusRho
  have hB := Bb_ge (F := F) i
  have : 0 < (Bb F i - (Dsum F i + 1)) * Bb F i := Nat.mul_pos (by omega) (Bb_pos i)
  have : (0:ℝ) < ((Bb F i - (Dsum F i + 1)) * Bb F i : ℕ) := by exact_mod_cast this
  have hpos : (0:ℝ) < Fintype.card F ^ Len F i := by positivity
  have := div_pos this hpos
  linarith

/-- **The failure count decays geometrically in the number of completed blocks.** -/
theorem Ecount_le (M : ℕ) :
    (Ecount (F := F) a b M : ℝ) ≤ (Fintype.card F : ℝ) ^ M * oneMinusRho (F := F) i ^ cnt F i M := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
  rcases M with _ | M
  · simp only [Ecount, pow_zero, cnt, range_zero, filter_empty, card_empty, one_mul]
    have : #{j ∈ range 1 | bad F i a b 0 j} ≤ 1 := (card_filter_le _ _).trans (by simp)
    exact_mod_cast this
  by_cases hex : ∃ β₀, typ β₀ = i ∧ vpos F (β₀ + 1) = M + 1
  · obtain ⟨β₀, hβ₀, hv₀⟩ := hex
    set v₀ := vpos F β₀
    have hL : v₀ + Len F i = M + 1 := by rw [← hv₀, vpos_succ, hβ₀]
    have hv₀lt : v₀ < M + 1 := by have := Len_ge (F := F) i; omega
    -- characterisation of the blocks completed at `M+1`
    have hblocks : ∀ β, typ β = i → (vpos F (β + 1) ≤ M + 1 ↔ β = β₀ ∨ vpos F (β + 1) ≤ v₀) := by
      intro β _
      constructor
      · intro h
        have hle : β ≤ β₀ := by
          by_contra hlt; push Not at hlt
          have := vpos_strictMono (F := F) (show β₀ + 1 < β + 1 by omega)
          omega
        rcases Nat.lt_or_eq_of_le hle with hlt | heq
        · right; exact vpos_strictMono.monotone (Nat.succ_le_of_lt hlt)
        · left; exact heq
      · rintro (rfl | h)
        · omega
        · omega
    have hbad : ∀ j, bad F i a b (M + 1) j ↔ bad F i a b v₀ j ∧ ¬ good F i v₀ a b j := by
      intro j
      unfold bad
      constructor
      · intro h
        refine ⟨fun β hβ hv => h β hβ ((hblocks β hβ).mpr (Or.inr hv)), h β₀ hβ₀ (by omega)⟩
      · rintro ⟨h1, h2⟩ β hβ hv
        rcases (hblocks β hβ).mp hv with rfl | h
        · exact h2
        · exact h1 β hβ h
    have hcnt : cnt F i (M + 1) = cnt F i v₀ + 1 := by
      unfold cnt
      have : (range (M + 1)).filter (fun β => typ β = i ∧ vpos F (β + 1) ≤ M + 1) =
          insert β₀ ((range v₀).filter (fun β => typ β = i ∧ vpos F (β + 1) ≤ v₀)) := by
        ext β
        simp only [mem_filter, mem_range, mem_insert]
        constructor
        · rintro ⟨_, hβ, hv⟩
          rcases (hblocks β hβ).mp hv with h | h
          · left; exact h
          · right; exact ⟨by have := vpos_ge (F := F) (β + 1); omega, hβ, h⟩
        · rintro (rfl | ⟨_, hβ, hv⟩)
          · exact ⟨by have := vpos_ge (F := F) (β + 1); omega, hβ₀, by omega⟩
          · exact ⟨by have := vpos_ge (F := F) (β + 1); omega, hβ, by omega⟩
      rw [this, card_insert_of_notMem]
      simp only [mem_filter, mem_range, not_and]
      intro _ _ h
      have := vpos_strictMono (F := F) (Nat.lt_succ_self β₀)
      omega
    have hdec : Ecount (F := F) a b (M + 1) ≤ Ecount (F := F) a b v₀ *
        (Fintype.card F ^ Len F i - (Bb F i - (Dsum F i + 1)) * Bb F i) := by
      unfold Ecount
      rw [← hL, pow_add]
      have hP : 0 < Fintype.card F ^ v₀ := pow_pos q_pos _
      have heq : #{j ∈ range (Fintype.card F ^ v₀ * Fintype.card F ^ Len F i) |
            bad F i a b (v₀ + Len F i) j} =
          #{j ∈ range (Fintype.card F ^ v₀ * Fintype.card F ^ Len F i) |
            bad F i a b v₀ (j % Fintype.card F ^ v₀) ∧
            ¬ good F i v₀ a b (j % Fintype.card F ^ v₀ + Fintype.card F ^ v₀ * (j / Fintype.card F ^ v₀))} := by
        congr 1
        apply filter_congr
        intro j _
        rw [hL, hbad, bad_mod b le_rfl, Nat.mod_add_div]
      rw [heq]
      refine card_decomp _ _ _ hP _ (fun lo t => ¬ good F i v₀ a b (lo + Fintype.card F ^ v₀ * t)) ?_
      intro lo hlo _
      have hc := good_count (F := F) (v := v₀) (a := a) b hlo
      have := card_filter_add_card_filter_not (s := range (Fintype.card F ^ Len F i))
        (fun t => good F i v₀ a b (lo + Fintype.card F ^ v₀ * t))
      rw [card_range] at this
      omega
    have ih' := ih v₀ hv₀lt
    have hmass := goodMass_le (F := F) i
    have hcast : ((Fintype.card F ^ Len F i - (Bb F i - (Dsum F i + 1)) * Bb F i : ℕ) : ℝ) =
        (Fintype.card F : ℝ) ^ Len F i * oneMinusRho (F := F) i := by
      unfold oneMinusRho
      rw [Nat.cast_sub hmass]
      have hpos : (0:ℝ) < Fintype.card F ^ Len F i := by positivity
      push_cast
      field_simp
    have hdec' : (Ecount (F := F) a b (M + 1) : ℝ) ≤ Ecount (F := F) a b v₀ *
        ((Fintype.card F : ℝ) ^ Len F i * oneMinusRho (F := F) i) := by
      rw [← hcast]; exact_mod_cast hdec
    rw [hcnt]
    calc (Ecount (F := F) a b (M + 1) : ℝ) ≤ Ecount (F := F) a b v₀ *
          ((Fintype.card F : ℝ) ^ Len F i * oneMinusRho (F := F) i) := hdec'
      _ ≤ ((Fintype.card F : ℝ) ^ v₀ * oneMinusRho (F := F) i ^ cnt F i v₀) *
          ((Fintype.card F : ℝ) ^ Len F i * oneMinusRho (F := F) i) := by
          gcongr
          have := oneMinusRho_nonneg (F := F) i
          positivity
      _ = (Fintype.card F : ℝ) ^ (v₀ + Len F i) * oneMinusRho (F := F) i ^ (cnt F i v₀ + 1) := by
          ring
      _ = _ := by rw [hL]
  · push Not at hex
    have hbad : ∀ j, bad F i a b (M + 1) j ↔ bad F i a b M j := by
      intro j
      unfold bad
      apply forall_congr'; intro β
      apply forall_congr'; intro hβ
      have := hex β hβ
      constructor
      · intro h hv; exact h (by omega)
      · intro h hv; exact h (by omega)
    have hcnt : cnt F i (M + 1) = cnt F i M := by
      unfold cnt
      rw [range_add_one, filter_insert]
      have hM : ¬ (typ M = i ∧ vpos F (M + 1) ≤ M + 1) := by
        rintro ⟨hβ, hv⟩
        have := hex M hβ
        have := vpos_ge (F := F) (M + 1)
        omega
      simp only [hM, ↓reduceIte]
      congr 1
      apply filter_congr
      intro β _
      have := hex β
      constructor
      · rintro ⟨hβ, hv⟩; exact ⟨hβ, by have := hex β hβ; omega⟩
      · rintro ⟨hβ, hv⟩; exact ⟨hβ, by omega⟩
    have hdec : Ecount (F := F) a b (M + 1) ≤ Ecount (F := F) a b M * Fintype.card F := by
      unfold Ecount
      rw [pow_succ]
      have hP : 0 < Fintype.card F ^ M := pow_pos q_pos _
      have heq : #{j ∈ range (Fintype.card F ^ M * Fintype.card F) | bad F i a b (M + 1) j} =
          #{j ∈ range (Fintype.card F ^ M * Fintype.card F) |
            bad F i a b M (j % Fintype.card F ^ M) ∧ (fun (_ _ : ℕ) => True)
              (j % Fintype.card F ^ M) (j / Fintype.card F ^ M)} := by
        congr 1
        apply filter_congr
        intro j _
        rw [hbad, bad_mod b le_rfl]; simp
      rw [heq]
      refine card_decomp _ _ _ hP _ (fun _ _ => True) ?_
      intro lo _ _
      simp
    rw [hcnt]
    have ih' := ih M (Nat.lt_succ_self M)
    calc (Ecount (F := F) a b (M + 1) : ℝ) ≤ Ecount (F := F) a b M * Fintype.card F := by
          exact_mod_cast hdec
      _ ≤ ((Fintype.card F : ℝ) ^ M * oneMinusRho (F := F) i ^ cnt F i M) * Fintype.card F := by
          gcongr
      _ = _ := by ring

end Bad

/-! ### Block layout -/

theorem Len_le (i : ℕ) : Len F i ≤ 9 * (i + 1) := by
  set e := edeg F i
  set N := Ngen F i with hN
  have hN1 : 1 ≤ N := Ngen_pos i
  have hN4 : N ^ 4 ≤ i + 1 := by
    have : N ^ 4 = (Fintype.card F ^ 4) ^ e := by rw [hN, Ngen, ← pow_mul, ← pow_mul, mul_comm]
    rw [this]
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · simp [e, edeg, h0]
    · exact (Nat.pow_log_le_self _ hpos.ne').trans (Nat.le_succ i)
  have heN : e ≤ N := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left q_ge_two _)
  have hD : Dsum F i ≤ N * N := Nat.mul_le_mul_right _ heN
  have hNN : N ≤ N * N := Nat.le_mul_of_pos_left _ hN1
  have hN2 : N * N ≤ i + 1 := by nlinarith
  unfold Len
  calc (N + 2) * (Dsum F i + 2) ≤ (N * N + 2) * (N * N + 2) := by gcongr
    _ = N ^ 4 + 4 * (N * N) + 4 := by ring
    _ ≤ 9 * (i + 1) := by omega

theorem sum_typ_le (s : ℕ) : ∑ γ ∈ range s, typ γ ≤ s := by
  have h : ∑ γ ∈ range s, typ γ = padicValNat 2 s.factorial := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [sum_range_succ, ih, Nat.factorial_succ, padicValNat.mul (by omega)
        (Nat.factorial_ne_zero s), typ, add_comm]
  rw [h]
  have := sub_one_mul_padicValNat_factorial (p := 2) s
  simp only [Nat.add_one_sub_one, one_mul] at this
  omega

theorem vpos_le (s : ℕ) : vpos F s ≤ 18 * s := by
  unfold vpos
  calc ∑ γ ∈ range s, Len F (typ γ) ≤ ∑ γ ∈ range s, 9 * (typ γ + 1) :=
        sum_le_sum fun γ _ => Len_le _
    _ = 9 * ∑ γ ∈ range s, typ γ + 9 * s := by
        rw [← mul_sum, sum_add_distrib]; simp; ring
    _ ≤ 18 * s := by have := sum_typ_le s; omega

theorem typ_count (s i : ℕ) : s / 2 ^ (i + 1) ≤ #{β ∈ range s | typ β = i} := by
  have h := card_le_card_of_injOn (s := range (s / 2 ^ (i + 1)))
    (t := (range s).filter (fun β => typ β = i)) (fun m => 2 ^ i * (2 * m + 1) - 1) ?_ ?_
  · simpa using h
  · intro m hm
    rw [mem_coe, mem_range] at hm
    rw [mem_coe, mem_filter, mem_range]
    have h1 : (m + 1) * 2 ^ (i + 1) ≤ s := (Nat.le_div_iff_mul_le (by positivity)).mp hm
    have h2 : 1 ≤ 2 ^ i * (2 * m + 1) := Nat.mul_pos (by positivity) (by omega)
    refine ⟨?_, ?_⟩
    · have : 2 ^ i * (2 * m + 1) ≤ (m + 1) * 2 ^ (i + 1) := by rw [pow_succ]; nlinarith
      show 2 ^ i * (2 * m + 1) - 1 < s
      omega
    · unfold typ
      rw [Nat.sub_add_cancel h2, padicValNat.mul (by positivity) (by omega),
        padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by omega), add_zero]
  · intro m _ m' _ h
    simp only at h
    have h2 : 1 ≤ 2 ^ i * (2 * m + 1) := Nat.mul_pos (by positivity) (by omega)
    have h3 : 1 ≤ 2 ^ i * (2 * m' + 1) := Nat.mul_pos (by positivity) (by omega)
    have : 2 ^ i * (2 * m + 1) = 2 ^ i * (2 * m' + 1) := by omega
    have := Nat.eq_of_mul_eq_mul_left (by positivity) this
    omega

theorem cnt_ge (i M : ℕ) : M / 18 / 2 ^ (i + 1) ≤ cnt F i M := by
  refine (typ_count (M / 18) i).trans (card_le_card ?_)
  intro β hβ
  rw [mem_filter, mem_range] at hβ ⊢
  have h1 := vpos_le (F := F) (β + 1)
  have h2 : 18 * (β + 1) ≤ M := by omega
  exact ⟨by omega, hβ.2, by omega⟩

/-! ### The sparse bound (1) -/

theorem W_le_Ecount {i : ℕ} (c0 : F) (a : ℕ) (b : Gen F i → ℕ) {n M : ℕ}
    (h : n ≤ Fintype.card F ^ M) : W F n (shiftPoly c0 a b) ≤ Ecount (F := F) a b M := by
  apply card_le_card
  intro j hj
  have hj' := mem_filter.mp hj
  refine mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp hj'.1) h), ?_⟩
  intro β hβ _ hg
  exact hj'.2 (T_eq_zero_of_good (i := i) β hβ c0 a b j hg)

theorem real_decay (x : ℝ) (hx : 1 < x) (lam : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1) (K₀ : ℕ)
    (hK₀ : 0 < K₀) : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ ∀ (M c : ℕ) (n : ℝ), 0 < n →
      (M : ℝ) / K₀ - 2 ≤ c → x ^ M ≤ x * n →
      x ^ M * lam ^ c ≤ lam ^ (-2 : ℝ) * x * n ^ (1 - η) := by
  set μ := lam ^ ((1 : ℝ) / K₀) with hμ
  have hK : (0 : ℝ) < K₀ := by exact_mod_cast hK₀
  have hμ0 : 0 < μ := Real.rpow_pos_of_pos hl0 _
  have hμ1 : μ < 1 := Real.rpow_lt_one hl0.le hl1 (by positivity)
  set η₀ := -Real.logb x μ
  have hη₀ : 0 < η₀ := by have := Real.logb_neg hx hμ0 hμ1; simp only [η₀]; linarith
  refine ⟨min η₀ (1 / 2), lt_min hη₀ (by norm_num), min_le_right _ _, ?_⟩
  intro M c n hn hc hM
  set η := min η₀ (1 / 2)
  have hx0 : 0 < x := by linarith
  have hμx : μ ≤ x ^ (-η) := by
    have : μ = x ^ (-η₀) := by
      simp only [η₀, neg_neg]; rw [Real.rpow_logb hx0 hx.ne' hμ0]
    rw [this]
    exact Real.rpow_le_rpow_of_exponent_le hx.le (by simp [η])
  have h1 : lam ^ c ≤ lam ^ ((M : ℝ) / K₀ - 2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hl0 hl1.le hc
  have h2 : lam ^ ((M : ℝ) / K₀ - 2) = lam ^ (-2 : ℝ) * μ ^ M := by
    rw [sub_eq_add_neg, Real.rpow_add hl0, mul_comm, hμ, ← Real.rpow_natCast, ← Real.rpow_mul hl0.le]
    congr 2; field_simp
  have hy0 : 0 < x ^ M := pow_pos hx0 M
  have h3 : x ^ M * μ ^ M ≤ (x ^ M) ^ (1 - η) := by
    calc x ^ M * μ ^ M ≤ x ^ M * (x ^ (-η)) ^ M := by gcongr
      _ = (x ^ M) ^ (1 - η) := by
          rw [← Real.rpow_natCast (x ^ (-η)) M, ← Real.rpow_natCast x M, ← Real.rpow_mul hx0.le,
            ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
          congr 1; ring
  have hη1 : 0 ≤ 1 - η := by have : η ≤ 1 / 2 := min_le_right _ _; linarith
  have h4 : (x ^ M) ^ (1 - η) ≤ x * n ^ (1 - η) := by
    calc (x ^ M) ^ (1 - η) ≤ (x * n) ^ (1 - η) := Real.rpow_le_rpow hy0.le hM hη1
      _ = x ^ (1 - η) * n ^ (1 - η) := Real.mul_rpow hx0.le hn.le
      _ ≤ x ^ (1 : ℝ) * n ^ (1 - η) := by
          gcongr
          · exact hx.le
          · have : 0 < η := lt_min hη₀ (by norm_num)
            linarith
      _ = x * n ^ (1 - η) := by rw [Real.rpow_one]
  have hl2 : 0 < lam ^ (-2 : ℝ) := Real.rpow_pos_of_pos hl0 _
  calc x ^ M * lam ^ c ≤ x ^ M * (lam ^ (-2 : ℝ) * μ ^ M) := by rw [← h2]; gcongr
    _ = lam ^ (-2 : ℝ) * (x ^ M * μ ^ M) := by ring
    _ ≤ lam ^ (-2 : ℝ) * (x * n ^ (1 - η)) := mul_le_mul_of_nonneg_left (h3.trans h4) hl2.le
    _ = _ := by ring

/-- **Inequality (1)**: for each type, the shifts have `O(n^(1-η))` nonzero coordinates. -/
theorem sparse (i : ℕ) : ∃ K η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n →
    ∀ (c0 : F) (a : ℕ) (b : Gen F i → ℕ), (W F n (shiftPoly c0 a b) : ℝ) ≤ K * (n : ℝ) ^ (1 - η) := by
  set lam := max (oneMinusRho (F := F) i) (1 / 2)
  have hl0 : 0 < lam := lt_max_of_lt_right (by norm_num)
  have hl1 : lam < 1 := max_lt (oneMinusRho_lt_one i) (by norm_num)
  set K₀ := 18 * 2 ^ (i + 1)
  have hx : (1 : ℝ) < Fintype.card F := by exact_mod_cast q_ge_two
  obtain ⟨η, hη0, hη1, hdec⟩ := real_decay (Fintype.card F) hx lam hl0 hl1 K₀ (by positivity)
  refine ⟨lam ^ (-2 : ℝ) * Fintype.card F, η, hη0, hη1, by positivity, ?_⟩
  intro n hn c0 a b
  set M := Nat.log (Fintype.card F) n + 1
  have hnM : n ≤ Fintype.card F ^ M := (Nat.lt_pow_succ_log_self q_ge_two n).le
  have hMn : Fintype.card F ^ M ≤ Fintype.card F * n := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  have hW := W_le_Ecount c0 a b hnM
  have hE := Ecount_le (F := F) (a := a) b M
  have hcnt := cnt_ge (F := F) i M
  have hρ : oneMinusRho (F := F) i ^ cnt F i M ≤ lam ^ cnt F i M :=
    pow_le_pow_left₀ (oneMinusRho_nonneg i) (le_max_left _ _) _
  have hc : (M : ℝ) / K₀ - 2 ≤ (cnt F i M : ℝ) := by
    have h1 : ((M / 18 / 2 ^ (i + 1) : ℕ) : ℝ) ≤ cnt F i M := by exact_mod_cast hcnt
    have h2 : (M : ℝ) / K₀ - 2 ≤ ((M / 18 / 2 ^ (i + 1) : ℕ) : ℝ) := by
      rw [Nat.div_div_eq_div_mul]
      have := Nat.lt_div_mul_add (a := M) (b := 18 * 2 ^ (i + 1)) (by positivity)
      have h3 : (M : ℝ) < (M / (18 * 2 ^ (i + 1)) : ℕ) * K₀ + K₀ := by exact_mod_cast this
      have hK : (0 : ℝ) < K₀ := by positivity
      rw [div_sub' hK.ne', div_le_iff₀ hK]
      nlinarith
    linarith
  have hMn' : (Fintype.card F : ℝ) ^ M ≤ Fintype.card F * n := by exact_mod_cast hMn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  calc (W F n (shiftPoly c0 a b) : ℝ) ≤ Ecount (F := F) a b M := by exact_mod_cast hW
    _ ≤ (Fintype.card F : ℝ) ^ M * oneMinusRho (F := F) i ^ cnt F i M := hE
    _ ≤ (Fintype.card F : ℝ) ^ M * lam ^ cnt F i M := by gcongr
    _ ≤ lam ^ (-2 : ℝ) * Fintype.card F * (n : ℝ) ^ (1 - η) := hdec M _ n hn' hc hMn'

/-! ### Polynomially many distinct projections -/

theorem genPoly_pow_mod {i n Q : ℕ} (c : Gen F i) (hQ : ∃ e, Q = Fintype.card F ^ e)
    (hnQ : n ≤ Q) : X ^ n ∣ genPoly c ^ Q - 1 := by
  obtain ⟨e, rfl⟩ := hQ
  rw [pow_eq_expand, ← map_one (expand F (Fintype.card F ^ e)), ← map_sub]
  obtain ⟨r, hr⟩ := X_dvd_genPoly_sub_one c
  rw [hr, map_mul, expand_X]
  exact dvd_mul_of_dvd_left (pow_dvd_pow X hnQ) _

theorem shiftPoly_mod {i n Q : ℕ} (c0 : F) (a : ℕ) (b : Gen F i → ℕ)
    (hQ : ∃ e, Q = Fintype.card F ^ e) (hnQ : n ≤ Q) :
    X ^ n ∣ shiftPoly c0 a b - shiftPoly c0 a (fun c => b c % Q) := by
  set I := Ideal.span {(X : F[X]) ^ n}
  have hmem : ∀ x y : F[X], Ideal.Quotient.mk I x = Ideal.Quotient.mk I y → X ^ n ∣ x - y := by
    intro x y h
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
    exact h
  apply hmem
  have hone : ∀ c : Gen F i, Ideal.Quotient.mk I (genPoly c) ^ Q = 1 := by
    intro c
    rw [← map_pow, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact genPoly_pow_mod c hQ hnQ
  unfold shiftPoly
  simp only [map_mul, map_prod, map_pow]
  congr 1
  apply prod_congr rfl
  intro c _
  conv_lhs => rw [← Nat.div_add_mod (b c) Q, pow_add, pow_mul, hone c, one_pow, one_mul]

variable (F) in
/-- The shift parameters `(c₀, a, b)` with `a < n` and every `b_c < q^(log_q n + 1)`. -/
noncomputable def projSet (i n : ℕ) : Finset (Fin n → F) :=
  ((univ : Finset F) ×ˢ (range n ×ˢ
      Fintype.piFinset (fun _ : Gen F i => range (Fintype.card F ^ (Nat.log (Fintype.card F) n + 1))))).image
    fun p => Φ F n (shiftPoly p.1 p.2.1 p.2.2)

theorem Φ_shift_mem (i n : ℕ) (hn : 1 ≤ n) (c0 : F) (a : ℕ) (b : Gen F i → ℕ) :
    Φ F n (shiftPoly c0 a b) ∈ projSet F i n := by
  set Q := Fintype.card F ^ (Nat.log (Fintype.card F) n + 1)
  have hQ0 : 0 < Q := pow_pos q_pos _
  have hnQ : n ≤ Q := (Nat.lt_pow_succ_log_self q_ge_two n).le
  unfold projSet
  rw [mem_image]
  by_cases ha : a < n
  · refine ⟨(c0, a, fun c => b c % Q), ?_, ?_⟩
    · simp only [mem_product, mem_univ, mem_range, Fintype.mem_piFinset, true_and]
      exact ⟨ha, fun c => Nat.mod_lt _ hQ0⟩
    · exact (Φ_congr (shiftPoly_mod c0 a b ⟨_, rfl⟩ hnQ)).symm
  · refine ⟨(0, 0, fun _ => 0), ?_, ?_⟩
    · simp only [mem_product, mem_univ, mem_range, Fintype.mem_piFinset, true_and]
      exact ⟨by omega, fun _ => hQ0⟩
    · have h0 : shiftPoly (0 : F) 0 (fun _ : Gen F i => 0) = 0 := by simp [shiftPoly]
      simp only
      rw [h0, Φ_zero]
      have : X ^ n ∣ shiftPoly c0 a b - 0 := by
        rw [sub_zero, shiftPoly]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow X (by omega)) _) _
      rw [Φ_congr this, Φ_zero]

theorem card_projSet (i n : ℕ) (hn : 1 ≤ n) :
    (projSet F i n).card ≤ (Fintype.card F * n) ^ (Ngen F i + 1) := by
  unfold projSet
  refine card_image_le.trans ?_
  rw [card_product, card_product, card_univ, card_range, Fintype.card_piFinset, prod_const,
    card_range, card_univ]
  have hcard : Fintype.card (Gen F i) = Ngen F i := by simp [Ngen, Gen]
  rw [hcard]
  have hQ : Fintype.card F ^ (Nat.log (Fintype.card F) n + 1) ≤ Fintype.card F * n := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  have h1 : Fintype.card F * n ≥ 1 := Nat.mul_pos q_pos hn
  calc Fintype.card F * (n * (Fintype.card F ^ (Nat.log (Fintype.card F) n + 1)) ^ Ngen F i)
      = (Fintype.card F * n) * (Fintype.card F ^ (Nat.log (Fintype.card F) n + 1)) ^ Ngen F i := by
        ring
    _ ≤ (Fintype.card F * n) * (Fintype.card F * n) ^ Ngen F i := by gcongr
    _ = _ := by ring

/-! ### Every finitely generated monoid sits in one shift family -/

variable (F) in
/-- The shifts treated by blocks of type `i`. -/
def Sset (i : ℕ) : Set F[X] := {h | ∃ (c0 : F) (a : ℕ) (b : Gen F i → ℕ), h = shiftPoly c0 a b}

theorem shiftPoly_mul {i : ℕ} (c0 c0' : F) (a a' : ℕ) (b b' : Gen F i → ℕ) :
    shiftPoly c0 a b * shiftPoly c0' a' b' = shiftPoly (c0 * c0') (a + a') (b + b') := by
  unfold shiftPoly
  simp only [Pi.add_apply, pow_add, prod_mul_distrib, map_mul]
  ring

variable (F) in
/-- `Sset i` as a submonoid. -/
noncomputable def Ssub (i : ℕ) : Submonoid F[X] where
  carrier := Sset F i
  mul_mem' := by
    rintro _ _ ⟨c0, a, b, rfl⟩ ⟨c0', a', b', rfl⟩
    exact ⟨_, _, _, shiftPoly_mul c0 c0' a a' b b'⟩
  one_mem' := ⟨1, 0, fun _ => 0, by simp [shiftPoly]⟩

theorem ite_neg' {α : Type*} {p : Prop} [Decidable p] (h : ¬p) (a b : α) :
    (if p then a else b) = b := by simp [h]

theorem genPoly_surj {i : ℕ} (P : F[X]) (h0 : P.coeff 0 = 1) (hd : P.natDegree ≤ edeg F i) :
    genPoly (i := i) (fun k => P.coeff (k.1 + 1)) = P := by
  ext m
  unfold genPoly
  rw [coeff_add, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rcases m with _ | m
  · simp [h0]
  · rw [coeff_one, ite_neg' (by omega), zero_add]
    by_cases hm : m < edeg F i
    · rw [sum_eq_single ⟨m, hm⟩]
      · simp
      · intro k _ hk
        rw [ite_neg']
        intro h; apply hk; ext; simp only at h ⊢; omega
      · simp
    · rw [sum_eq_zero]
      · symm; apply coeff_eq_zero_of_natDegree_lt; omega
      · intro k _
        rw [ite_neg']; have := k.2; omega

theorem mem_Sset_of_natDegree {i : ℕ} (g : F[X]) (hg : g.natDegree ≤ edeg F i) : g ∈ Sset F i := by
  by_cases g0 : g = 0
  · exact ⟨0, 0, fun _ => 0, by simp [g0, shiftPoly]⟩
  obtain ⟨r, hr, hdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd g g0 0
  rw [C_0, sub_zero] at hr hdvd
  rw [X_dvd_iff] at hdvd
  have hr0 : r ≠ 0 := by rintro rfl; simp at hdvd
  set m := rootMultiplicity 0 g
  set c := r.coeff 0
  set P := C c⁻¹ * r
  have hP0 : P.coeff 0 = 1 := by simp [P, coeff_C_mul, inv_mul_cancel₀ hdvd, c]
  have hPd : P.natDegree ≤ edeg F i := by
    have h1 : P.natDegree = r.natDegree := natDegree_C_mul (inv_ne_zero hdvd)
    have h2 : g.natDegree = m + r.natDegree := by
      rw [hr, natDegree_mul (pow_ne_zero _ X_ne_zero) hr0, natDegree_X_pow]
    omega
  set cc : Gen F i := fun k => P.coeff (k.1 + 1)
  refine ⟨c, m, Pi.single cc 1, ?_⟩
  unfold shiftPoly
  rw [Fintype.prod_eq_single cc (fun c' hc' => by rw [Pi.single_eq_of_ne hc', pow_zero]),
    Pi.single_eq_same, pow_one, genPoly_surj P hP0 hPd, hr]
  simp only [P, ← mul_assoc, mul_comm (C c) (X ^ m)]
  rw [mul_assoc (X ^ m), ← C_mul, mul_inv_cancel₀ hdvd, C_1, mul_one]

theorem edeg_pow (E : ℕ) : edeg F ((Fintype.card F ^ 4) ^ E) = E := by
  unfold edeg
  exact Nat.log_pow (by have := q_ge_two (F := F); nlinarith [Nat.pow_le_pow_left this 4]) E

/-- A finitely generated submonoid lies in one shift family. -/
theorem closure_le_Ssub (G : Finset F[X]) : ∃ i, Submonoid.closure (G : Set F[X]) ≤ Ssub F i := by
  refine ⟨(Fintype.card F ^ 4) ^ (G.sup natDegree), ?_⟩
  rw [Submonoid.closure_le]
  intro g hg
  apply mem_Sset_of_natDegree
  rw [edeg_pow]
  exact le_sup (f := natDegree) (mem_coe.mp hg)

end GeLeEssentialComponents

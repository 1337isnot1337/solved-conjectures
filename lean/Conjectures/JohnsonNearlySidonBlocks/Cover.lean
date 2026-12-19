import Conjectures.JohnsonNearlySidonBlocks.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.LinearCombination

/-!
# A simultaneous cover of a cyclic group

For `h` and `q` fixed there are moduli `L = ∏_{j<h} (p + jD)` (`p ≡ 1 mod D`) and sets
`C_i ⊆ [0, L)` of size at most `p + 2H` (`H` independent of `p`) such that for any `h`
**distinct** colours and any signs, the signed sums of the `C_i` cover every residue mod `L`.
-/

namespace JohnsonNearlySidonBlocks

open Finset Matrix

variable (h q : ℕ)

/-- The signed Vandermonde matrix `V_{jk} = ε_k τ_k^j`. -/
def Vmat (τ : Fin h → Fin q) (r : ℕ) : Matrix (Fin h) (Fin h) ℤ :=
  fun j k => sgn r k * ((τ k : ℕ) : ℤ) ^ (j : ℕ)

lemma Vmat_eq (τ : Fin h → Fin q) (r : ℕ) :
    Vmat h q τ r = (vandermonde (fun k => ((τ k : ℕ) : ℤ)))ᵀ * diagonal (fun k => sgn r k) := by
  ext j k
  simp [Vmat, vandermonde, mul_diagonal, mul_comm]

lemma det_Vmat_ne_zero {τ : Fin h → Fin q} (hτ : Function.Injective τ) (r : ℕ) :
    (Vmat h q τ r).det ≠ 0 := by
  rw [Vmat_eq, det_mul, det_transpose, det_vandermonde, det_diagonal]
  refine mul_ne_zero (prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun j hj => ?_)
    (prod_ne_zero_iff.2 fun k _ => ?_)
  · rw [sub_ne_zero]
    intro heq
    have h1 : τ j = τ i := Fin.ext (by exact_mod_cast heq)
    have := hτ h1
    simp only [mem_Ioi] at hj
    exact (ne_of_gt hj) this
  · rcases sgn_cases r k with hk | hk <;> simp [hk]

/-- All admissible choices of distinct colours and sign patterns. -/
def choices : Finset ((Fin h → Fin q) × ℕ) :=
  (univ.filter fun τ : Fin h → Fin q => Function.Injective τ) ×ˢ range (h + 1)

lemma mem_choices {τ : Fin h → Fin q} {r : ℕ} (hτ : Function.Injective τ) (hr : r ≤ h) :
    (τ, r) ∈ choices h q := by
  simp [choices, hτ]; omega

/-- The common multiple `D` of `h!` and all the determinants. -/
def Dval : ℤ := (h.factorial : ℤ) * ∏ c ∈ choices h q, |(Vmat h q c.1 c.2).det|

lemma Dval_pos : 0 < Dval h q := by
  unfold Dval
  refine mul_pos (by exact_mod_cast Nat.factorial_pos h) (prod_pos fun c hc => ?_)
  simp only [choices, mem_product, mem_filter, mem_univ, true_and] at hc
  exact abs_pos.2 (det_Vmat_ne_zero h q hc.1 c.2)

lemma det_dvd_Dval {c : (Fin h → Fin q) × ℕ} (hc : c ∈ choices h q) :
    (Vmat h q c.1 c.2).det ∣ Dval h q := by
  unfold Dval
  exact Dvd.dvd.mul_left ((self_dvd_abs _).trans (dvd_prod_of_mem _ hc)) _

lemma sub_dvd_Dval {j j' : ℕ} (hj : j < h) (hj' : j' < h) (hne : j ≠ j') :
    ((j : ℤ) - j') ∣ Dval h q := by
  unfold Dval
  refine Dvd.dvd.mul_right ?_ _
  rw [← Int.natAbs_dvd]
  have h1 : 0 < ((j : ℤ) - j').natAbs := by omega
  have h2 : ((j : ℤ) - j').natAbs ≤ h := by omega
  exact Int.natCast_dvd_natCast.2 (Nat.dvd_factorial h1 h2)

/-- `E = V⁻¹ diag(0, D, …, (h-1)D) V`, written integrally with the adjugate. -/
@[irreducible] def Emat (τ : Fin h → Fin q) (r : ℕ) : Matrix (Fin h) (Fin h) ℤ :=
  adjugate (Vmat h q τ r) * diagonal (fun j : Fin h => (j : ℤ) * (Dval h q / (Vmat h q τ r).det)) *
    Vmat h q τ r

lemma Vmat_mul_Emat {c : (Fin h → Fin q) × ℕ} (hc : c ∈ choices h q) :
    Vmat h q c.1 c.2 * Emat h q c.1 c.2 =
      diagonal (fun j : Fin h => (j : ℤ) * Dval h q) * Vmat h q c.1 c.2 := by
  unfold Emat
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_adjugate, smul_mul, Matrix.one_mul]
  congr 1
  ext a b
  by_cases hab : a = b
  · subst hab
    simp only [Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul]
    rw [mul_left_comm, Int.mul_ediv_cancel' (det_dvd_Dval h q hc)]
  · simp [Matrix.smul_apply, diagonal_apply_ne _ hab]

/-- The kernel basis `B = pI + E`. -/
@[irreducible] def Bmat (p : ℤ) (τ : Fin h → Fin q) (r : ℕ) : Matrix (Fin h) (Fin h) ℤ :=
  p • (1 : Matrix (Fin h) (Fin h) ℤ) + Emat h q τ r

lemma Bmat_eq (p : ℤ) (τ : Fin h → Fin q) (r : ℕ) :
    Bmat h q p τ r = p • (1 : Matrix (Fin h) (Fin h) ℤ) + Emat h q τ r := by
  unfold Bmat; rfl

lemma Vmat_mul_Bmat (p : ℤ) {c : (Fin h → Fin q) × ℕ} (hc : c ∈ choices h q) :
    Vmat h q c.1 c.2 * Bmat h q p c.1 c.2 =
      diagonal (fun j : Fin h => p + (j : ℤ) * Dval h q) * Vmat h q c.1 c.2 := by
  rw [Bmat_eq, Matrix.mul_add, Vmat_mul_Emat h q hc, Matrix.mul_smul, Matrix.mul_one]
  have : diagonal (fun j : Fin h => p + (j : ℤ) * Dval h q) =
      p • (1 : Matrix (Fin h) (Fin h) ℤ) + diagonal (fun j : Fin h => (j : ℤ) * Dval h q) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, diagonal_apply_eq,
        smul_eq_mul, mul_one]
    · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hab,
        diagonal_apply_ne _ hab, smul_eq_mul, mul_zero, add_zero]
  rw [this, Matrix.add_mul, smul_mul, Matrix.one_mul]

lemma det_Bmat (p : ℤ) {c : (Fin h → Fin q) × ℕ} (hc : c ∈ choices h q) :
    (Bmat h q p c.1 c.2).det = ∏ j : Fin h, (p + (j : ℤ) * Dval h q) := by
  have hc' : Function.Injective c.1 := by
    simp only [choices, mem_product, mem_filter, mem_univ, true_and] at hc
    exact hc.1
  have hV := det_Vmat_ne_zero h q hc' c.2
  have h1 : (Vmat h q c.1 c.2).det * (Bmat h q p c.1 c.2).det =
      (∏ j : Fin h, (p + (j : ℤ) * Dval h q)) * (Vmat h q c.1 c.2).det := by
    rw [← det_mul, Vmat_mul_Bmat h q p hc, det_mul, det_diagonal]
  rw [mul_comm (∏ j : Fin h, (p + (j : ℤ) * Dval h q))] at h1
  exact mul_left_cancel₀ hV h1

/-- A bound `H` for all absolute row sums of all the matrices `E`. -/
def Hval : ℤ := ∑ c ∈ choices h q, ∑ k : Fin h, ∑ l : Fin h, |Emat h q c.1 c.2 k l|

lemma Hval_nonneg : 0 ≤ Hval h q :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

lemma row_le_Hval {c : (Fin h → Fin q) × ℕ} (hc : c ∈ choices h q) (k : Fin h) :
    ∑ l : Fin h, |Emat h q c.1 c.2 k l| ≤ Hval h q := by
  unfold Hval
  set F : (Fin h → Fin q) × ℕ → Fin h → Fin h → ℤ := fun c k l => |Emat h q c.1 c.2 k l| with hF
  have h1 : ∑ l : Fin h, F c k l ≤ ∑ k : Fin h, ∑ l : Fin h, F c k l :=
    single_le_sum (f := fun k => ∑ l : Fin h, F c k l)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ k)
  have h2 : ∑ k : Fin h, ∑ l : Fin h, F c k l ≤ ∑ c ∈ choices h q, ∑ k : Fin h, ∑ l : Fin h, F c k l :=
    single_le_sum (f := fun c => ∑ k : Fin h, ∑ l : Fin h, F c k l)
      (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) hc
  exact h1.trans h2

/-- Reduction modulo a diagonally dominant integer matrix `B = pI + E` into a box. -/
lemma reduce_box {n : ℕ} (B E : Matrix (Fin n) (Fin n) ℤ) (p H : ℤ)
    (hB : B = p • (1 : Matrix (Fin n) (Fin n) ℤ) + E) (hp : 0 < p) (hH0 : 0 ≤ H)
    (hH : ∀ k, ∑ l, |E k l| ≤ H) (hdet : 0 < B.det) (x : Fin n → ℤ) :
    ∃ y : Fin n → ℤ, ∀ k, -H ≤ (x - B *ᵥ y) k ∧ (x - B *ᵥ y) k < p + H := by
  set δ := B.det with hδ
  set u := adjugate B *ᵥ x with hu
  set y : Fin n → ℤ := fun k => u k / δ with hy
  set ρ : Fin n → ℤ := fun k => u k % δ with hρ
  refine ⟨y, fun k => ?_⟩
  have hsplit : u = δ • y + ρ := funext fun k => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy, hρ]
    exact (Int.mul_ediv_add_emod (u k) δ).symm
  have hBu : B *ᵥ u = δ • x := by
    rw [hu, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  have key : δ • (x - B *ᵥ y) = B *ᵥ ρ := by
    have h1 : B *ᵥ u = δ • (B *ᵥ y) + B *ᵥ ρ := by rw [hsplit, mulVec_add, mulVec_smul]
    rw [smul_sub, ← hBu, h1]; abel
  have hk := congrFun key k
  simp only [Pi.smul_apply, smul_eq_mul] at hk
  have hexp : (B *ᵥ ρ) k = p * ρ k + ∑ l, E k l * ρ l := by
    rw [hB, add_mulVec, smul_mulVec, one_mulVec]
    simp [mulVec, dotProduct]
  rw [hexp] at hk
  have hρ0 : ∀ l, 0 ≤ ρ l := fun l => Int.emod_nonneg _ (ne_of_gt hdet)
  have hρ1 : ∀ l, ρ l ≤ δ - 1 := fun l => by
    have := Int.emod_lt_of_pos (u l) hdet; simp only [hρ]; omega
  have hbound : |∑ l, E k l * ρ l| ≤ H * (δ - 1) := by
    calc |∑ l, E k l * ρ l| ≤ ∑ l, |E k l * ρ l| := abs_sum_le_sum_abs _ _
      _ = ∑ l, |E k l| * ρ l := sum_congr rfl fun l _ => by rw [abs_mul, abs_of_nonneg (hρ0 l)]
      _ ≤ ∑ l, |E k l| * (δ - 1) :=
          sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hρ1 l) (abs_nonneg _)
      _ = (∑ l, |E k l|) * (δ - 1) := by rw [sum_mul]
      _ ≤ H * (δ - 1) := mul_le_mul_of_nonneg_right (hH k) (by linarith)
  rw [abs_le] at hbound
  have hρk0 := hρ0 k
  have hρk1 := hρ1 k
  constructor
  · by_contra hc
    push Not at hc
    have : δ * (x - B *ᵥ y) k ≤ δ * (-H - 1) := mul_le_mul_of_nonneg_left (by omega) hdet.le
    nlinarith
  · by_contra hc
    push Not at hc
    have : δ * (p + H) ≤ δ * (x - B *ᵥ y) k := mul_le_mul_of_nonneg_left hc hdet.le
    nlinarith

/-! ## The moduli and the colour vectors -/

/-- `p = 1 + Dκ`. -/
def pval (κ : ℤ) : ℤ := 1 + Dval h q * κ

/-- The moduli `m_j = p + jD`. -/
def mval (κ : ℤ) (j : Fin h) : ℤ := pval h q κ + (j : ℤ) * Dval h q

/-- `L = ∏ m_j`. -/
def Lval (κ : ℤ) : ℤ := ∏ j : Fin h, mval h q κ j

lemma mval_pos {κ : ℤ} (hκ : 0 ≤ κ) (j : Fin h) : 0 < mval h q κ j := by
  have := Dval_pos h q
  unfold mval pval
  have : 0 ≤ Dval h q * κ := mul_nonneg this.le hκ
  have : 0 ≤ (j : ℤ) * Dval h q := mul_nonneg (by positivity) (Dval_pos h q).le
  linarith

lemma Lval_pos {κ : ℤ} (hκ : 0 ≤ κ) : 0 < Lval h q κ :=
  prod_pos fun j _ => mval_pos h q hκ j

lemma isCoprime_mval_D (κ : ℤ) (j : Fin h) : IsCoprime (mval h q κ j) (Dval h q) :=
  ⟨1, -(κ + j), by unfold mval pval; ring⟩

lemma isCoprime_mval_det (κ : ℤ) {c : (Fin h → Fin q) × ℕ} (hc : c ∈ choices h q) (j : Fin h) :
    IsCoprime ((Vmat h q c.1 c.2).det) (mval h q κ j) :=
  (IsCoprime.of_isCoprime_of_dvd_right (isCoprime_mval_D h q κ j) (det_dvd_Dval h q hc)).symm

lemma isCoprime_mval (κ : ℤ) {j j' : Fin h} (hne : j ≠ j') :
    IsCoprime (mval h q κ j) (mval h q κ j') := by
  have h1 : IsCoprime (mval h q κ j) (((j' : ℕ) : ℤ) - (j : ℕ)) :=
    IsCoprime.of_isCoprime_of_dvd_right (isCoprime_mval_D h q κ j)
      (sub_dvd_Dval h q j'.2 j.2 (fun h => hne (Fin.ext h).symm))
  have h2 := (h1.mul_right (isCoprime_mval_D h q κ j)).add_mul_left_right 1
  have : mval h q κ j' = (((j' : ℕ) : ℤ) - (j : ℕ)) * Dval h q + mval h q κ j * 1 := by
    unfold mval; ring
  rw [this]; exact h2

/-- CRT idempotents: `e_j ≡ 1 (mod m_j)` and `e_j ≡ 0 (mod m_{j'})` for `j' ≠ j`. -/
lemma exists_idem (κ : ℤ) (j : Fin h) :
    ∃ e : ℤ, mval h q κ j ∣ e - 1 ∧ ∀ j' : Fin h, j' ≠ j → mval h q κ j' ∣ e := by
  have hc : IsCoprime (∏ j' ∈ univ.erase j, mval h q κ j') (mval h q κ j) :=
    IsCoprime.prod_left fun j' hj' => isCoprime_mval h q κ (mem_erase.1 hj').1
  obtain ⟨γ, δ, hγ⟩ := hc
  refine ⟨γ * ∏ j' ∈ univ.erase j, mval h q κ j', ⟨-δ, by linarith⟩, fun j' hj' => ?_⟩
  exact Dvd.dvd.mul_left (dvd_prod_of_mem _ (mem_erase.2 ⟨hj', mem_univ _⟩)) _

/-- The idempotents chosen once and for all. -/
noncomputable def idem (κ : ℤ) (j : Fin h) : ℤ := (exists_idem h q κ j).choose

/-- The colour vector `v_i ≡ i^j (mod m_j)`. -/
noncomputable def vcol (κ : ℤ) (i : ℕ) : ℤ := ∑ j : Fin h, (i : ℤ) ^ (j : ℕ) * idem h q κ j

lemma vcol_mod (κ : ℤ) (i : ℕ) (j : Fin h) :
    mval h q κ j ∣ vcol h q κ i - (i : ℤ) ^ (j : ℕ) := by
  unfold vcol
  rw [← add_sum_erase _ _ (mem_univ j)]
  have h1 := (exists_idem h q κ j).choose_spec.1
  have : (i : ℤ) ^ (j : ℕ) * idem h q κ j + ∑ x ∈ univ.erase j, (i : ℤ) ^ (x : ℕ) * idem h q κ x -
      (i : ℤ) ^ (j : ℕ) = (i : ℤ) ^ (j : ℕ) * (idem h q κ j - 1) +
        ∑ x ∈ univ.erase j, (i : ℤ) ^ (x : ℕ) * idem h q κ x := by ring
  rw [this]
  refine dvd_add (Dvd.dvd.mul_left h1 _) (dvd_sum fun x hx => Dvd.dvd.mul_left ?_ _)
  exact (exists_idem h q κ x).choose_spec.2 j (mem_erase.1 hx).1.symm

/-- The digit sets `C_i = {x v_i mod L : -H ≤ x < p + H}`. -/
noncomputable def Cset (κ : ℤ) (i : ℕ) : Finset ℤ :=
  (Ico (-Hval h q) (pval h q κ + Hval h q)).image fun x => (x * vcol h q κ i) % Lval h q κ

lemma Cset_subset {κ : ℤ} (hκ : 0 ≤ κ) (i : ℕ) : ∀ w ∈ Cset h q κ i, 0 ≤ w ∧ w < Lval h q κ := by
  intro w hw
  simp only [Cset, mem_image] at hw
  obtain ⟨x, -, rfl⟩ := hw
  exact ⟨Int.emod_nonneg _ (ne_of_gt (Lval_pos h q hκ)), Int.emod_lt_of_pos _ (Lval_pos h q hκ)⟩

lemma card_Cset_le {κ : ℤ} (hκ : 0 ≤ κ) (i : ℕ) :
    ((Cset h q κ i).card : ℤ) ≤ pval h q κ + 2 * Hval h q := by
  have h1 := card_image_le (s := Ico (-Hval h q) (pval h q κ + Hval h q))
    (f := fun x => (x * vcol h q κ i) % Lval h q κ)
  have h2 : ((Ico (-Hval h q) (pval h q κ + Hval h q)).card : ℤ) ≤ pval h q κ + 2 * Hval h q := by
    have := Hval_nonneg h q
    have : 0 ≤ Dval h q * κ := mul_nonneg (Dval_pos h q).le hκ
    rw [Int.card_Ico]; unfold pval at *; omega
  unfold Cset
  exact le_trans (by exact_mod_cast h1) h2

/-- **The simultaneous modular cover.** For distinct colours `τ` and any sign pattern, every
residue modulo `L` is a signed sum of digits from the `C_{τ k}`. -/
theorem cover {κ : ℤ} (hκ : 0 ≤ κ) {τ : Fin h → Fin q} (hτ : Function.Injective τ) {r : ℕ}
    (hr : r ≤ h) (t : ℤ) :
    ∃ w : Fin h → ℤ, (∀ k, w k ∈ Cset h q κ (τ k)) ∧
      Lval h q κ ∣ ∑ k, sgn r k * w k - t := by
  have hc := mem_choices h q hτ hr
  set V := Vmat h q τ r with hV
  -- initial solution
  have hcop : ∀ j, IsCoprime V.det (mval h q κ j) := fun j => isCoprime_mval_det h q κ hc j
  choose α β hαβ using hcop
  set x0 : Fin h → ℤ := adjugate V *ᵥ fun j => t * α j with hx0
  have hVx0 : ∀ j, mval h q κ j ∣ (V *ᵥ x0) j - t := by
    intro j
    have : V *ᵥ x0 = V.det • fun j => t * α j := by
      rw [hx0, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
    rw [this]
    refine ⟨-(t * β j), ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    have := hαβ j
    linear_combination t * this
  -- reduce into the box
  obtain ⟨y, hy⟩ := reduce_box (Bmat h q (pval h q κ) τ r) (Emat h q τ r) (pval h q κ) (Hval h q)
    (Bmat_eq h q _ τ r) (by have := mval_pos h q hκ; unfold pval; have := Dval_pos h q; nlinarith)
    (Hval_nonneg h q) (row_le_Hval h q hc)
    (by rw [det_Bmat h q _ hc]; exact prod_pos fun j _ => mval_pos h q hκ j) x0
  set x := x0 - Bmat h q (pval h q κ) τ r *ᵥ y with hx
  have hVx : ∀ j, mval h q κ j ∣ (V *ᵥ x) j - t := by
    intro j
    have hVB := Vmat_mul_Bmat h q (pval h q κ) hc
    have : V *ᵥ x = V *ᵥ x0 - diagonal (fun j : Fin h => pval h q κ + (j : ℤ) * Dval h q) *ᵥ
        (V *ᵥ y) := by
      rw [hx, mulVec_sub, mulVec_mulVec, mulVec_mulVec]
      simp only at hVB
      rw [← hV] at hVB
      rw [hVB]
      simp only [← mulVec_mulVec]
    rw [this, Pi.sub_apply, mulVec_diagonal]
    have := hVx0 j
    have h2 : mval h q κ j ∣ (pval h q κ + (j : ℤ) * Dval h q) * (V *ᵥ y) j :=
      Dvd.dvd.mul_right (by unfold mval; exact dvd_rfl) _
    have := dvd_sub this h2
    convert this using 1; ring
  refine ⟨fun k => (x k * vcol h q κ (τ k)) % Lval h q κ, fun k => ?_, ?_⟩
  · simp only [Cset, mem_image, mem_Ico]
    exact ⟨x k, ⟨(hy k).1, (hy k).2⟩, rfl⟩
  · refine prod_dvd_of_coprime (fun j _ j' _ hne => isCoprime_mval h q κ hne) fun j _ => ?_
    have hrow : (V *ᵥ x) j = ∑ k, sgn r k * (x k * ((τ k : ℕ) : ℤ) ^ (j : ℕ)) := by
      simp only [mulVec, dotProduct, hV, Vmat]
      refine sum_congr rfl fun k _ => by ring
    have hsplit : ∑ k, sgn r k * ((x k * vcol h q κ (τ k)) % Lval h q κ) - t =
        ∑ k, sgn r k * (((x k * vcol h q κ (τ k)) % Lval h q κ) - x k * vcol h q κ (τ k)) +
        ∑ k, sgn r k * (x k * (vcol h q κ (τ k) - ((τ k : ℕ) : ℤ) ^ (j : ℕ))) +
        ((V *ᵥ x) j - t) := by
      rw [hrow]
      simp only [mul_sub, sum_sub_distrib]
      ring
    rw [hsplit]
    have hmL : mval h q κ j ∣ Lval h q κ := dvd_prod_of_mem _ (mem_univ j)
    refine dvd_add (dvd_add (dvd_sum fun k _ => Dvd.dvd.mul_left ?_ _)
      (dvd_sum fun k _ => Dvd.dvd.mul_left (Dvd.dvd.mul_left (vcol_mod h q κ _ j) _) _)) (hVx j)
    refine hmL.trans ⟨-((x k * vcol h q κ (τ k)) / Lval h q κ), ?_⟩
    have := Int.emod_add_ediv_mul (x k * vcol h q κ (τ k)) (Lval h q κ)
    linarith

end JohnsonNearlySidonBlocks

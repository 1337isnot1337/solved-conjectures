import Conjectures.GorensteinHilbertMinima.GenericRank
import Conjectures.RandomGraphRigidity.Isotropic
import Conjectures.RandomGraphRigidity.LinRank
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Independence of symmetric products

Let `E` be a set of pairs in which every vertex lies in at most `D` pairs.  If `4 D ≤ k` and
`2 |E| ≤ k ^ 2`, then for generic vectors `b v` in `ℝ^k` the symmetric products of `b u` and `b v`
with `{u, v} ∈ E` are linearly independent (`sy_indep`).  The text proves this with dimensions of
varieties.  Here the bad vectors are counted over a large finite field.
-/

open Finset Module Matrix

namespace RandomGraphRigidity

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

/-- The symmetric product of the two vectors of a pair (twice the product in the text). -/
def sy {A : Type*} [CommRing A] (b : V → Fin k → A) : Sym2 V → Fin k × Fin k → A :=
  Sym2.lift ⟨fun u v x => b u x.1 * b v x.2 + b v x.1 * b u x.2, fun u v => by
    funext x; ring⟩

@[simp] theorem sy_mk {A : Type*} [CommRing A] (b : V → Fin k → A) (u v : V) (x : Fin k × Fin k) :
    sy b s(u, v) x = b u x.1 * b v x.2 + b v x.1 * b u x.2 := rfl

theorem map_sy {A A' : Type*} [CommRing A] [CommRing A'] (f : A →+* A') (b : V → Fin k → A)
    (e : Sym2 V) (x : Fin k × Fin k) : f (sy b e x) = sy (fun v i => f (b v i)) e x := by
  induction e using Sym2.ind with
  | _ u v => simp

/-- A sum over ordered pairs, collected over the unordered pairs. -/
theorem sum_pairs' {A : Type*} [CommRing A] (c : Sym2 V → A) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hc : ∀ e, e ∉ E → c e = 0) (h : V → V → A) (H : Sym2 V → A)
    (hH : ∀ u v, H s(u, v) = h u v + h v u) :
    ∑ u, ∑ v, c s(u, v) * h u v = ∑ e ∈ E, c e * H e := by
  rw [← Fintype.sum_prod_type (f := fun z : V × V => c s(z.1, z.2) * h z.1 z.2),
    ← Finset.sum_fiberwise (univ : Finset (V × V)) (fun z => s(z.1, z.2)),
    ← Finset.sum_subset (subset_univ E)]
  · refine Finset.sum_congr rfl fun e he => ?_
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := fun h => hE _ he (by simp [h])
      have h1 : (univ.filter fun z : V × V => s(z.1, z.2) = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp
      rw [h1, sum_pair (by simp [huv]), hH, Sym2.eq_swap (a := v) (b := u)]
      ring
  · intro e _ he
    refine Finset.sum_eq_zero fun z hz => ?_
    rw [(mem_filter.1 hz).2, hc e he]; ring

theorem sum_pairs {A : Type*} [CommRing A] (c : Sym2 V → A) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hc : ∀ e, e ∉ E → c e = 0) (b : V → Fin k → A) (x : Fin k × Fin k) :
    ∑ u, ∑ v, b u x.1 * c s(u, v) * b v x.2 = ∑ e ∈ E, c e * sy b e x := by
  rw [← sum_pairs' c E hE hc (fun u v => b u x.1 * b v x.2) _ fun u v => sy_mk b u v x]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

section Field

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The symmetric matrix with the entries `c`. -/
def symMat (c : Sym2 V → K) : Matrix V V K := Matrix.of fun u v => c s(u, v)

/-- The coefficient functions with support in `E`. -/
def supp (K : Type*) [Field K] [Fintype K] [DecidableEq K] (E : Finset (Sym2 V)) :
    Finset (Sym2 V → K) := univ.filter fun c => ∀ e, e ∉ E → c e = 0

theorem card_restrict_le (S : Finset (Sym2 V → K)) (E : Finset (Sym2 V))
    (h : ∀ c ∈ S, ∀ c' ∈ S, (∀ e ∈ E, c e = c' e) → c = c') :
    #S ≤ Fintype.card K ^ #E := by
  have h1 : #S ≤ Fintype.card (E → K) := by
    rw [← card_univ]
    refine card_le_card_of_injOn (fun c e => c e) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
    intro c hc c' hc' hcc
    exact h c hc c' hc' fun e he => congrFun hcc ⟨e, he⟩
  simpa using h1

theorem card_supp_le (E : Finset (Sym2 V)) : #(supp K E) ≤ Fintype.card K ^ #E := by
  refine card_restrict_le _ E fun c hc c' hc' h => ?_
  funext e
  by_cases he : e ∈ E
  · exact h e he
  · rw [(mem_filter.1 hc).2 e he, (mem_filter.1 hc').2 e he]

/-- A symmetric matrix is determined by a set of rows that spans all rows. -/
theorem symMat_determined {c c' : Sym2 V → K} {R : Finset V}
    (h : ∀ u, ∃ a : V → K, ∀ l, c s(u, l) = ∑ r ∈ R, a r * c s(r, l))
    (h' : ∀ u, ∃ a : V → K, ∀ l, c' s(u, l) = ∑ r ∈ R, a r * c' s(r, l))
    (hR : ∀ r ∈ R, ∀ l, c s(r, l) = c' s(r, l)) : c = c' := by
  funext e
  induction e using Sym2.ind with
  | _ i l =>
    obtain ⟨a, ha⟩ := h i
    obtain ⟨a', ha'⟩ := h' i
    obtain ⟨b, hb⟩ := h l
    have h1 : ∀ m, c s(i, m) - c' s(i, m) = ∑ r ∈ R, (a r - a' r) * c s(r, m) := by
      intro m
      rw [ha, ha', ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r hr => by rw [hR r hr]; ring
    have h2 : ∀ m ∈ R, ∑ r ∈ R, (a r - a' r) * c s(r, m) = 0 := by
      intro m hm
      rw [← h1, Sym2.eq_swap (a := i), hR m hm, sub_self]
    have h3 : ∑ r ∈ R, (a r - a' r) * c s(r, l) = 0 := by
      calc _ = ∑ r ∈ R, ∑ m ∈ R, b m * ((a r - a' r) * c s(r, m)) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Sym2.eq_swap (a := r) (b := l), hb r, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Sym2.eq_swap (a := m) (b := r)]; ring
        _ = ∑ m ∈ R, b m * ∑ r ∈ R, (a r - a' r) * c s(r, m) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]
        _ = 0 := Finset.sum_eq_zero fun m hm => by rw [h2 m hm, mul_zero]
    exact sub_eq_zero.1 ((h1 l).trans h3)

/-- **Lemma 9** of the text on complements, as a count: few symmetric matrices with entries in the
positions `E` have rank `ρ`. -/
theorem card_rank_le (E : Finset (Sym2 V)) {D : ℕ} (hD : ∀ v, #(E.filter fun e => v ∈ e) ≤ D)
    (ρ : ℕ) : #((supp K E).filter fun c => (symMat c).rank = ρ) ≤
      2 ^ Fintype.card V * Fintype.card K ^ (D * ρ) := by
  classical
  let S : Finset V → Finset (Sym2 V → K) := fun R => (supp K E).filter fun c =>
    ∀ u, ∃ a : V → K, ∀ l, c s(u, l) = ∑ r ∈ R, a r * c s(r, l)
  have h1 : ((supp K E).filter fun c => (symMat c).rank = ρ) ⊆
      (univ.filter fun R : Finset V => #R = ρ).biUnion S := by
    intro c hc
    obtain ⟨hc1, hc2⟩ := mem_filter.1 hc
    obtain ⟨e, he, hes⟩ := GorensteinHilbertMinima.exists_rows (K := K) (symMat c).row
      ((symMat c).rank_eq_finrank_span_row.symm.trans hc2)
    have hinj : Function.Injective e := fun x y h => he.injective (by simp [h])
    refine mem_biUnion.2 ⟨univ.image e, ?_, mem_filter.2 ⟨hc1, fun u => ?_⟩⟩
    · simp [card_image_of_injective _ hinj]
    · have h2 : (symMat c).row u ∈ Submodule.span K (Set.range ((symMat c).row ∘ e)) := by
        rw [hes]; exact Submodule.subset_span ⟨u, rfl⟩
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 h2
      refine ⟨Function.extend e a 0, fun l => ?_⟩
      rw [Finset.sum_image fun x _ y _ h => hinj h]
      have h3 := congrFun ha l
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp] at h3
      simp only [hinj.extend_apply]
      exact h3.symm
  refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
  have h2 : ∀ R ∈ univ.filter (fun R : Finset V => #R = ρ), #(S R) ≤ Fintype.card K ^ (D * ρ) := by
    intro R hR
    let ER := R.biUnion fun v => E.filter fun e => v ∈ e
    have h3 : #ER ≤ D * ρ := by
      refine card_biUnion_le.trans ((Finset.sum_le_sum fun v _ => hD v).trans_eq ?_)
      rw [sum_const, (mem_filter.1 hR).2, smul_eq_mul, mul_comm]
    refine (card_restrict_le _ ER fun c hc c' hc' h => ?_).trans
      (Nat.pow_le_pow_right Fintype.card_pos h3)
    obtain ⟨a1, a2⟩ := mem_filter.1 hc
    obtain ⟨b1, b2⟩ := mem_filter.1 hc'
    refine symMat_determined a2 b2 fun r hr l => ?_
    by_cases he : s(r, l) ∈ E
    · exact h _ (mem_biUnion.2 ⟨r, hr, mem_filter.2 ⟨he, by simp⟩⟩)
    · rw [(mem_filter.1 a1).2 _ he, (mem_filter.1 b1).2 _ he]
  refine (Finset.sum_le_sum h2).trans ?_
  rw [sum_const, smul_eq_mul]
  refine Nat.mul_le_mul_right _ ((card_le_univ _).trans_eq ?_)
  simp

/-- The codimension in Lemma 7 is larger than the dimension in Lemma 9. -/
theorem cod_ge {D e ρ i : ℕ} (hk : 1 ≤ k) (h4 : 4 * D ≤ k) (h2 : 2 * e ≤ k * k) (hρ : 1 ≤ ρ)
    (hi : i ≤ k) (hiρ : 2 * i ≤ ρ) :
    (2 * ((if ρ ≤ 2 * k then D * ρ else e : ℕ) + 1) : ℤ) ≤ cod ρ k 0 i := by
  obtain ⟨z, hz⟩ := Int.even_mul_succ_self (i : ℤ)
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have h4' : (4 * D : ℤ) ≤ k := by exact_mod_cast h4
  have h2' : (2 * e : ℤ) ≤ k * k := by exact_mod_cast h2
  have hρ' : (1 : ℤ) ≤ ρ := by exact_mod_cast hρ
  have hi' : (i : ℤ) ≤ k := by exact_mod_cast hi
  have hiρ' : (2 * i : ℤ) ≤ ρ := by exact_mod_cast hiρ
  have hi0 : (0 : ℤ) ≤ i := Int.natCast_nonneg i
  have hD0 : (0 : ℤ) ≤ D := Int.natCast_nonneg D
  have hc : cod ρ k 0 i = 2 * (z + (k - i) * (ρ - i)) := by
    unfold cod; linear_combination hz
  split_ifs with h
  · have h' : (ρ : ℤ) ≤ 2 * k := by exact_mod_cast h
    obtain ⟨x, hx⟩ : ∃ x : ℤ, x = ρ - 2 * i := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : ℤ, y = 2 * k - ρ := ⟨_, rfl⟩
    have hx0 : 0 ≤ x := by linarith
    have hy0 : 0 ≤ y := by linarith
    have h5 : 4 * cod ρ k 0 i = 2 * (ρ * (k + 1)) + (x * (3 * x - 2) + y * ρ + 2 * (x * y)) := by
      unfold cod; subst hx hy; ring
    have h6 : 0 ≤ x * (3 * x - 2) := by
      rcases hx0.eq_or_lt with h | h
      · rw [← h]; norm_num
      · exact mul_nonneg hx0 (by linarith [Int.add_one_le_iff.2 h])
    have h7 : 0 ≤ y * ρ := by positivity
    have h8 : 0 ≤ x * y := by positivity
    have h9 : (ρ : ℤ) * (4 * D + 1) ≤ ρ * (k + 1) := by
      apply mul_le_mul_of_nonneg_left <;> linarith
    have h10 : 2 * (D * ρ : ℤ) < cod ρ k 0 i := by linarith
    rw [hc] at h10 ⊢
    push_cast
    have := Int.add_one_le_iff.2 (lt_of_mul_lt_mul_left h10 (by norm_num))
    linarith
  · have h' : (2 * k + 1 : ℤ) ≤ ρ := by exact_mod_cast (not_le.1 h)
    have h5 : cod ρ k 0 i = k * (k + 1) + (k - i) * (2 * ρ - 3 * i - k - 1) := by
      unfold cod; ring
    have h6 : (0 : ℤ) ≤ (k - i) * (2 * ρ - 3 * i - k - 1) :=
      mul_nonneg (by linarith) (by linarith)
    have h10 : 2 * (e : ℤ) < cod ρ k 0 i := by linarith
    rw [hc] at h10 ⊢
    have := Int.add_one_le_iff.2 (lt_of_mul_lt_mul_left h10 (by norm_num))
    linarith

/-- The bilinear form of `symMat c`. -/
noncomputable def frm (c : Sym2 V → K) : LinearMap.BilinForm K (V → K) := Matrix.toBilin' (symMat c)

theorem frm_apply (c : Sym2 V → K) (x y : V → K) :
    frm c x y = ∑ u, ∑ v, x u * c s(u, v) * y v := by
  rw [frm, Matrix.toBilin'_apply]; rfl

theorem frm_symm (c : Sym2 V → K) : (frm c).IsSymm := by
  refine ⟨fun x y => ?_⟩
  change frm c x y = frm c y x
  rw [frm_apply, frm_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [Sym2.eq_swap]; ring

theorem rad_frm (c : Sym2 V → K) : rad (frm c) + (symMat c).rank = finrank K (V → K) := by
  have h : (frm c).orthogonal ⊤ = LinearMap.ker (symMat c).mulVecLin := by
    ext y
    have h1 : ∀ x, frm c x y = x ⬝ᵥ (symMat c *ᵥ y) := fun x => by
      rw [frm, Matrix.toBilin'_apply']
    constructor
    · intro hy
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      funext u
      have h2 : frm c (Pi.single u 1) y = 0 := hy _ trivial
      rwa [h1, single_dotProduct, one_mul] at h2
    · intro hy x _
      change frm c x y = 0
      rw [h1, ← Matrix.mulVecLin_apply, LinearMap.mem_ker.1 hy, dotProduct_zero]
  rw [rad, h, Matrix.rank, add_comm]
  exact LinearMap.finrank_range_add_finrank_ker _

/-- Over a large field of odd order some vectors have independent products. -/
theorem exists_indep (h2K : (2 : K) ≠ 0) (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) {D : ℕ}
    (hD : ∀ v, #(E.filter fun e => v ∈ e) ≤ D) (hk : 1 ≤ k) (h4 : 4 * D ≤ k)
    (h2 : 2 * #E ≤ k * k)
    (hq : Fintype.card V * (2 ^ Fintype.card V * 3 ^ k) < Fintype.card K) :
    ∃ b : V → Fin k → K, LinearIndependent K fun e : E => sy b e := by
  classical
  set n := Fintype.card V with hn
  set q := Fintype.card K with hqdef
  have hq0 : 0 < q := Fintype.card_pos
  have hfin : finrank K (V → K) = n := Module.finrank_fintype_fun_eq_card K
  let bad : (Sym2 V → K) → Finset (Fin k → V → K) := fun c =>
    univ.filter fun b => ∀ i j, frm c (b i) (b j) = 0
  let μ : ℕ → ℕ := fun ρ => if ρ ≤ 2 * k then D * ρ else #E
  -- the count for one matrix
  have hone : ∀ c : Sym2 V → K, 1 ≤ (symMat c).rank →
      q ^ (μ (symMat c).rank) * (q * #(bad c)) ≤ 3 ^ k * q ^ (n * k) := by
    intro c hc
    set ρ := (symMat c).rank with hρ
    have hrad := rad_frm c
    rw [← hρ] at hrad
    have hρn : ρ ≤ n := by omega
    have hμ : μ ρ + 1 ≤ n * k := by
      have h5 := cod_ge (D := D) (e := #E) (ρ := ρ) (i := 0) hk h4 h2 hc (Nat.zero_le _)
        (Nat.zero_le _)
      have h6 : cod ρ k 0 ((0 : ℕ) : ℤ) = 2 * ((ρ * k : ℕ) : ℤ) := by unfold cod; push_cast; ring
      rw [h6] at h5
      have h7 : μ ρ + 1 ≤ ρ * k := by
        have : (((if ρ ≤ 2 * k then D * ρ else #E : ℕ) + 1 : ℕ) : ℤ) ≤ ((ρ * k : ℕ) : ℤ) := by
          push_cast at h5 ⊢; linarith
        exact_mod_cast this
      exact h7.trans (Nat.mul_le_mul_right _ hρn)
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hμ
    have h5 : bad c ⊆ iso (frm c) k ((frm c).orthogonal ⊤) := by
      intro b hb
      refine mem_filter.2 ⟨mem_univ _, fun i y hy => ?_, (mem_filter.1 hb).2⟩
      exact ((frm_symm c).eq y (b i)).trans (hy (b i) trivial)
    have hX' : (frm c).orthogonal ⊤ ≤ (frm c).orthogonal ((frm c).orthogonal ⊤) := by
      intro y hy x _
      exact hy x trivial
    have h6 := card_iso_le (frm_symm c) h2K ρ hrad k 0 _ le_rfl hX' (add_zero _).symm e
      (fun i hi hiρ => by
        have h7 := cod_ge (D := D) (e := #E) (ρ := ρ) (i := i) hk h4 h2 hc hi (by omega)
        have h8 : ((n * k : ℕ) : ℤ) = ((μ ρ + 1 + e : ℕ) : ℤ) := by rw [he]
        rw [hfin]
        push_cast at h7 h8 ⊢
        have h9 : ((μ ρ : ℕ) : ℤ) = if ρ ≤ 2 * k then (D : ℤ) * ρ else #E := by
          simp only [μ]; split_ifs <;> push_cast <;> rfl
        rw [h9] at h8
        linarith)
    calc q ^ (μ ρ) * (q * #(bad c)) ≤ q ^ (μ ρ) * (q * (3 ^ k * q ^ e)) := by
          gcongr; exact (card_le_card h5).trans h6
      _ = 3 ^ k * q ^ (μ ρ + 1 + e) := by ring
      _ = _ := by rw [he]
  -- the count for all matrices of one rank
  have hrank : ∀ ρ, 1 ≤ ρ → q * ∑ c ∈ (supp K E).filter (fun c => (symMat c).rank = ρ), #(bad c) ≤
      2 ^ n * 3 ^ k * q ^ (n * k) := by
    intro ρ hρ
    have h5 : #((supp K E).filter fun c => (symMat c).rank = ρ) ≤ 2 ^ n * q ^ (μ ρ) := by
      simp only [μ]
      split_ifs
      · exact card_rank_le E hD ρ
      · refine ((card_le_card (filter_subset _ _)).trans (card_supp_le E)).trans ?_
        exact Nat.le_mul_of_pos_left _ (by positivity)
    have h6 : q ^ (μ ρ) * (q * ∑ c ∈ (supp K E).filter (fun c => (symMat c).rank = ρ), #(bad c)) ≤
        q ^ (μ ρ) * (2 ^ n * 3 ^ k * q ^ (n * k)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      calc _ ≤ ∑ c ∈ (supp K E).filter (fun c => (symMat c).rank = ρ), 3 ^ k * q ^ (n * k) := by
            refine Finset.sum_le_sum fun c hc => ?_
            have h7 := (mem_filter.1 hc).2
            have h8 := hone c (by omega)
            rwa [h7] at h8
        _ ≤ 2 ^ n * q ^ (μ ρ) * (3 ^ k * q ^ (n * k)) := by
            rw [sum_const, smul_eq_mul]; gcongr
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left h6 (by positivity)
  -- some vectors are not bad
  have hall : q * #(((supp K E).filter fun c => c ≠ 0).biUnion bad) < q * q ^ (n * k) := by
    have h5 : ∑ c ∈ (supp K E).filter (fun c => c ≠ 0), #(bad c) ≤
        ∑ ρ ∈ Finset.Icc 1 n, ∑ c ∈ (supp K E).filter (fun c => (symMat c).rank = ρ), #(bad c) := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_le_sum_of_subset fun c hc => ?_
        obtain ⟨hc1, hc2⟩ := mem_filter.1 hc
        refine mem_biUnion.2 ⟨(symMat c).rank, mem_Icc.2 ⟨?_, ?_⟩, mem_filter.2 ⟨hc1, rfl⟩⟩
        · rw [Nat.one_le_iff_ne_zero]
          intro hr
          have h0 : symMat c = 0 := by
            rw [Matrix.rank_eq_finrank_span_row, Submodule.finrank_eq_zero] at hr
            funext u
            exact (Submodule.eq_bot_iff _).1 hr _ (Submodule.subset_span ⟨u, rfl⟩)
          apply hc2
          funext e
          induction e using Sym2.ind with
          | _ u v => exact congrFun (congrFun h0 u) v
        · have := rad_frm c; omega
      · intro ρ _ ρ' _ hne
        refine Finset.disjoint_left.2 fun c h h' => hne ?_
        rw [← (mem_filter.1 h).2, (mem_filter.1 h').2]
    calc q * #(((supp K E).filter fun c => c ≠ 0).biUnion bad)
        ≤ q * ∑ ρ ∈ Finset.Icc 1 n,
            ∑ c ∈ (supp K E).filter (fun c => (symMat c).rank = ρ), #(bad c) :=
          Nat.mul_le_mul_left _ (card_biUnion_le.trans h5)
      _ ≤ ∑ ρ ∈ Finset.Icc 1 n, 2 ^ n * 3 ^ k * q ^ (n * k) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun ρ hρ => hrank ρ (mem_Icc.1 hρ).1
      _ = (n * (2 ^ n * 3 ^ k)) * q ^ (n * k) := by
          rw [sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]; ring
      _ < _ := Nat.mul_lt_mul_of_pos_right hq (by positivity)
  have hall' := lt_of_mul_lt_mul_left hall (Nat.zero_le _)
  obtain ⟨b, -, hb⟩ : ∃ b ∈ (univ : Finset (Fin k → V → K)),
      b ∉ ((supp K E).filter fun c => c ≠ 0).biUnion bad := by
    by_contra hc
    push Not at hc
    have h5 := card_le_card (show univ ⊆ _ from fun b hb => hc b hb)
    rw [card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_mul] at h5
    exact absurd h5 (not_le.2 hall')
  refine ⟨fun v i => b i v, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let c : Sym2 V → K := fun e => if h : e ∈ E then g ⟨e, h⟩ else 0
  have hc0 : ∀ e, e ∉ E → c e = 0 := fun e he => by simp [c, he]
  have hcz : c = 0 := by
    by_contra hne
    refine hb (mem_biUnion.2 ⟨c, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hc0⟩, hne⟩,
      mem_filter.2 ⟨mem_univ _, fun i j => ?_⟩⟩)
    rw [frm_apply]
    have h5 := sum_pairs c E hE hc0 (fun v i => b i v) (i, j)
    rw [h5, ← Finset.sum_coe_sort]
    have h6 := congrFun hg (i, j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h6
    rw [← h6]
    exact Finset.sum_congr rfl fun e _ => by simp [c]
  intro e
  have := congrFun hcz e
  simpa [c] using this

end Field

/-- Evaluation of integer polynomials at an algebraically independent family is injective. -/
theorem exists_eval {σ : Type*} {x : σ → ℝ} (hx : AlgebraicIndependent ℚ x) :
    ∃ g : MvPolynomial σ ℤ →+* ℝ, Function.Injective g ∧ ∀ i, g (MvPolynomial.X i) = x i :=
  ⟨(MvPolynomial.aeval x : MvPolynomial σ ℤ →ₐ[ℤ] ℝ).toRingHom,
    AlgebraicIndependent.restrictScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int hx,
    fun i => MvPolynomial.aeval_X x i⟩

/-- Independence of the products over some field gives independence for generic real vectors. -/
theorem sy_indep_of_field {F : Type*} [Field F] {b : V → Fin k → ℝ}
    (hb : AlgebraicIndependent ℚ fun x : V × Fin k => b x.1 x.2) (E : Finset (Sym2 V))
    {b' : V → Fin k → F} (hb' : LinearIndependent F fun e : E => sy b' e) :
    LinearIndependent ℝ fun e : E => sy b e := by
  classical
  let N : Matrix E (Fin k × Fin k) (MvPolynomial (V × Fin k) ℤ) :=
    fun e => sy (fun v i => MvPolynomial.X (v, i)) (e : Sym2 V)
  let f : MvPolynomial (V × Fin k) ℤ →+* F :=
    MvPolynomial.eval₂Hom (Int.castRingHom _) fun x => b' x.1 x.2
  obtain ⟨g, hg, hgX⟩ := exists_eval hb
  have h5 := GorensteinHilbertMinima.rank_map_le_of_injective N f g hg
  have h6 : (N.map f).row = fun e : E => sy b' e := by
    funext e x
    refine (map_sy f _ (e : Sym2 V) x).trans ?_
    have : (fun v i => f (MvPolynomial.X (v, i))) = b' := by
      funext v i
      exact MvPolynomial.eval₂Hom_X' _ _ _
    rw [this]
  have h7 : (N.map g).row = fun e : E => sy b e := by
    funext e x
    refine (map_sy g _ (e : Sym2 V) x).trans ?_
    have : (fun v i => g (MvPolynomial.X (v, i))) = b := by
      funext v i
      exact hgX (v, i)
    rw [this]
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row, h6, h7,
    finrank_span_eq_card hb'] at h5
  rw [linearIndependent_iff_card_eq_finrank_span]
  exact le_antisymm h5 (finrank_range_le_card _)

/-- **Theorem 1 (ii)** of the text on complements of bounded-degree graphs, for the products of
generic vectors. -/
theorem sy_indep {b : V → Fin k → ℝ} (hb : AlgebraicIndependent ℚ fun x : V × Fin k => b x.1 x.2)
    (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) {D : ℕ}
    (hD : ∀ v, #(E.filter fun e => v ∈ e) ≤ D) (hk : 1 ≤ k) (h4 : 4 * D ≤ k)
    (h2 : 2 * #E ≤ k * k) : LinearIndependent ℝ fun e : E => sy b e := by
  classical
  obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes
    (Fintype.card V * (2 ^ Fintype.card V * 3 ^ k) + 3)
  have : Fact p.Prime := ⟨hp⟩
  have h2K : (2 : ZMod p) ≠ 0 := by
    intro h
    have h3 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).1 h3)
    omega
  obtain ⟨b', hb'⟩ := exists_indep (K := ZMod p) h2K E hE hD hk h4 h2
    (by rw [ZMod.card]; omega)
  exact sy_indep_of_field hb E hb'

end RandomGraphRigidity

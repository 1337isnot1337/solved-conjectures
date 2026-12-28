import Conjectures.StabbingTrianglesFlats.Scales
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Signs of the projected determinants

This is Section 4 of `results/stabbing-triangles-flats/PROOF.md`. The points of the stretched
diagonal have the coordinates `coord A N n b j` for `1 ≤ b ≤ d` and `0 ≤ j < n`, and
`coord A N n 0 j = 1`. The blocks of the written proof are the classes of equal `blk X j`, the
number of deleted indices below `j`, on the indices that are not deleted. `sign_pattern` is
Proposition 3.
-/

namespace StabbingTrianglesFlats

open Finset

/-- The rank of the coordinate `b` of the point `j`; ranks start at zero. -/
def rank (n b j : ℕ) : ℕ := (b - 1) * n + j

/-- The logarithm of the coordinate `b` of the point `j`. -/
noncomputable def lev (A : ℝ) (N n b j : ℕ) : ℝ :=
  if b = 0 then 0 else A ^ (N * (rank n b j + 1))

/-- The coordinate `b` of the point `j`; the coordinate zero is the constant one. -/
noncomputable def coord (A : ℝ) (N n b j : ℕ) : ℝ := Real.exp (lev A N n b j)

/-- The number of deleted indices below `j`. -/
def blk (X : Finset ℕ) (j : ℕ) : ℕ := (X.filter (· < j)).card

lemma blk_mono (X : Finset ℕ) : Monotone (blk X) := fun _ _ h =>
  card_le_card fun _ hx => by
    rw [mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans_le h⟩

lemma blk_le (X : Finset ℕ) (j : ℕ) : blk X j ≤ X.card := card_le_card (filter_subset _ _)

/-- Between two indices of a block there is no deleted index. -/
lemma notMem_of_blk_eq {X : Finset ℕ} {j j' k : ℕ} (hj : j ≤ k) (hk : k ≤ j') (hj' : j' ∉ X)
    (h : blk X j = blk X j') : k ∉ X := by
  intro hkX
  have hlt : k < j' := lt_of_le_of_ne hk fun e => hj' (e ▸ hkX)
  refine absurd h (ne_of_lt (card_lt_card ?_))
  rw [Finset.ssubset_iff_of_subset fun x hx => by
    rw [mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩]
  exact ⟨k, by simp [hkX, hlt], by simp [hj]⟩

lemma lev_nonneg {A : ℝ} (hA : 0 ≤ A) (N n b j : ℕ) : 0 ≤ lev A N n b j := by
  unfold lev; split_ifs <;> positivity

lemma lev_le {A : ℝ} (hA : 1 ≤ A) {N n b j b' j' : ℕ}
    (h : b = 0 ∨ rank n b j < rank n b' j') :
    lev A N n b j ≤ A ^ (N * rank n b' j') := by
  unfold lev
  split_ifs with h0
  · positivity
  · exact pow_le_pow_right₀ hA (Nat.mul_le_mul_left _ (h.resolve_left h0))

lemma rank_lt_of_lt {n b b' j j' : ℕ} (hb : b ≠ 0) (hbb : b < b') (hj : j < n) :
    rank n b j < rank n b' j' := by
  unfold rank
  have h : (b - 1 + 1) * n ≤ (b' - 1) * n := Nat.mul_le_mul_right _ (by omega)
  rw [add_mul] at h
  omega

lemma lev_le_of_lt {A : ℝ} (hA : 1 ≤ A) {N n b b' j j' : ℕ} (hbb : b < b') (hj : j < n) :
    lev A N n b j ≤ A ^ (N * rank n b' j') := by
  refine lev_le hA ?_
  by_cases hb : b = 0
  · exact Or.inl hb
  · exact Or.inr (rank_lt_of_lt hb hbb hj)

/-- The two alternatives of Lemma 6 at the index `j`. -/
def Splits (A : ℝ) (N t n β j : ℕ) (D : ℝ) : Prop :=
  D < A ^ (N * rank n β j + t) ∨ A ^ (N * (rank n β j + 1) + t) ≤ D

/-- **Lemma 6.** The same alternative holds along an interval without critical ranks. -/
lemma small_iff {A : ℝ} (hA : 1 ≤ A) {N t n β j j' : ℕ} {D : ℝ} (hj : j ≤ j')
    (h : ∀ k, j ≤ k → k ≤ j' → Splits A N t n β k D) :
    D < A ^ (N * rank n β j + t) ↔ D < A ^ (N * rank n β j' + t) := by
  induction j', hj using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [ih fun l h1 h2 => h l h1 (by omega)]
    have e : rank n β (k + 1) = rank n β k + 1 := by unfold rank; omega
    constructor
    · intro h1
      refine h1.trans_le (pow_le_pow_right₀ hA ?_)
      rw [e, mul_add]; omega
    · intro h1
      rcases h k hk (by omega) with h2 | h2
      · exact h2
      · rw [e] at h1
        exact absurd h1 (not_lt.2 h2)

/-- The comparison of a difference `x` with a number `R` close to the scale `A * M`. -/
lemma dichotomy {A M R x : ℝ} (hA : 8 ≤ A) (hM : 1 ≤ M) (h1 : A * M - 2 * M ≤ R)
    (h2 : R ≤ A * M + M) :
    (|x| ≤ M → x - R ≤ -(A / 2)) ∧ (A * (A * M) ≤ |x| → 0 ≤ x → A / 2 ≤ x - R) ∧
      (A * (A * M) ≤ |x| → x ≤ 0 → x - R ≤ -(A / 2)) := by
  have h3 : 8 * M ≤ A * M := by nlinarith
  have h4 : A ≤ A * M := by nlinarith
  have h5 : 8 * (A * M) ≤ A * (A * M) := by nlinarith
  refine ⟨fun h => ?_, fun h h0 => ?_, fun h h0 => ?_⟩
  · have := (abs_le.1 h).2; linarith
  · rw [abs_of_nonneg h0] at h; linarith
  · rw [abs_of_nonpos h0] at h; linarith

section Compare

variable {A : ℝ} {N t n d : ℕ} {c : ℕ → ℝ × ℝ} {X : Finset ℕ}

/-- The logarithm of the absolute term `(a, b)` of the determinant for the points `i, j`. -/
noncomputable def ht (A : ℝ) (N n : ℕ) (c : ℕ → ℝ × ℝ) (i j a b : ℕ) : ℝ :=
  lw c a b + lev A N n a i + lev A N n b j

/-- No rank of an index outside `X` is critical. -/
def Uncritical (A : ℝ) (N t n d : ℕ) (c : ℕ → ℝ × ℝ) (X : Finset ℕ) : Prop :=
  ∀ j, j < n → j ∉ X → ∀ β, 1 ≤ β → β ≤ d → ∀ a b a' b', a < b → b ≤ d → a' < b' → b' ≤ d →
    Splits A N t n β j |lw c a b - lw c a' b'|

lemma small_iff_of_blk (hA : 1 ≤ A) (hX : Uncritical A N t n d c X) {j j' : ℕ} (hj : j < n)
    (hj' : j' < n) (hjX : j ∉ X) (hjX' : j' ∉ X) (hb : blk X j = blk X j') {β : ℕ}
    (hβ : 1 ≤ β) (hβd : β ≤ d) {a b a' b' : ℕ} (h1 : a < b) (h2 : b ≤ d) (h3 : a' < b')
    (h4 : b' ≤ d) :
    |lw c a b - lw c a' b'| < A ^ (N * rank n β j + t) ↔
      |lw c a b - lw c a' b'| < A ^ (N * rank n β j' + t) := by
  rcases le_total j j' with h | h
  · exact small_iff hA h fun k hk hk' =>
      hX k (by omega) (notMem_of_blk_eq hk hk' hjX' hb) β hβ hβd a b a' b' h1 h2 h3 h4
  · exact (small_iff hA h fun k hk hk' =>
      hX k (by omega) (notMem_of_blk_eq hk hk' hjX hb.symm) β hβ hβd a b a' b' h1 h2 h3 h4).symm

/-- The comparison of two terms, for two pairs of indices, in terms of one scale each. -/
lemma compare_core (hA : 8 ≤ A) (ht1 : 1 ≤ t) (htN : t + 2 ≤ N) {x R R' : ℝ} {r r' : ℕ}
    (hs : |x| < A ^ (N * r + t) ∨ A ^ (N * (r + 1) + t) ≤ |x|)
    (hs' : |x| < A ^ (N * r' + t) ∨ A ^ (N * (r' + 1) + t) ≤ |x|)
    (hiff : |x| < A ^ (N * r + t) ↔ |x| < A ^ (N * r' + t))
    (hR : A ^ (N * (r + 1)) - 2 * A ^ (N * r) ≤ R ∧ R ≤ A ^ (N * (r + 1)) + A ^ (N * r))
    (hR' : A ^ (N * (r' + 1)) - 2 * A ^ (N * r') ≤ R' ∧
      R' ≤ A ^ (N * (r' + 1)) + A ^ (N * r')) :
    (x - R ≤ -(A / 2) ∧ x - R' ≤ -(A / 2)) ∨ (A / 2 ≤ x - R ∧ A / 2 ≤ x - R') := by
  have hA1 : 1 ≤ A := by linarith
  have aux : ∀ {R : ℝ} {r : ℕ}, (|x| < A ^ (N * r + t) ∨ A ^ (N * (r + 1) + t) ≤ |x|) →
      (A ^ (N * (r + 1)) - 2 * A ^ (N * r) ≤ R ∧ R ≤ A ^ (N * (r + 1)) + A ^ (N * r)) →
      (|x| < A ^ (N * r + t) → x - R ≤ -(A / 2)) ∧
      (¬ |x| < A ^ (N * r + t) → (0 ≤ x → A / 2 ≤ x - R) ∧ (x ≤ 0 → x - R ≤ -(A / 2))) := by
    intro R r hs hR
    have e : A ^ (N * (r + 1)) = A * A ^ (N * r + (N - 1)) := by
      rw [← pow_succ']; congr 1; rw [mul_add]; omega
    have hM : 1 ≤ A ^ (N * r + (N - 1)) := one_le_pow₀ hA1
    have hle : A ^ (N * r) ≤ A ^ (N * r + (N - 1)) := pow_le_pow_right₀ hA1 (by omega)
    obtain ⟨d1, d2, d3⟩ := dichotomy (x := x) hA hM (R := R) (by rw [← e]; linarith [hR.1])
      (by rw [← e]; linarith [hR.2])
    refine ⟨fun h => d1 (h.le.trans (pow_le_pow_right₀ hA1 (by omega))), fun h => ?_⟩
    have h' := hs.resolve_left h
    have : A * (A * A ^ (N * r + (N - 1))) ≤ |x| := by
      rw [← e, ← pow_succ']
      exact (pow_le_pow_right₀ hA1 (by omega)).trans h'
    exact ⟨d2 this, d3 this⟩
  obtain ⟨p1, p2⟩ := aux hs hR
  obtain ⟨q1, q2⟩ := aux hs' hR'
  by_cases h : |x| < A ^ (N * r + t)
  · exact Or.inl ⟨p1 h, q1 (hiff.1 h)⟩
  · have h' := fun h0 => h (hiff.2 h0)
    rcases le_total 0 x with h0 | h0
    · exact Or.inr ⟨(p2 h).1 h0, (q2 h').1 h0⟩
    · exact Or.inl ⟨(p2 h).2 h0, (q2 h').2 h0⟩

/-- **Lemma 7**, for ordered pairs of terms. -/
lemma compare_aux (hA : 8 ≤ A) (ht1 : 1 ≤ t) (htN : t + 2 ≤ N)
    (hX : Uncritical A N t n d c X) {i j i' j' : ℕ} (hij : i < j) (hj : j < n) (hij' : i' < j')
    (hj' : j' < n) (hiX : i ∉ X) (hjX : j ∉ X) (hiX' : i' ∉ X) (hjX' : j' ∉ X)
    (hbi : blk X i = blk X i') (hbj : blk X j = blk X j') {a b a' b' : ℕ} (h1 : a < b)
    (h2 : b ≤ d) (h3 : a' < b') (h4 : b' ≤ d) (hlt : (b = b' ∧ a < a') ∨ b < b') :
    (ht A N n c i j a b + A / 2 ≤ ht A N n c i j a' b' ∧
      ht A N n c i' j' a b + A / 2 ≤ ht A N n c i' j' a' b') ∨
    (ht A N n c i j a' b' + A / 2 ≤ ht A N n c i j a b ∧
      ht A N n c i' j' a' b' + A / 2 ≤ ht A N n c i' j' a b) := by
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hin : i < n := by omega
  have hin' : i' < n := by omega
  have hlev : ∀ {β k : ℕ}, 1 ≤ β → lev A N n β k = A ^ (N * (rank n β k + 1)) := fun h => by
    unfold lev; rw [ite_eq_right_iff]; omega
  rcases hlt with ⟨rfl, haa⟩ | hbb
  · have hR : ∀ {k l : ℕ}, k < n → A ^ (N * (rank n a' k + 1)) - 2 * A ^ (N * rank n a' k) ≤
        lev A N n a' k - lev A N n a k ∧ lev A N n a' k - lev A N n a k ≤
        A ^ (N * (rank n a' k + 1)) + A ^ (N * rank n a' k) := by
      intro k l hk
      have e1 := lev_le_of_lt (N := N) (j' := k) hA1 haa hk
      have e2 := lev_nonneg hA0 N n a k
      have e3 : 0 ≤ A ^ (N * rank n a' k) := by positivity
      rw [hlev (by omega : 1 ≤ a')]
      constructor <;> linarith
    have := compare_core hA ht1 htN
      (hX i hin hiX a' (by omega) (by omega) a b a' b h1 h2 h3 h2)
      (hX i' hin' hiX' a' (by omega) (by omega) a b a' b h1 h2 h3 h2)
      (small_iff_of_blk hA1 hX hin hin' hiX hiX' hbi (by omega) (by omega) h1 h2 h3 h2)
      (hR (l := 0) hin) (hR (l := 0) hin')
    unfold ht
    rcases this with ⟨p, q⟩ | ⟨p, q⟩
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  · have hR : ∀ {k l : ℕ}, k < l → l < n →
        A ^ (N * (rank n b' l + 1)) - 2 * A ^ (N * rank n b' l) ≤
          lev A N n b' l - lev A N n b l - lev A N n a k + lev A N n a' k ∧
        lev A N n b' l - lev A N n b l - lev A N n a k + lev A N n a' k ≤
          A ^ (N * (rank n b' l + 1)) + A ^ (N * rank n b' l) := by
      intro k l hkl hl
      have e1 := lev_le_of_lt (N := N) (j' := l) hA1 hbb hl
      have e2 := lev_le_of_lt (N := N) (j' := l) hA1 (h1.trans hbb) (hkl.trans hl)
      have e3 := lev_le_of_lt (N := N) (j' := l) hA1 h3 (hkl.trans hl)
      have e4 := lev_nonneg hA0 N n b l
      have e5 := lev_nonneg hA0 N n a k
      have e6 := lev_nonneg hA0 N n a' k
      rw [hlev (by omega : 1 ≤ b')]
      constructor <;> linarith
    have := compare_core hA ht1 htN
      (hX j hj hjX b' (by omega) h4 a b a' b' h1 h2 h3 h4)
      (hX j' hj' hjX' b' (by omega) h4 a b a' b' h1 h2 h3 h4)
      (small_iff_of_blk hA1 hX hj hj' hjX hjX' hbj (by omega) h4 h1 h2 h3 h4)
      (hR hij hj) (hR hij' hj')
    unfold ht
    rcases this with ⟨p, q⟩ | ⟨p, q⟩
    · left; constructor <;> linarith
    · right; constructor <;> linarith

/-- **Lemma 7.** Two different terms differ by a large factor, and which one is larger depends
only on the blocks of the two indices. -/
lemma compare (hA : 8 ≤ A) (ht1 : 1 ≤ t) (htN : t + 2 ≤ N)
    (hX : Uncritical A N t n d c X) {i j i' j' : ℕ} (hij : i < j) (hj : j < n) (hij' : i' < j')
    (hj' : j' < n) (hiX : i ∉ X) (hjX : j ∉ X) (hiX' : i' ∉ X) (hjX' : j' ∉ X)
    (hbi : blk X i = blk X i') (hbj : blk X j = blk X j') {a b a' b' : ℕ} (h1 : a < b)
    (h2 : b ≤ d) (h3 : a' < b') (h4 : b' ≤ d) (hne : ¬ (a = a' ∧ b = b')) :
    (ht A N n c i j a b + A / 2 ≤ ht A N n c i j a' b' ∧
      ht A N n c i' j' a b + A / 2 ≤ ht A N n c i' j' a' b') ∨
    (ht A N n c i j a' b' + A / 2 ≤ ht A N n c i j a b ∧
      ht A N n c i' j' a' b' + A / 2 ≤ ht A N n c i' j' a b) := by
  by_cases h : (b = b' ∧ a < a') ∨ b < b'
  · exact compare_aux hA ht1 htN hX hij hj hij' hj' hiX hjX hiX' hjX' hbi hbj h1 h2 h3 h4 h
  · exact (compare_aux hA ht1 htN hX hij hj hij' hj' hiX hjX hiX' hjX' hbi hbj h3 h4 h1 h2
      (by omega)).symm

end Compare

/-! ## The dominant term -/

/-- A sum with a dominant term is close to this term. -/
lemma sum_dominated {α : Type*} [DecidableEq α] {s : Finset α} {T : α → ℝ} {e : α} {δ : ℝ}
    (he : e ∈ s) (hδ : 0 ≤ δ) (h : ∀ x ∈ s, x ≠ e → |T x| ≤ δ * |T e|)
    (hs : (s.card : ℝ) * δ ≤ 1 / 2) : |∑ x ∈ s, T x - T e| ≤ |T e| / 2 := by
  rw [← add_sum_erase s T he, add_sub_cancel_left]
  calc _ ≤ ∑ x ∈ s.erase e, |T x| := abs_sum_le_sum_abs _ _
    _ ≤ (s.erase e).card • (δ * |T e|) :=
      sum_le_card_nsmul _ _ _ fun x hx => h x (mem_of_mem_erase hx) (ne_of_mem_erase hx)
    _ ≤ s.card * (δ * |T e|) := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (erase_subset _ _))
        (by positivity)
    _ = s.card * δ * |T e| := by ring
    _ ≤ 1 / 2 * |T e| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
    _ = _ := by ring

/-- The projection of the point `j`, for the projection with the vectors `c 0, …, c d`. -/
noncomputable def proj (A : ℝ) (N n d : ℕ) (c : ℕ → ℝ × ℝ) (j : ℕ) : ℝ × ℝ :=
  ∑ a ∈ range (d + 1), coord A N n a j • c a

lemma br_proj (A : ℝ) (N n d : ℕ) (c : ℕ → ℝ × ℝ) (i j : ℕ) :
    br (proj A N n d c i) (proj A N n d c j) =
      ∑ e ∈ range (d + 1) ×ˢ range (d + 1),
        coord A N n e.1 i * coord A N n e.2 j * br (c e.1) (c e.2) := by
  simp only [br, proj, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    sum_mul_sum, ← sum_product', ← sum_sub_distrib]
  exact sum_congr rfl fun e _ => by ring

lemma br_self (u : ℝ × ℝ) : br u u = 0 := by unfold br; ring

lemma br_swap (u v : ℝ × ℝ) : br v u = -br u v := by unfold br; ring

section Dominant

variable {A : ℝ} {N t n d : ℕ} {c : ℕ → ℝ × ℝ} {X : Finset ℕ}

/-- If the term `(a, b)` is larger than all others by the factor `exp (A / 2)`, then it
determines the sign and the size of the determinant. -/
lemma dominant (hA : 8 ≤ A) (hN : 1 ≤ N) (hAd : ((d : ℝ) + 1) ^ 2 * Real.exp (-(A / 2)) ≤ 1 / 2)
    (hc : ∀ a b, a < b → b ≤ d → br (c a) (c b) ≠ 0) {i j a b : ℕ} (hij : i < j) (hj : j < n)
    (hab : a < b) (hb : b ≤ d)
    (hmax : ∀ a' b', a' < b' → b' ≤ d → ¬ (a' = a ∧ b' = b) →
      ht A N n c i j a' b' + A / 2 ≤ ht A N n c i j a b) :
    (0 < br (proj A N n d c i) (proj A N n d c j) ↔ 0 < br (c a) (c b)) ∧
      ∀ a' b', a' < b' → b' ≤ d →
        |br (c a') (c b')| / 2 ≤ |br (proj A N n d c i) (proj A N n d c j)| := by
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 ≤ A := by linarith
  let T : ℕ × ℕ → ℝ := fun e => coord A N n e.1 i * coord A N n e.2 j * br (c e.1) (c e.2)
  have hT : ∀ a b, a < b → b ≤ d → |T (a, b)| = Real.exp (ht A N n c i j a b) := by
    intro a b hab hb
    simp only [T, coord, abs_mul, Real.abs_exp, ht, lw, Real.exp_add,
      Real.exp_log (abs_pos.2 (hc a b hab hb))]
    ring
  have hle : ∀ a' b', a' < b' → b' ≤ d → |T (a', b')| ≤ |T (a, b)| := by
    intro a' b' h1 h2
    by_cases h : a' = a ∧ b' = b
    · rw [h.1, h.2]
    · rw [hT _ _ h1 h2, hT _ _ hab hb, Real.exp_le_exp]
      linarith [hmax a' b' h1 h2 h]
  have hsum := sum_dominated (s := range (d + 1) ×ˢ range (d + 1)) (T := T) (e := (a, b))
    (δ := Real.exp (-(A / 2))) (by simp; omega) (Real.exp_pos _).le (by
      rintro ⟨a', b'⟩ he hne
      simp only [mem_product, mem_range] at he
      have hne' : ¬ (a' = a ∧ b' = b) := fun h => hne (by rw [h.1, h.2])
      rcases lt_trichotomy a' b' with h | h | h
      · rw [hT _ _ h (by omega), hT _ _ hab hb, ← Real.exp_add, Real.exp_le_exp]
        linarith [hmax a' b' h (by omega) hne']
      · subst h
        simp only [T, br_self, mul_zero, abs_zero]
        positivity
      · refine le_trans ?_ (mul_le_mul_of_nonneg_left (hle b' a' h (by omega))
          (Real.exp_pos _).le)
        have hrank : rank n a' i < rank n a' j := by unfold rank; omega
        have e1 := lev_le (N := N) hA1 (Or.inr hrank)
        have e2 := lev_le_of_lt (N := N) (j' := j) hA1 h hj
        have e3 := lev_nonneg hA0 N n b' i
        have e4 : lev A N n a' j = A ^ (N * (rank n a' j + 1)) := by
          unfold lev; rw [ite_eq_right_iff]; omega
        have e5 : A * A ^ (N * rank n a' j) ≤ A ^ (N * (rank n a' j + 1)) := by
          rw [← pow_succ']
          exact pow_le_pow_right₀ hA1 (by rw [mul_add]; omega)
        have e6 : 1 ≤ A ^ (N * rank n a' j) := one_le_pow₀ hA1
        have e7 : A / 2 ≤ (A - 2) * A ^ (N * rank n a' j) := by nlinarith
        simp only [T, coord, abs_mul, Real.abs_exp]
        rw [br_swap (c b') (c a'), abs_neg, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        linarith) (by
      rw [card_product, card_range]; push_cast; rw [← sq]; exact hAd)
  rw [← br_proj] at hsum
  have hpos : 0 < coord A N n a i * coord A N n b j :=
    mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hTe : T (a, b) = coord A N n a i * coord A N n b j * br (c a) (c b) := rfl
  have hT0 : 0 < |T (a, b)| := by rw [hT _ _ hab hb]; exact Real.exp_pos _
  rw [abs_le] at hsum
  constructor
  · rw [← mul_pos_iff_of_pos_left (b := br (c a) (c b)) hpos, ← hTe]
    constructor
    · intro h
      by_contra h'
      rw [abs_of_nonpos (not_lt.1 h')] at hsum hT0
      linarith
    · intro h
      rw [abs_of_pos h] at hsum
      linarith
  · intro a' b' h1 h2
    have h3 : |br (c a') (c b')| ≤ |T (a', b')| := by
      simp only [T, coord, abs_mul, Real.abs_exp]
      refine le_mul_of_one_le_left (abs_nonneg _) (one_le_mul_of_one_le_of_one_le ?_ ?_) <;>
        exact Real.one_le_exp (lev_nonneg hA0 _ _ _ _)
    have h4 := h3.trans (hle a' b' h1 h2)
    rcases abs_cases (T (a, b)) with h | h <;>
      rcases abs_cases (br (proj A N n d c i) (proj A N n d c j)) with h' | h' <;> linarith

/-- The sign pattern when all minors are nonzero. -/
lemma sign_pattern_of_uncritical (hd : 1 ≤ d) (hA : 8 ≤ A) (ht1 : 1 ≤ t) (htN : t + 2 ≤ N)
    (hAd : ((d : ℝ) + 1) ^ 2 * Real.exp (-(A / 2)) ≤ 1 / 2)
    (hc : ∀ a b, a < b → b ≤ d → br (c a) (c b) ≠ 0) (hX : Uncritical A N t n d c X)
    {i j i' j' : ℕ} (hij : i < j) (hj : j < n) (hij' : i' < j')
    (hj' : j' < n) (hiX : i ∉ X) (hjX : j ∉ X) (hiX' : i' ∉ X) (hjX' : j' ∉ X)
    (hbi : blk X i = blk X i') (hbj : blk X j = blk X j') :
    (0 < br (proj A N n d c i) (proj A N n d c j) ↔
      0 < br (proj A N n d c i') (proj A N n d c j')) ∧
    ∀ a b, a < b → b ≤ d →
      |br (c a) (c b)| / 2 ≤ |br (proj A N n d c i) (proj A N n d c j)| := by
  obtain ⟨⟨a, b⟩, he, hmax⟩ := ((range (d + 1) ×ˢ range (d + 1)).filter fun e => e.1 < e.2)
    |>.exists_max_image (fun e => ht A N n c i j e.1 e.2) ⟨(0, 1), by simp; omega⟩
  simp only [mem_filter, mem_product, mem_range, and_imp, Prod.forall] at he hmax
  have hb : b ≤ d := by omega
  have hdom : ∀ a' b', a' < b' → b' ≤ d → ¬ (a' = a ∧ b' = b) →
      ht A N n c i j a' b' + A / 2 ≤ ht A N n c i j a b ∧
      ht A N n c i' j' a' b' + A / 2 ≤ ht A N n c i' j' a b := by
    intro a' b' h1 h2 hne
    refine (compare hA ht1 htN hX hij hj hij' hj' hiX hjX hiX' hjX' hbi hbj h1 h2 he.2 hb
      hne).resolve_right fun h => ?_
    have := hmax a' b' (by omega) (by omega) h1
    linarith [h.1]
  have p := dominant hA (by omega) hAd hc hij hj he.2 hb fun a' b' h1 h2 h3 =>
    (hdom a' b' h1 h2 h3).1
  have q := dominant hA (by omega) hAd hc hij' hj' he.2 hb fun a' b' h1 h2 h3 =>
    (hdom a' b' h1 h2 h3).2
  exact ⟨p.1.trans q.1.symm, p.2⟩

end Dominant

/-! ## Proposition 3 -/

/-- The conditions on the constant `A` for a fixed dimension. -/
lemma exists_base {d : ℕ} (hd : 2 ≤ d) :
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → 8 ≤ A ∧
      ((d : ℝ) + 1) ^ 2 * Real.exp (-(A / 2)) ≤ 1 / 2 ∧
      (d : ℝ) * Real.exp (-(A / 16)) < 1 ∧
      ∀ (N t : ℕ) (c : ℕ → ℝ × ℝ),
      (∀ a b, a < b → b ≤ d → br (c a) (c b) ≠ 0) → ∀ C : Finset ℕ,
      (∀ r ∈ C, ∃ a b a' b', a < b ∧ b ≤ d ∧ a' < b' ∧ b' ≤ d ∧
        A ^ (N * r + t + 1) ≤ |lw c a b - lw c a' b'| ∧
        |lw c a b - lw c a' b'| < A ^ (N * (r + 1) + t)) →
      C.card ≤ 2 * d - 2 := by
  obtain ⟨A₁, h1⟩ := exists_critical_bound hd
  refine ⟨max (A₁ + 1) (max 8 (max (4 * ((d : ℝ) + 1) ^ 2) (16 * d))), fun A hA => ?_⟩
  simp only [max_le_iff] at hA
  refine ⟨hA.2.1, ?_, ?_, h1 A (by linarith [hA.1]) (by linarith [hA.2.1])⟩
  · rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have := Real.add_one_le_exp (A / 2)
    linarith [hA.2.2.1]
  · rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    have := Real.add_one_le_exp (A / 16)
    linarith [hA.2.2.2]

/-- Proposition 3 when all minors are nonzero, with the lower bound (3). -/
lemma sign_pattern_nonzero {d : ℕ} (hd : 2 ≤ d) {A : ℝ} (hA : 8 ≤ A)
    (hAd : ((d : ℝ) + 1) ^ 2 * Real.exp (-(A / 2)) ≤ 1 / 2)
    (hcrit : ∀ (N t : ℕ) (c : ℕ → ℝ × ℝ),
      (∀ a b, a < b → b ≤ d → br (c a) (c b) ≠ 0) → ∀ C : Finset ℕ,
      (∀ r ∈ C, ∃ a b a' b', a < b ∧ b ≤ d ∧ a' < b' ∧ b' ≤ d ∧
        A ^ (N * r + t + 1) ≤ |lw c a b - lw c a' b'| ∧
        |lw c a b - lw c a' b'| < A ^ (N * (r + 1) + t)) →
      C.card ≤ 2 * d - 2) (n : ℕ) (c : ℕ → ℝ × ℝ)
    (hc : ∀ a b, a < b → b ≤ d → br (c a) (c b) ≠ 0) :
    ∃ X ⊆ range n, X.card ≤ 2 * d - 2 ∧ ∀ i j i' j', i < j → j < n → i' < j' → j' < n →
      i ∉ X → j ∉ X → i' ∉ X → j' ∉ X → blk X i = blk X i' → blk X j = blk X j' →
      (0 < br (proj A ((d + 1) ^ 4 + 3) n d c i) (proj A ((d + 1) ^ 4 + 3) n d c j) ↔
        0 < br (proj A ((d + 1) ^ 4 + 3) n d c i') (proj A ((d + 1) ^ 4 + 3) n d c j')) ∧
      ∀ a b, a < b → b ≤ d → |br (c a) (c b)| / 2 ≤
        |br (proj A ((d + 1) ^ 4 + 3) n d c i) (proj A ((d + 1) ^ 4 + 3) n d c j)| := by
  classical
  set N := (d + 1) ^ 4 + 3
  obtain ⟨t, ht1, htN, hshift⟩ := exists_shift
    (α := (Fin (d + 1) × Fin (d + 1)) × (Fin (d + 1) × Fin (d + 1)))
    (fun x => |lw c x.1.1 x.1.2 - lw c x.2.1 x.2.2|) (A := A) (by linarith) (N := N)
    (by simp only [Fintype.card_prod, Fintype.card_fin, N]; exact le_of_eq (by ring))
  let Crit : ℕ → Prop := fun r => ∃ a b a' b', a < b ∧ b ≤ d ∧ a' < b' ∧ b' ≤ d ∧
        A ^ (N * r + t + 1) ≤ |lw c a b - lw c a' b'| ∧
        |lw c a b - lw c a' b'| < A ^ (N * (r + 1) + t)
  let X := (range n).filter fun j => ∃ β, 1 ≤ β ∧ β ≤ d ∧ Crit (rank n β j)
  have hXmem : ∀ j, j ∈ X ↔ j < n ∧ ∃ β, 1 ≤ β ∧ β ≤ d ∧ Crit (rank n β j) := fun j => by
    simp only [X, mem_filter, mem_range]
  have hcard : X.card ≤ 2 * d - 2 := by
    have h : ∀ j, ∃ β, j ∈ X → Crit (rank n β j) := by
      intro j
      by_cases hj : j ∈ X
      · obtain ⟨-, β, -, -, h⟩ := (hXmem j).1 hj
        exact ⟨β, fun _ => h⟩
      · exact ⟨0, fun h => absurd h hj⟩
    choose β hβ using h
    have hinj : Set.InjOn (fun j => rank n (β j) j) (X : Set ℕ) := by
      intro j hj k hk hjk
      have h1 := congrArg (· % n) hjk
      simp only [rank, Nat.mul_add_mod_self_right] at h1
      rwa [Nat.mod_eq_of_lt ((hXmem j).1 hj).1, Nat.mod_eq_of_lt ((hXmem k).1 hk).1] at h1
    rw [← card_image_of_injOn hinj]
    refine hcrit N t c hc _ fun r hr => ?_
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hr
    exact hβ j hj
  have hunc : Uncritical A N t n d c X := by
    intro j hj hjX β hβ hβd a b a' b' h1 h2 h3 h4
    by_contra hcon
    unfold Splits at hcon
    push Not at hcon
    refine hjX ((hXmem j).2 ⟨hj, β, hβ, hβd, a, b, a', b', h1, h2, h3, h4, ?_, hcon.2⟩)
    by_contra hlt
    exact hshift ((⟨a, by omega⟩, ⟨b, by omega⟩), (⟨a', by omega⟩, ⟨b', by omega⟩)) _
      ⟨hcon.1, not_le.1 hlt⟩
  refine ⟨X, filter_subset _ _, hcard, ?_⟩
  intro i j i' j' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact sign_pattern_of_uncritical (by omega) hA ht1 htN hAd hc hunc h1 h2 h3 h4 h5 h6 h7 h8 h9
    h10

/-- A small perturbation makes all minors nonzero. -/
lemma eventually_minor_ne (u v : ℝ × ℝ) (a b : ℝ) (hab : a ≠ b) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) {0}ᶜ, br (u + ε • (1, a)) (v + ε • (1, b)) ≠ 0 := by
  have e : ∀ ε : ℝ, br (u + ε • (1, a)) (v + ε • (1, b)) =
      br u v + ε * ((u.1 * b - u.2 + v.2 - a * v.1) + ε * (b - a)) := by
    intro ε; simp only [br, Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul]; ring
  simp_rw [e]
  set p := br u v
  set q := u.1 * b - u.2 + v.2 - a * v.1
  have hne : ∀ᶠ ε in nhdsWithin (0 : ℝ) {0}ᶜ, ε ≠ 0 := self_mem_nhdsWithin
  by_cases hp : p = 0
  · by_cases hq : q = 0
    · filter_upwards [hne] with ε hε
      rw [hp, hq, zero_add, zero_add]
      exact mul_ne_zero hε (mul_ne_zero hε (sub_ne_zero.2 hab.symm))
    · have hc : Continuous fun ε : ℝ => q + ε * (b - a) := by fun_prop
      have := (hc.tendsto 0).eventually_ne (by simpa using hq : q + 0 * (b - a) ≠ 0)
      filter_upwards [hne, this.filter_mono nhdsWithin_le_nhds] with ε hε h
      rw [hp, zero_add]
      exact mul_ne_zero hε h
  · have hc : Continuous fun ε : ℝ => p + ε * (q + ε * (b - a)) := by fun_prop
    have := (hc.tendsto 0).eventually_ne (by simpa using hp :
      p + 0 * (q + 0 * (b - a)) ≠ 0)
    exact this.filter_mono nhdsWithin_le_nhds

/-- **Proposition 3.** For large `A` and every projection with a nonzero minor, one can delete at
most `2 d - 2` indices such that the determinants of the other projected points are nonzero and
their signs depend only on the blocks. -/
lemma sign_pattern {d : ℕ} (hd : 2 ≤ d) {A : ℝ} (hA : 8 ≤ A)
    (hAd : ((d : ℝ) + 1) ^ 2 * Real.exp (-(A / 2)) ≤ 1 / 2)
    (hcrit : ∀ (N t : ℕ) (c : ℕ → ℝ × ℝ),
      (∀ a b, a < b → b ≤ d → br (c a) (c b) ≠ 0) → ∀ C : Finset ℕ,
      (∀ r ∈ C, ∃ a b a' b', a < b ∧ b ≤ d ∧ a' < b' ∧ b' ≤ d ∧
        A ^ (N * r + t + 1) ≤ |lw c a b - lw c a' b'| ∧
        |lw c a b - lw c a' b'| < A ^ (N * (r + 1) + t)) →
      C.card ≤ 2 * d - 2) (n : ℕ) (c : ℕ → ℝ × ℝ)
    (hc : ∃ a b, a < b ∧ b ≤ d ∧ br (c a) (c b) ≠ 0) :
    ∃ X ⊆ range n, X.card ≤ 2 * d - 2 ∧ ∀ i j, i < j → j < n → i ∉ X → j ∉ X →
      br (proj A ((d + 1) ^ 4 + 3) n d c i) (proj A ((d + 1) ^ 4 + 3) n d c j) ≠ 0 ∧
      ∀ i' j', i' < j' → j' < n → i' ∉ X → j' ∉ X → blk X i = blk X i' → blk X j = blk X j' →
      (0 < br (proj A ((d + 1) ^ 4 + 3) n d c i) (proj A ((d + 1) ^ 4 + 3) n d c j) ↔
        0 < br (proj A ((d + 1) ^ 4 + 3) n d c i') (proj A ((d + 1) ^ 4 + 3) n d c j')) := by
  set N := (d + 1) ^ 4 + 3
  obtain ⟨a₀, b₀, hab, hb, hne⟩ := hc
  set μ := |br (c a₀) (c b₀)|
  have hμ : 0 < μ := abs_pos.2 hne
  let c' : ℝ → ℕ → ℝ × ℝ := fun ε a => c a + ε • (1, (a : ℝ))
  have hc0 : c' 0 = c := by funext a; simp [c']
  have hcont : ∀ i j, Continuous fun ε => br (proj A N n d (c' ε) i) (proj A N n d (c' ε) j) := by
    intro i j
    unfold br proj
    fun_prop
  have hcont' : Continuous fun ε => |br (c' ε a₀) (c' ε b₀)| := by
    unfold br; fun_prop
  have h1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) {0}ᶜ, ∀ a ∈ range (d + 1), ∀ b ∈ range (d + 1),
      a < b → br (c' ε a) (c' ε b) ≠ 0 := by
    rw [Filter.eventually_all_finset]; intro a _
    rw [Filter.eventually_all_finset]; intro b _
    by_cases h : a < b
    · filter_upwards [eventually_minor_ne (c a) (c b) a b (by exact_mod_cast h.ne)] with ε hε _
      exact hε
    · exact Filter.Eventually.of_forall fun _ h' => absurd h' h
  have h2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) {0}ᶜ, ∀ i ∈ range n, ∀ j ∈ range n,
      |br (proj A N n d (c' ε) i) (proj A N n d (c' ε) j) -
        br (proj A N n d c i) (proj A N n d c j)| < μ / 4 := by
    rw [Filter.eventually_all_finset]; intro i _
    rw [Filter.eventually_all_finset]; intro j _
    have := (hcont i j).tendsto 0
    rw [hc0] at this
    exact (Metric.tendsto_nhds.1 this (μ / 4) (by positivity)).filter_mono nhdsWithin_le_nhds
  have h3 : ∀ᶠ ε in nhdsWithin (0 : ℝ) {0}ᶜ, μ / 2 < |br (c' ε a₀) (c' ε b₀)| := by
    have := hcont'.tendsto 0
    rw [hc0] at this
    exact (this.eventually_const_lt (by change μ / 2 < μ; linarith)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨ε, e1, e2, e3⟩ := (h1.and (h2.and h3)).exists
  obtain ⟨X, hXn, hX, hpat⟩ := sign_pattern_nonzero hd hA hAd hcrit n (c' ε) fun a b h h' =>
    e1 a (by simp; omega) b (by simp; omega) h
  have key : ∀ i j, i < j → j < n → i ∉ X → j ∉ X →
      br (proj A N n d c i) (proj A N n d c j) ≠ 0 ∧
      (0 < br (proj A N n d c i) (proj A N n d c j) ↔
        0 < br (proj A N n d (c' ε) i) (proj A N n d (c' ε) j)) := by
    intro i j hij hj hi hj'
    have p1 := (hpat i j i j hij hj hij hj hi hj' hi hj' rfl rfl).2 a₀ b₀ hab hb
    have p2 := abs_lt.1 (e2 i (by simp; omega) j (by simp; omega))
    have p3 : μ / 4 < |br (proj A N n d (c' ε) i) (proj A N n d (c' ε) j)| := by linarith
    rcases lt_abs.1 p3 with h | h
    · have : 0 < br (proj A N n d c i) (proj A N n d c j) := by linarith [p2.2]
      exact ⟨this.ne', by simp only [this, true_iff]; linarith⟩
    · have : br (proj A N n d c i) (proj A N n d c j) < 0 := by linarith [p2.1]
      exact ⟨this.ne, by constructor <;> intro <;> linarith⟩
  refine ⟨X, hXn, hX, fun i j hij hj hi hj' => ⟨(key i j hij hj hi hj').1, ?_⟩⟩
  intro i' j' h1 h2 h3 h4 h5 h6
  rw [(key i j hij hj hi hj').2, (key i' j' h1 h2 h3 h4).2]
  exact (hpat i j i' j' hij hj h1 h2 hi hj' h3 h4 h5 h6).1

end StabbingTrianglesFlats

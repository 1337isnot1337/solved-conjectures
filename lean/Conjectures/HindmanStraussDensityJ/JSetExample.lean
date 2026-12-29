import Conjectures.HindmanStraussDensityJ.Blocks

/-!
# A J-set with an empty preimage

The matrix with the twelve rows `t + j w`, for `t` one of `x`, `2 x + y`, `4 x + 2 y + z`,
`5 x + 3 y + z` and `j = 0, 1, 2`, is image partition regular and maps `(1, -1, -1, 0)` to the
vector of ones. The union of the blocks from the file `Blocks` is a J-set that contains no image of
this matrix.
-/

open Finset Matrix
open scoped Classical

namespace HindmanStraussDensityJ

open EssentialCrMatrixPreimages (im im_apply ImagePartitionRegular solPNat IsJSet toInt_shiftSum)
open EssentialCrMatrixPreimages.Scalar (toInt)

/-! ### The union of the blocks is a J-set -/

/-- The union of the blocks. -/
def union (g : ℕ → ℕ × Finset ℕ) : Set ℕ+ := {c | ∃ i, InBlock g i c}

section JSet

variable {k : ℕ} (x : ℕ → Fin k → ℕ+)

/-- The sum of function `c` over the index set `H`. -/
def S (H : Finset ℕ) (c : Fin k) : ℕ := ∑ t ∈ H, (x t c : ℕ)

/-- The pairs `a`, `b` of indices have positive differences that fail the second test. -/
def Fails (g : ℕ → ℕ × Finset ℕ) (H : Finset ℕ) (a b : Fin k × Fin k) : Prop :=
  ∃ r s h n, 0 < r ∧ 0 < s ∧ S x H a.2 = S x H a.1 + r ∧ S x H b.2 = S x H b.1 + s ∧
    2 ^ h ∣ r ∧ s ∈ E g n h

theorem S_biUnion {B : ℕ → Finset ℕ} (hB : ∀ i j, i < j → ∀ u ∈ B i, ∀ v ∈ B j, u < v)
    (I : Finset ℕ) (c : Fin k) : S x (I.biUnion B) c = ∑ i ∈ I, S x (B i) c :=
  PolynomialJSets.sum_blocks hB _ _

/-- The offsets of the sums over `H` from their minimum `μ`. -/
theorem exists_offsets (hk : 1 ≤ k) (H : Finset ℕ) :
    ∃ (μ : ℕ) (P : Finset ℕ), 0 ∈ P ∧ #P ≤ k ∧ (∀ c, μ + (S x H c - μ) = S x H c) ∧
      (∀ c, S x H c - μ ∈ P) ∧ ∀ p ∈ P, ∃ c, S x H c = μ + p := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨c₀, hc₀⟩ := Finite.exists_min (S x H)
  refine ⟨S x H c₀, univ.image fun c => S x H c - S x H c₀, ?_, ?_, fun c => ?_, fun c => ?_, ?_⟩
  · exact mem_image.2 ⟨c₀, mem_univ _, Nat.sub_self _⟩
  · exact card_image_le.trans (by simp)
  · exact Nat.add_sub_cancel' (hc₀ c)
  · exact mem_image_of_mem _ (mem_univ c)
  · intro p hp
    obtain ⟨c, -, rfl⟩ := mem_image.1 hp
    exact ⟨c, (Nat.add_sub_cancel' (hc₀ c)).symm⟩

/-- An index set that passes the tests gives the conclusion of the definition of a J-set. -/
theorem of_not_fails {g : ℕ → ℕ × Finset ℕ} (hg : Built g) (hk : 1 ≤ k) {H : Finset ℕ}
    (hdvd : ∀ c c' r, S x H c' = S x H c + r → 2 ^ k ∣ r) (h : ∀ a b, ¬ Fails x g H a b) :
    ∃ a : ℕ+, ∀ c, EssentialCrMatrixPreimages.shiftSum a (fun t => x t c) H ∈ union g := by
  obtain ⟨μ, P, h0, hP, h1, h2, h3⟩ := exists_offsets x hk H
  have h4 : ∀ r ∈ diffs P, ∃ a : Fin k × Fin k, S x H a.2 = S x H a.1 + r := by
    rintro r ⟨-, u, hu, hv⟩
    obtain ⟨c, hc⟩ := h3 u hu
    obtain ⟨c', hc'⟩ := h3 _ hv
    exact ⟨(c, c'), by dsimp only; omega⟩
  have h5 : ∀ n, Test g n P := fun n => by
    refine ⟨fun r hr => ?_, fun r hr s hs h' hh hE => ?_⟩
    · obtain ⟨a, ha⟩ := h4 r hr
      exact (pow_dvd_pow 2 hP).trans (hdvd _ _ r ha)
    · obtain ⟨a, ha⟩ := h4 r hr
      obtain ⟨b, hb⟩ := h4 s hs
      exact h a b ⟨r, s, h', n, hr.1, hs.1, ha, hb, hh, hE⟩
  obtain ⟨n, hn, h6⟩ := exists_proposal P (μ + 1)
  have h7 := hg.placed n (h6 ▸ h0) (h6 ▸ h5 n)
  have h8 := hg.le_start n
  obtain ⟨a, ha⟩ : ∃ a : ℕ+, (a : ℕ) = (g n).1 - μ := ⟨⟨(g n).1 - μ, by omega⟩, rfl⟩
  refine ⟨a, fun c => ⟨n, S x H c - μ, by rw [h7, h6]; exact h2 c, ?_⟩⟩
  have h9 := toInt_shiftSum a (fun t => x t c) H
  simp only [toInt] at h9
  have h10 : ∑ t ∈ H, ((x t c : ℕ) : ℤ) = (S x H c : ℕ) := by rw [S, Nat.cast_sum]
  rw [h10] at h9
  have := h1 c
  omega

end JSet

/-- Sums over successive blocks can be made divisible by `N`. -/
theorem residue_zero {N : ℕ} {f : Finset ℕ → ℕ} {B : ℕ → Finset ℕ}
    (hf : ∀ I : Finset ℕ, f (I.biUnion B) = ∑ i ∈ I, f (B i)) {q : ℕ}
    (h : ∀ I : Finset ℕ, I.Nonempty → f (I.biUnion B) % N = q) (I : Finset ℕ) (hI : I.Nonempty) :
    N ∣ f (I.biUnion B) := by
  have h1 := h {0} (singleton_nonempty 0)
  have h2 := h {1} (singleton_nonempty 1)
  have h3 := h {0, 1} (insert_nonempty _ _)
  rw [hf, sum_singleton] at h1 h2
  rw [hf, sum_pair zero_ne_one, Nat.add_mod, h1, h2] at h3
  have h4 : q = 0 := by
    have h5 : q % N = q := by rw [← h1, Nat.mod_mod]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [Nat.mod_zero] at h3; omega
    · have h6 : q < N := h5 ▸ Nat.mod_lt _ hN
      by_contra h7
      rcases lt_or_ge (q + q) N with h8 | h8
      · rw [Nat.mod_eq_of_lt h8] at h3; omega
      · rw [Nat.mod_eq_sub_mod h8, Nat.mod_eq_of_lt (by omega)] at h3; omega
  exact Nat.dvd_of_mod_eq_zero ((h I hI).trans h4)

/-- The union of the blocks is a J-set. -/
theorem isJSet_union {g : ℕ → ℕ × Finset ℕ} (hg : Built g) : IsJSet (union g) := by
  intro k hk x
  have hN : 0 < 2 ^ k := by positivity
  -- colour an index set by its residues and by a failure of the second test
  let col : Finset ℕ → (Fin k → Fin (2 ^ k)) × Option ((Fin k × Fin k) × (Fin k × Fin k)) :=
    fun H => (fun c => ⟨S x H c % 2 ^ k, Nat.mod_lt _ hN⟩,
      if h : ∃ p : (Fin k × Fin k) × (Fin k × Fin k), Fails x g H p.1 p.2 then some h.choose
      else none)
  obtain ⟨B, hB, hBlt, ⟨q, o⟩, hq⟩ := PolynomialJSets.hindman_blocks col
  have hres : ∀ I : Finset ℕ, I.Nonempty → ∀ c, 2 ^ k ∣ S x (I.biUnion B) c := fun I hI c =>
    residue_zero (f := fun H => S x H c) (fun I => S_biUnion x hBlt I c)
      (fun I hI => congrArg Fin.val (congrFun (congrArg Prod.fst (hq I hI)) c)) I hI
  have hdvd : ∀ c c' r, S x (B 0) c' = S x (B 0) c + r → 2 ^ k ∣ r := fun c c' r h => by
    have h1 := hres {0} (singleton_nonempty 0)
    simp only [singleton_biUnion] at h1
    exact (Nat.dvd_add_right (h1 c)).1 (h ▸ h1 c')
  cases o with
  | none =>
    have h1 := congrArg Prod.snd (hq {0} (singleton_nonempty 0))
    simp only [col, singleton_biUnion] at h1
    have h2 : ¬ ∃ p : (Fin k × Fin k) × (Fin k × Fin k), Fails x g (B 0) p.1 p.2 := fun h => by
      rw [dite_eq_left h] at h1
      exact Option.some_ne_none _ h1
    obtain ⟨a, ha⟩ := of_not_fails x hg hk hdvd fun a b h => h2 ⟨(a, b), h⟩
    exact ⟨a, B 0, hB 0, ha⟩
  | some p =>
    exfalso
    obtain ⟨a, b⟩ := p
    have h1 : ∀ I : Finset ℕ, I.Nonempty → Fails x g (I.biUnion B) a b := fun I hI => by
      have h2 := congrArg Prod.snd (hq I hI)
      simp only [col] at h2
      split_ifs at h2 with h
      have h3 := h.choose_spec
      rw [Option.some.inj h2] at h3
      exact h3
    -- the differences for the single blocks
    have h2 : ∀ i, ∃ r s, 0 < r ∧ 0 < s ∧ S x (B i) a.2 = S x (B i) a.1 + r ∧
        S x (B i) b.2 = S x (B i) b.1 + s := fun i => by
      obtain ⟨r, s, -, -, h3, h4, h5, h6, -⟩ := h1 {i} (singleton_nonempty i)
      rw [singleton_biUnion] at h5 h6
      exact ⟨r, s, h3, h4, h5, h6⟩
    choose r s hr hs hra hsb using h2
    have h3 : ∀ I : Finset ℕ, I.Nonempty → ∃ h n, 2 ^ h ∣ ∑ i ∈ I, r i ∧
        ∑ i ∈ I, s i ∈ E g n h := fun I hI => by
      obtain ⟨r', s', h, n, -, -, h4, h5, h6, h7⟩ := h1 I hI
      simp only [S_biUnion x hBlt] at h4 h5
      simp only [hra, sum_add_distrib] at h4
      simp only [hsb, sum_add_distrib] at h5
      exact ⟨h, n, by rwa [Nat.add_left_cancel h4], by rwa [Nat.add_left_cancel h5]⟩
    -- the exponent of two in `r 0`
    obtain ⟨e, he⟩ : ∃ e, ¬ 2 ^ (e + 1) ∣ r 0 :=
      ⟨r 0, fun h => by
        have h4 := Nat.le_of_dvd (hr 0) h
        have := Nat.lt_two_pow_self (n := r 0 + 1)
        omega⟩
    -- groups of later blocks with sums divisible by a larger power
    obtain ⟨G, hG, hGlt, q', hq'⟩ := PolynomialJSets.hindman_blocks fun H =>
      (⟨(∑ i ∈ H, r (i + 1)) % 2 ^ (e + 1), Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ (e + 1)))
    refine hg.no_translate (h := e) (c₀ := s 0) (t := fun j => ∑ i ∈ G j, s (i + 1))
      (fun j => sum_pos (fun i _ => hs _) (hG j)) fun I hI => ?_
    have h4 : 2 ^ (e + 1) ∣ ∑ i ∈ I.biUnion G, r (i + 1) :=
      residue_zero (f := fun H => ∑ i ∈ H, r (i + 1))
        (fun I => PolynomialJSets.sum_blocks hGlt _ I)
        (fun I hI => congrArg Fin.val (hq' I hI)) I hI
    have h5 : ∀ f : ℕ → ℕ, ∑ i ∈ insert 0 ((I.biUnion G).image (· + 1)), f i =
        f 0 + ∑ i ∈ I.biUnion G, f (i + 1) := fun f => by
      rw [sum_insert (by simp), sum_image fun a _ b _ h => Nat.succ_injective h]
    obtain ⟨h, n, h6, h7⟩ := h3 _ (insert_nonempty 0 ((I.biUnion G).image (· + 1)))
    rw [h5] at h6 h7
    rw [PolynomialJSets.sum_blocks hGlt] at h7
    have h8 : h ≤ e := by
      by_contra! hcon
      exact he ((Nat.dvd_add_left h4).1 ((pow_dvd_pow 2 hcon).trans h6))
    obtain ⟨i, j, h9, h10, h11, h12, h13⟩ := h7
    exact ⟨n, i, j, h9, h10, h11.trans h8, h12.trans h8, h13⟩

/-! ### The matrix -/

/-- The matrix with the rows `t + j w` in the variables `x`, `y`, `z`, `w`. The first index gives
`t` among `x`, `2 x + y`, `4 x + 2 y + z`, `5 x + 3 y + z`, and the second index gives `j`. -/
def jMatrix : Matrix (Fin 4 × Fin 3) (Fin 4) ℚ := fun r =>
  ![(![1, 2, 4, 5] : Fin 4 → ℚ) r.1, (![0, 1, 2, 3] : Fin 4 → ℚ) r.1, (![0, 0, 1, 1] : Fin 4 → ℚ) r.1,
    (r.2 : ℕ)]

theorem im_jMatrix (v : Fin 4 → ℤ) (t : Fin 4) (j : Fin 3) : im jMatrix v (t, j) =
    ((![v 0, 2 * v 0 + v 1, 4 * v 0 + 2 * v 1 + v 2, 5 * v 0 + 3 * v 1 + v 2] t +
      (j : ℕ) * v 3 : ℤ) : ℚ) := by
  fin_cases t <;> simp [im_apply, jMatrix, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

/-- Among many translates of a set of positive mass two overlap, beyond any bound. -/
theorem exists_overlap {M : Mean ℤ} (h1 : M.Inv) (h2 : Far₁ M) {P : Set ℤ} (h3 : 0 < M.mass P)
    (f : ℕ → ℤ) : ∃ N, ∀ K : ℤ, ∃ i j, i < j ∧ j < N ∧
      ∃ c, K < c ∧ c + f i ∈ P ∧ c + f j ∈ P := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / M.mass P)
  rw [div_lt_iff₀ h3] at hN
  refine ⟨N, fun K => ?_⟩
  let A : ℕ → Set ℤ := fun i => {c | c + f i ∈ P} ∩ {c | K < c}
  have h4 : ∀ i, M.mass (A i) = M.mass P := fun i => by
    rw [M.mass_inter_of_one (h2 K), h1.mass]
  have hb : ∀ i, Bd (ind (A i)) := fun i => Bd.ind _
  have h5 : M.val (fun c => ∑ i ∈ range N, ind (A i) c) = N * M.mass P := by
    rw [M.sum _ hb]
    refine (sum_congr rfl fun i _ => h4 i).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  obtain ⟨c, hc⟩ := M.exists_ge (Bd.sum fun i _ => hb i) (h5 ▸ hN)
  have h6 : 1 < #((range N).filter fun i => c ∈ A i) := by
    have h7 : ∑ i ∈ range N, ind (A i) c = #((range N).filter fun i => c ∈ A i) := by
      rw [card_filter]
      push_cast
      refine sum_congr rfl fun i _ => ?_
      unfold ind
      split_ifs <;> rfl
    rw [h7] at hc
    exact_mod_cast hc
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 h6
  obtain ⟨hiN, hi⟩ := mem_filter.1 hi
  obtain ⟨hjN, hj⟩ := mem_filter.1 hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, j, h, mem_range.1 hjN, c, hi.2, hi.1, hj.1⟩
  · exact ⟨j, i, h, mem_range.1 hiN, c, hi.2, hj.1, hi.1⟩

theorem unital_jMatrix : Unital jMatrix := by
  refine ⟨fun r χ => ?_, ![1, -1, -1, 0], ?_⟩
  · obtain ⟨u, hu⟩ := exists_dense_class χ
    obtain ⟨M, h1, h2, h3⟩ := upperDensity_pos_iff.1 hu
    set D := ints (χ ⁻¹' {u})
    -- a common step for many progressions
    obtain ⟨N, η, hη, h4⟩ := exists_recurrence (Fin 3) h3
    obtain ⟨J, hJ, h5⟩ := h4 ℤ M h1 D le_rfl ℤ (fun _ => 1)
      fun j => AddMonoidHom.mulLeft ((j : ℕ) : ℤ)
    set w : ℤ := ∑ _j ∈ J, 1 with hw
    have hw0 : 0 < w := by rw [hw]; simpa using hJ
    set P : Set ℤ := {t | ∀ j : Fin 3, t + AddMonoidHom.mulLeft ((j : ℕ) : ℤ) w ∈ D}
    have hP : 0 < M.mass P := hη.trans_le h5
    have hbig : ∀ K : ℤ, ∃ t ∈ P, K < t := fun K =>
      M.nonempty_of_mass_pos (hP.trans_eq (M.mass_inter_of_one (h2 K)).symm)
    choose next hn hn' using hbig
    -- elements of `P` that at least double
    let f : ℕ → ℤ := fun n => Nat.rec (next 0) (fun _ y => next (2 * y)) n
    have hf : ∀ n, f n ∈ P ∧ 0 < f n ∧ 2 * f n < f (n + 1) := fun n => by
      have h6 : f n ∈ P ∧ 0 < f n := by
        induction n with
        | zero => exact ⟨hn 0, hn' 0⟩
        | succ n ih =>
          have h7 : 2 * f n < f (n + 1) := hn' _
          exact ⟨hn _, by have := ih.2; omega⟩
      exact ⟨h6.1, h6.2, hn' _⟩
    have hf' : ∀ i j, i < j → 2 * f i < f j := fun i j hij => by
      induction j, hij using Nat.le_induction with
      | base => exact (hf i).2.2
      | succ j hj ih => have := (hf j).2; have := (hf i).2.1; omega
    obtain ⟨n, h6⟩ := exists_overlap h1 h2 hP f
    obtain ⟨i, j, hij, hjn, c, hc, hci, hcj⟩ := h6 (2 * f n)
    have a1 := (hf i).2.1
    have a2 := hf' i j hij
    have a3 := hf' j n hjn
    obtain ⟨v, hv⟩ := exists_toZ (x := ![f i, f j - 2 * f i, c + f i - 2 * f j, w]) (by
      intro t
      fin_cases t
      · exact a1
      · change 0 < f j - 2 * f i; omega
      · change 0 < c + f i - 2 * f j; omega
      · exact hw0)
    refine ⟨u, v, mem_solPNat_iff.2 fun r => ?_⟩
    have h7 : ∀ t : Fin 4, (![f i, f j, c + f i, c + f j] : Fin 4 → ℤ) t ∈ P := by
      intro t
      fin_cases t
      · exact (hf i).1
      · exact (hf j).1
      · exact hci
      · exact hcj
    obtain ⟨m, hm, h8⟩ := h7 r.1 r.2
    refine ⟨m, hm, ?_⟩
    rw [hv, im_jMatrix _ r.1 r.2]
    have h9 : ((m : ℕ) : ℤ) = (![f i, f j, c + f i, c + f j] : Fin 4 → ℤ) r.1 + (r.2 : ℕ) * w := h8
    rw [← Int.cast_natCast (R := ℚ) (m : ℕ), h9, Int.cast_inj]
    congr 1
    obtain ⟨t, l⟩ := r
    fin_cases t <;> simp <;> ring
  · funext i
    have h := im_jMatrix ![1, -1, -1, 0] i.1 i.2
    refine h.trans ?_
    obtain ⟨t, j⟩ := i
    fin_cases t <;> simp

/-- The union of the blocks contains no image of the matrix. -/
theorem solPNat_union {g : ℕ → ℕ × Finset ℕ} (hg : Built g) : solPNat jMatrix (union g) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro v hv
  let F : Fin 4 → ℕ := ![v 0, 2 * v 0 + v 1, 4 * v 0 + 2 * v 1 + v 2, 5 * v 0 + 3 * v 1 + v 2]
  have h1 : ∀ (t : Fin 4) (j : ℕ), j < 3 → ∃ i, InBlock g i (F t + j * v 3) := by
    intro t j hj
    obtain ⟨c, ⟨i, hi⟩, h2⟩ := mem_solPNat_iff.1 hv (t, ⟨j, hj⟩)
    rw [im_jMatrix] at h2
    have h3 : (c : ℕ) = F t + j * v 3 := by
      have h4 : ((F t + j * v 3 : ℕ) : ℤ) = (c : ℕ) := by
        refine Eq.trans ?_ (by exact_mod_cast h2 : _ = ((c : ℕ) : ℤ))
        fin_cases t <;> simp [F, toZ]
      exact_mod_cast h4.symm
    exact ⟨i, h3 ▸ hi⟩
  have := (v 0).pos
  have := (v 1).pos
  have := (v 2).pos
  refine hg.no_image (a := F 0) (b := F 1) (c := F 2) (d := F 3) (w := v 3) ?_ (v 3).pos ?_ ?_ ?_ ?_
  · exact (v 0).pos
  · simp [F]
  · simp [F]; omega
  · simp [F]; omega
  · intro t ht j hj
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> exact h1 _ j hj

/-- **A J-set with an empty preimage.** The matrix satisfies condition (h), and for one J-set of
positive integers its preimage is empty. -/
theorem jSet_counterexample :
    Unital jMatrix ∧ ∃ C : Set ℕ+, IsJSet C ∧ solPNat jMatrix C = ∅ := by
  obtain ⟨g, hg⟩ := exists_built
  exact ⟨unital_jMatrix, union g, isJSet_union hg, solPNat_union hg⟩

end HindmanStraussDensityJ

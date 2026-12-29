import Conjectures.PsEarPurity.TwoBalls
import Conjectures.PsEarPurity.Table
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.List.Sort

/-!
# Exactly two balls: the finite check

Every numerical profile with `m ≥ 3` boundary blocks that belongs to a complex of dimension at most
four, or to a complex of dimension five on nine vertices, is realized by a triple in the table. All
computations are carried out by the kernel, on the values of the polynomials at `1000`.
-/

namespace PsEarPurity

open Finset Polynomial

/-! ### Polynomials with small nonnegative coefficients -/

/-- All coefficients are nonnegative. -/
def Nonneg (p : ℤ[X]) : Prop := ∀ n, 0 ≤ p.coeff n

theorem Nonneg.add {p q : ℤ[X]} (hp : Nonneg p) (hq : Nonneg q) : Nonneg (p + q) := fun n => by
  rw [coeff_add]
  exact add_nonneg (hp n) (hq n)

theorem Nonneg.mul {p q : ℤ[X]} (hp : Nonneg p) (hq : Nonneg q) : Nonneg (p * q) := fun n => by
  rw [coeff_mul]
  exact sum_nonneg fun x _ => mul_nonneg (hp _) (hq _)

theorem nonneg_X_pow (k : ℕ) : Nonneg (X ^ k) := fun n => by
  rw [coeff_X_pow]
  split_ifs <;> simp

theorem nonneg_br (b : ℕ) : Nonneg (br b) := fun n => by
  rw [br, finsetSum_coeff]
  exact sum_nonneg fun k _ => nonneg_X_pow k n

theorem nonneg_prod_br (l : List ℕ) : Nonneg (l.map br).prod := by
  induction l with
  | nil => simpa using nonneg_X_pow 0
  | cons b l ih =>
    rw [List.map_cons, List.prod_cons]
    exact (nonneg_br b).mul ih

theorem nonneg_gf {ι : Type*} [Fintype ι] (M : Finset (ι → ℕ)) : Nonneg (gf M) := fun n => by
  rw [coeff_gf]
  exact Int.natCast_nonneg _

theorem coeff_le_eval_one {p : ℤ[X]} (hp : Nonneg p) (n : ℕ) : p.coeff n ≤ p.eval 1 := by
  rw [eval_eq_sum_range]
  simp only [one_pow, mul_one]
  by_cases hn : n ≤ p.natDegree
  · exact single_le_sum (f := fun i => p.coeff i) (fun i _ => hp i)
      (mem_range.2 (Nat.lt_succ_of_le hn))
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hn)]
    exact sum_nonneg fun i _ => hp i

/-- Polynomials with coefficients in `[0, K)` are determined by their values at `K`. -/
theorem eq_of_eval_eq {K : ℤ} (N : ℕ) : ∀ {p q : ℤ[X]}, p.natDegree ≤ N → q.natDegree ≤ N →
    (∀ n, 0 ≤ p.coeff n ∧ p.coeff n < K) → (∀ n, 0 ≤ q.coeff n ∧ q.coeff n < K) →
    p.eval K = q.eval K → p = q := by
  have step : ∀ {p q : ℤ[X]}, (∀ n, 0 ≤ p.coeff n ∧ p.coeff n < K) →
      (∀ n, 0 ≤ q.coeff n ∧ q.coeff n < K) → p.eval K = q.eval K → p.coeff 0 = q.coeff 0 := by
    intro p q hp hq h
    have h1 : ∀ r : ℤ[X], r.eval K = r.divX.eval K * K + r.coeff 0 := fun r => by
      conv_lhs => rw [← divX_mul_X_add r]
      simp
    rw [h1 p, h1 q] at h
    have h2 := congrArg (· % K) h
    simp only [Int.mul_add_emod_self_right] at h2
    rwa [Int.emod_eq_of_lt (hp 0).1 (hp 0).2, Int.emod_eq_of_lt (hq 0).1 (hq 0).2] at h2
  induction N with
  | zero =>
    intro p q h1 h2 hp hq h
    rw [eq_C_of_natDegree_le_zero h1, eq_C_of_natDegree_le_zero h2, step hp hq h]
  | succ N ih =>
    intro p q h1 h2 hp hq h
    have h0 := step hp hq h
    have hK : K ≠ 0 := by
      have := hp 0
      omega
    have h3 : p.divX = q.divX := by
      refine ih ?_ ?_ (fun n => ?_) (fun n => ?_) ?_
      · rw [natDegree_divX_eq_natDegree_tsub_one]
        omega
      · rw [natDegree_divX_eq_natDegree_tsub_one]
        omega
      · rw [coeff_divX]
        exact hp _
      · rw [coeff_divX]
        exact hq _
      · rw [← divX_mul_X_add p, ← divX_mul_X_add q, h0] at h
        simp only [eval_add, eval_mul, eval_X, eval_C] at h
        exact mul_right_cancel₀ hK (add_right_cancel h)
    rw [← divX_mul_X_add p, ← divX_mul_X_add q, h0, h3]

/-! ### Values at a natural number -/

/-- The value of `[b]` at `K`. -/
def brN (K : ℕ) : ℕ → ℕ
  | 0 => 0
  | b + 1 => K * brN K b + 1

theorem eval_br (K b : ℕ) : (br b).eval (K : ℤ) = brN K b := by
  induction b with
  | zero => simp [br, brN]
  | succ b ih =>
    have h : br (b + 1) = X * br b + 1 := by
      rw [br, sum_range_succ', br, mul_sum, pow_zero]
      exact congrArg (· + 1) (sum_congr rfl fun i _ => pow_succ' _ _)
    rw [h, brN]
    simp [ih]

/-- The value at `K` of the product of the polynomials `[b]` for the members of a list. -/
def prodN (K : ℕ) : List ℕ → ℕ
  | [] => 1
  | b :: l => brN K b * prodN K l

theorem eval_prod_br (K : ℕ) (l : List ℕ) : ((l.map br).prod).eval (K : ℤ) = prodN K l := by
  induction l with
  | nil => simp [prodN]
  | cons b l ih => simp [prodN, ih, eval_br]

/-- The value at `K` of the generating polynomial of the box with `m` side lengths `f`. -/
def boxN (K : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => boxN K f m * brN K (f m)

theorem eval_gf_box (K m : ℕ) (f : ℕ → ℕ) :
    (gf (box fun i : Fin m => f i)).eval (K : ℤ) = boxN K f m := by
  rw [gf_box, Fin.prod_univ_eq_prod_range (fun i => br (f i)) m, eval_prod]
  simp only [eval_br]
  induction m with
  | zero => simp [boxN]
  | succ m ih => rw [prod_range_succ, ih, boxN, Nat.cast_mul]

/-! ### Certificates -/

/-- The side lengths of the box of divisors of the monomial with exponents `T`. -/
def side (T : List ℕ) (i : ℕ) : ℕ := T.getD i 0 + 1

/-- The sum of the first `m` exponents. -/
def sumN (T : List ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => sumN T m + T.getD m 0

/-- The check of one line of the table by inclusion and exclusion. -/
def certOK (d m : ℕ) (x : ℕ × List ℕ × List ℕ × List ℕ) : Bool :=
  sumN x.2.1 m == d && sumN x.2.2.1 m == d && sumN x.2.2.2 m == d &&
  x.1 + boxN 1000 (fun i => min (side x.2.1 i) (side x.2.2.1 i)) m +
      (boxN 1000 (fun i => min (side x.2.1 i) (side x.2.2.2 i)) m +
        boxN 1000 (fun i => min (side x.2.2.1 i) (side x.2.2.2 i)) m) ==
    boxN 1000 (side x.2.1) m + boxN 1000 (side x.2.2.1) m + boxN 1000 (side x.2.2.2) m +
      boxN 1000 (fun i => min (min (side x.2.1 i) (side x.2.2.1 i)) (side x.2.2.2 i)) m &&
  Nat.blt (boxN 1 (side x.2.1) m + boxN 1 (side x.2.2.1) m + boxN 1 (side x.2.2.2) m) 1000

theorem box_inter {ι : Type*} [Fintype ι] [DecidableEq ι] (b c : ι → ℕ) :
    box b ∩ box c = box fun i => min (b i) (c i) := by
  ext v
  simp only [mem_inter, mem_box, lt_min_iff]
  exact forall_and.symm

theorem gf_union_add_inter {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Finset (ι → ℕ)) :
    gf (A ∪ B) + gf (A ∩ B) = gf A + gf B := sum_union_inter

theorem sum_side (T : List ℕ) (m : ℕ) : ∑ i : Fin m, side T i = sumN T m + m := by
  rw [Fin.sum_univ_eq_sum_range (side T) m]
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sum_range_succ, ih, sumN, side]
    omega

/-- A checked certificate gives a pure multicomplex with the encoded generating polynomial. -/
theorem exists_pure_of_certOK {d m : ℕ} {x : ℕ × List ℕ × List ℕ × List ℕ}
    (h : certOK d m x = true) : ∃ M : Finset (Fin m → ℕ), IsPureMulticomplex d M ∧
      (gf M).eval (1000 : ℤ) = x.1 ∧ ∀ n, (gf M).coeff n < 1000 := by
  obtain ⟨v, T1, T2, T3⟩ := x
  simp only [certOK, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hie : ∀ A B C : Finset (Fin m → ℕ), gf (A ∪ (B ∪ C)) + gf (A ∩ B) + (gf (A ∩ C) +
      gf (B ∩ C)) = gf A + gf B + gf C + gf ((A ∩ B) ∩ C) := by
    intro A B C
    have k1 := gf_union_add_inter A (B ∪ C)
    have k2 := gf_union_add_inter B C
    have k3 := gf_union_add_inter (A ∩ B) (A ∩ C)
    rw [← inter_union_distrib_left] at k3
    have k4 : (A ∩ B) ∩ (A ∩ C) = (A ∩ B) ∩ C := by
      ext x
      simp only [mem_inter]
      tauto
    rw [k4] at k3
    linear_combination k1 + k2 - k3
  have hsum := hie (box fun i => side T1 i) (box fun i => side T2 i) (box fun i => side T3 i)
  simp only [box_inter] at hsum
  refine ⟨box (fun i => side T1 i) ∪ (box (fun i => side T2 i) ∪ box fun i => side T3 i), ?_, ?_,
    fun n => ?_⟩
  · refine isPure_of_boxes {fun i : Fin m => side T1 i, fun i : Fin m => side T2 i,
      fun i : Fin m => side T3 i} ⟨_, Set.mem_insert _ _⟩
      (fun v => by simp [mem_union]) ?_
    intro b hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rw [Fintype.card_fin]
    rcases hb with rfl | rfl | rfl
    · exact ⟨fun i => Nat.succ_pos _, by rw [sum_side, h1]⟩
    · exact ⟨fun i => Nat.succ_pos _, by rw [sum_side, h2]⟩
    · exact ⟨fun i => Nat.succ_pos _, by rw [sum_side, h3]⟩
  · have h6 := congrArg (fun p : ℤ[X] => p.eval ((1000 : ℕ) : ℤ)) hsum
    simp only [eval_add] at h6
    rw [eval_gf_box 1000 m (side T1), eval_gf_box 1000 m (side T2), eval_gf_box 1000 m (side T3),
      eval_gf_box 1000 m fun i => min (side T1 i) (side T2 i),
      eval_gf_box 1000 m fun i => min (side T1 i) (side T3 i),
      eval_gf_box 1000 m fun i => min (side T2 i) (side T3 i),
      eval_gf_box 1000 m fun i => min (min (side T1 i) (side T2 i)) (side T3 i)] at h6
    have h7 : ((1000 : ℕ) : ℤ) = 1000 := rfl
    rw [h7] at h6
    dsimp only at h4 ⊢
    zify at h4
    linarith
  · refine (coeff_le_eval_one (nonneg_gf _) n).trans_lt ?_
    have h6 := congrArg (fun p : ℤ[X] => p.eval ((1 : ℕ) : ℤ)) (gf_union_add_inter
      (box fun i : Fin m => side T1 i) (box (fun i => side T2 i) ∪ box fun i => side T3 i))
    have h7 := congrArg (fun p : ℤ[X] => p.eval ((1 : ℕ) : ℤ)) (gf_union_add_inter
      (box fun i : Fin m => side T2 i) (box fun i => side T3 i))
    simp only [eval_add, eval_gf_box] at h6 h7
    have h8 : ∀ M : Finset (Fin m → ℕ), 0 ≤ (gf M).eval ((1 : ℕ) : ℤ) := fun M => by
      simp [gf, eval_finsetSum]
    have h9 := h8 (box (fun i => side T1 i) ∩ (box (fun i => side T2 i) ∪ box fun i => side T3 i))
    have h10 := h8 (box (fun i => side T2 i) ∩ box fun i => side T3 i)
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl]
    zify at h5
    linarith

/-! ### Enumeration of the numerical profiles -/

/-- Test `f` on all lists of `w` entries in increasing order with sum `t` and entries at least
`r`. -/
def allLists : ℕ → ℕ → ℕ → (List ℕ → Bool) → Bool
  | 0, t, _, f => !(t == 0) || f []
  | w + 1, t, r, f => (List.range (t + 1)).all fun i =>
      Nat.blt i r || Nat.blt t ((w + 1) * i) || allLists w (t - i) i fun l => f (i :: l)

theorem allLists_spec {w : ℕ} : ∀ {t r : ℕ} {f : List ℕ → Bool}, allLists w t r f = true →
    ∀ l : List ℕ, l.length = w → l.sum = t → l.Pairwise (· ≤ ·) → (∀ x ∈ l, r ≤ x) →
      f l = true := by
  induction w with
  | zero =>
    intro t r f h l h1 h2 _ _
    obtain rfl := List.length_eq_zero_iff.1 h1
    simp only [List.sum_nil] at h2
    subst h2
    simpa [allLists] using h
  | succ w ih =>
    intro t r f h l h1 h2 h3 h4
    rcases l with _ | ⟨i, l⟩
    · simp at h1
    · rw [List.sum_cons] at h2
      rw [List.length_cons] at h1
      rw [List.pairwise_cons] at h3
      have h5 : ∀ (l : List ℕ), (∀ x ∈ l, i ≤ x) → l.length * i ≤ l.sum := fun l hl => by
        simpa using List.length_nsmul_le_sum l i hl
      have h6 := h5 l h3.1
      rw [allLists, List.all_eq_true] at h
      have h7 := h i (List.mem_range.2 (by omega))
      have h8 : ¬ i < r := not_lt.2 (h4 i List.mem_cons_self)
      have h9 : ¬ t < (w + 1) * i := by
        rw [add_mul, one_mul, not_lt]
        rw [show l.length = w by omega] at h6
        omega
      simp only [Bool.or_eq_true, Nat.blt_eq, h8, h9, false_or] at h7
      exact ih h7 l (by omega) (by omega) h3.2 h3.1

/-- Test `f` on all lists of `w` pairs `(b, c)` with `1 ≤ c ≤ b` whose first entries are increasing
with sum `t` and are at least `r`. -/
def allPairs : ℕ → ℕ → ℕ → (List (ℕ × ℕ) → Bool) → Bool
  | 0, t, _, f => !(t == 0) || f []
  | w + 1, t, r, f => (List.range (t + 1)).all fun i =>
      Nat.blt i r || Nat.blt t ((w + 1) * i) || (List.range i).all fun c =>
        allPairs w (t - i) i fun l => f ((i, c + 1) :: l)

theorem allPairs_spec {w : ℕ} : ∀ {t r : ℕ} {f : List (ℕ × ℕ) → Bool}, allPairs w t r f = true →
    ∀ l : List (ℕ × ℕ), l.length = w → (l.map Prod.fst).sum = t →
      l.Pairwise (fun x y => x.1 ≤ y.1) → (∀ x ∈ l, 0 < x.2 ∧ x.2 ≤ x.1 ∧ r ≤ x.1) →
      f l = true := by
  induction w with
  | zero =>
    intro t r f h l h1 h2 _ _
    obtain rfl := List.length_eq_zero_iff.1 h1
    simp only [List.map_nil, List.sum_nil] at h2
    subst h2
    simpa [allPairs] using h
  | succ w ih =>
    intro t r f h l h1 h2 h3 h4
    rcases l with _ | ⟨⟨i, c⟩, l⟩
    · simp at h1
    · rw [List.map_cons, List.sum_cons] at h2
      rw [List.length_cons] at h1
      rw [List.pairwise_cons] at h3
      obtain ⟨hc, hci, hir⟩ := h4 _ List.mem_cons_self
      have h5 : ∀ (l : List ℕ), (∀ x ∈ l, i ≤ x) → l.length * i ≤ l.sum := fun l hl => by
        simpa using List.length_nsmul_le_sum l i hl
      have h6 := h5 (l.map Prod.fst) (by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact h3.1 y hy)
      rw [allPairs, List.all_eq_true] at h
      dsimp only at h2 hc hci hir
      have h7 := h i (List.mem_range.2 (by omega))
      have h8 : ¬ i < r := not_lt.2 hir
      have h9 : ¬ t < (w + 1) * i := by
        rw [add_mul, one_mul, not_lt]
        rw [List.length_map, show l.length = w by omega] at h6
        omega
      simp only [Bool.or_eq_true, Nat.blt_eq, h8, h9, false_or, List.all_eq_true] at h7
      have h10 := ih (h7 (c - 1) (List.mem_range.2 (by omega))) l (by omega) (by omega) h3.2
        fun x hx => ⟨(h4 x (List.mem_cons_of_mem _ hx)).1, (h4 x (List.mem_cons_of_mem _ hx)).2.1,
          h3.1 x hx⟩
      rwa [Nat.sub_add_cancel hc] at h10

/-- The value at `K` of `profilePoly`. -/
def profileN (K a bp cp q u : ℕ) (l : List (ℕ × ℕ)) (D : List ℕ) : ℕ :=
  brN K a * (brN K bp * prodN K (l.map Prod.fst)) +
    K ^ a * (brN K q * (brN K cp * prodN K (l.map Prod.snd))) + K ^ u * prodN K D

theorem eval_profilePoly (K a bp cp q u : ℕ) (l : List (ℕ × ℕ)) (D : List ℕ) :
    (profilePoly a bp cp q u l D).eval (K : ℤ) = profileN K a bp cp q u l D := by
  simp only [profilePoly, profileN, eval_add, eval_mul, eval_prod_br, eval_br, eval_pow, eval_X]
  push_cast
  rfl

/-- The profile is encoded in the table, and its coefficients are small. -/
def found (d m a bp cp q u : ℕ) (l : List (ℕ × ℕ)) (D : List ℕ) : Bool :=
  (table d m).any (fun x => x.1 == profileN 1000 a bp cp q u l D) &&
    Nat.blt (profileN 1 a bp cp q u l D) 1000

/-- The counting inequality for all thresholds below `N`. -/
def leCnt (N : ℕ) (l D : List ℕ) : Bool :=
  (List.range N).all fun k => Nat.ble (cnt k l) (cnt k D)

/-- The total shortage for the thresholds below `N`. -/
def shortage (l D : List ℕ) : ℕ → ℕ
  | 0 => 0
  | N + 1 => shortage l D N + (cnt N l - cnt N D)

/-- All numerical profiles for `d` and `m` are found in the table. -/
def checkAll (d m : ℕ) : Bool :=
  (List.range d).all fun a' => (List.range (d + m)).all fun bp' =>
    Nat.blt (d + m) (a' + 1 + (bp' + 1)) || (List.range (bp' + 1)).all fun cp' =>
      allPairs (m - 2) (d + m - (a' + 1) - (bp' + 1)) 2 fun l =>
        Nat.ble (bp' + 1 + (l.map Prod.fst).sum) (cp' + 1 + (l.map Prod.snd).sum) ||
          if Nat.blt cp' bp' then
            allLists m (d + m - (a' + 1 + (cp' + 1))) 1 fun D =>
              !leCnt (d + m) ((bp' - cp') :: l.map Prod.snd) D ||
              found d m (a' + 1) (bp' + 1) (cp' + 1)
                (bp' + 1 + (l.map Prod.fst).sum - (cp' + 1 + (l.map Prod.snd).sum))
                (a' + 1 + (cp' + 1)) l D
          else
            allLists m (d + m - (bp' + 1)) 1 fun D =>
              !leCnt (d + m) (l.map Prod.fst) D ||
              Nat.blt (a' + 1) (shortage ((bp' + 1 + (l.map Prod.fst).sum -
                (cp' + 1 + (l.map Prod.snd).sum)) :: l.map Prod.snd) D (d + m)) ||
              found d m (a' + 1) (bp' + 1) (cp' + 1)
                (bp' + 1 + (l.map Prod.fst).sum - (cp' + 1 + (l.map Prod.snd).sum))
                (bp' + 1) l D

theorem shortage_eq (l D : List ℕ) (N : ℕ) :
    shortage l D N = ∑ k ∈ range N, (cnt k l - cnt k D) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [shortage, sum_range_succ, ih]

/-- Sorting the lists does not change the profile. -/
theorem Profile.sort {d m a bp cp q u : ℕ} {l l' : List (ℕ × ℕ)} {D D' : List ℕ}
    (h : Profile d m a bp cp q u l D) (hl : l'.Perm l) (hD : D'.Perm D) :
    Profile d m a bp cp q u l' D' ∧
      profilePoly a bp cp q u l' D' = profilePoly a bp cp q u l D := by
  have h1 := hl.map Prod.fst
  have h2 := hl.map Prod.snd
  have hc : ∀ {x y : List ℕ}, x.Perm y → ∀ k, cnt k x = cnt k y := fun h k => h.countP_eq _
  refine ⟨⟨h.a_pos, h.cp_pos, h.cp_le, h.q_pos, fun x hx => h.pairs x (hl.mem_iff.1 hx),
    fun x hx => h.D_pos x (hD.mem_iff.1 hx), by rw [hl.length_eq, h.length_l],
    by rw [hD.length_eq, h.length_D], by rw [h1.sum_eq, h.sum_b], by rw [h2.sum_eq, h.sum_c],
    by rw [hD.sum_eq, h.sum_D], ?_⟩, ?_⟩
  · simp only [hc hD, hc h1, hc (h2.cons _)]
    exact h.core
  · rw [profilePoly, profilePoly, (h1.map br).prod_eq, (h2.map br).prod_eq, (hD.map br).prod_eq]

theorem Profile.found_of_checkAll {d m a bp cp q u : ℕ} {l : List (ℕ × ℕ)} {D : List ℕ}
    (h : Profile d m a bp cp q u l D) (hl : l.Pairwise fun x y => x.1 ≤ y.1)
    (hD : D.Pairwise (· ≤ ·)) (hc : checkAll d m = true) : found d m a bp cp q u l D = true := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  have hlen : ∀ l : List (ℕ × ℕ), (∀ x ∈ l, 0 < x.2) → l.length ≤ (l.map Prod.snd).sum := by
    intro l hl
    simpa using List.length_nsmul_le_sum (l.map Prod.snd) 1 (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact hl y hy)
  have h13 := hlen l fun x hx => (h5 x hx).1
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨bp', rfl⟩ : ∃ b', bp = b' + 1 := ⟨bp - 1, by omega⟩
  obtain ⟨cp', rfl⟩ : ∃ c', cp = c' + 1 := ⟨cp - 1, by omega⟩
  simp only [checkAll, List.all_eq_true, List.mem_range, Bool.or_eq_true, Nat.blt_eq] at hc
  have h14 := ((hc a' (by omega) bp' (by omega)).resolve_left (by omega)) cp' (by omega)
  have h15 := allPairs_spec h14 l (by omega) (by omega) hl h5
  rw [Bool.or_eq_true, Nat.ble_eq] at h15
  have h16 := h15.resolve_left (by omega)
  have hq : bp' + 1 + (l.map Prod.fst).sum - (cp' + 1 + (l.map Prod.snd).sum) = q := by omega
  rw [hq] at h16
  have hle : ∀ x y : List ℕ, (∀ k, cnt k x ≤ cnt k y) → leCnt (d + m) x y = true := by
    intro x y hxy
    simp only [leCnt, List.all_eq_true, Nat.ble_eq]
    exact fun k _ => hxy k
  rcases h12 with ⟨a1, rfl, a3⟩ | ⟨a1, rfl, a3, a4⟩
  · rw [ite_eq_left (by omega)] at h16
    have h17 := allLists_spec h16 D h8 (by omega) hD h6
    rw [show bp' + 1 - (cp' + 1) = bp' - cp' by omega] at a3
    simpa [hle _ _ a3] using h17
  · rw [ite_eq_right (by omega)] at h16
    have h17 := allLists_spec h16 D h8 (by omega) hD h6
    have h18 := a4 (d + m)
    rw [← shortage_eq] at h18
    simpa [hle _ _ a3, not_lt.2 h18] using h17

/-- A profile that is found in a checked table is realized by a pure multicomplex. -/
theorem Profile.isPureOSequence {d m a bp cp q u : ℕ} {l : List (ℕ × ℕ)} {D : List ℕ}
    (h : Profile d m a bp cp q u l D) (hc : checkAll d m = true)
    (ht : (table d m).all (certOK d m) = true) {h' : ℕ → ℤ}
    (hh : ∀ j ≤ d, h' j = (profilePoly a bp cp q u l D).coeff j) : IsPureOSequence d h' := by
  have p1 : (l.insertionSort fun x y => x.1 ≤ y.1).Perm l := List.perm_insertionSort _ _
  have p2 : (D.insertionSort (· ≤ ·)).Perm D := List.perm_insertionSort _ _
  obtain ⟨h1, h2⟩ := h.sort p1 p2
  have : Std.Total fun x y : ℕ × ℕ => x.1 ≤ y.1 := ⟨fun x y => le_total x.1 y.1⟩
  have : IsTrans (ℕ × ℕ) fun x y => x.1 ≤ y.1 := ⟨fun _ _ _ => le_trans⟩
  have h3 := h1.found_of_checkAll (List.pairwise_insertionSort _ _)
    (List.pairwise_insertionSort _ _)
    hc
  rw [found, Bool.and_eq_true, List.any_eq_true, Nat.blt_eq] at h3
  obtain ⟨⟨x, hx, hxv⟩, h4⟩ := h3
  rw [beq_iff_eq] at hxv
  obtain ⟨M, h5, h6, h7⟩ := exists_pure_of_certOK (List.all_eq_true.1 ht x hx)
  refine h5.isPureOSequence fun j hj => ?_
  rw [hh j hj, ← h2]
  refine congrArg (fun r : ℤ[X] => r.coeff j) ?_
  set p := profilePoly a bp cp q u (l.insertionSort fun x y => x.1 ≤ y.1)
    (D.insertionSort (· ≤ ·)) with hp
  have hpn : Nonneg p := by
    rw [hp, profilePoly]
    exact (((nonneg_br _).mul ((nonneg_br _).mul (nonneg_prod_br _))).add ((nonneg_X_pow _).mul
      ((nonneg_br _).mul ((nonneg_br _).mul (nonneg_prod_br _))))).add
      ((nonneg_X_pow _).mul (nonneg_prod_br _))
  refine eq_of_eval_eq (K := 1000) (max p.natDegree (gf M).natDegree) (le_max_left _ _)
    (le_max_right _ _) (fun n => ⟨hpn n, (coeff_le_eval_one hpn n).trans_lt ?_⟩)
    (fun n => ⟨nonneg_gf M n, h7 n⟩) ?_
  · have h8 := eval_profilePoly 1 a bp cp q u (l.insertionSort fun x y => x.1 ≤ y.1)
      (D.insertionSort (· ≤ ·))
    rw [← hp, Nat.cast_one] at h8
    rw [h8]
    exact_mod_cast h4
  · rw [h6, hxv]
    exact eval_profilePoly 1000 a bp cp q u _ _

end PsEarPurity

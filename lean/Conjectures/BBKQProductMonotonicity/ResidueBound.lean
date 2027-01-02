import Conjectures.BBKQProductMonotonicity.Periodic
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-!
# The residues at the nontrivial roots of unity

The local part of Lemma 8.1 of the written proof. For a primitive `d`-th root of unity `ζ`, `d` odd,
let `λ` be the product of `max (1, |1 - ζ^(2 i)|)` over `1 ≤ i ≤ (d - 1) / 2`. Then `λ^2` is the
number `Λ` of the written proof, and the residue `R_ζ` of `P a b` is bounded in terms of `λ`.
-/

namespace BBKQProductMonotonicity

open Finset
open BbkNonnegativeNumerators

/-- `|1 - ζ^n|`, and `1` if `d ∣ n`. -/
noncomputable def chord (ζ : ℂ) (d n : ℕ) : ℝ := if d ∣ n then 1 else ‖1 - ζ ^ n‖

/-- The square root of `Λ = ∏ max (1, |1 - ζ^j|)`, as a product over the even `j < d`. -/
noncomputable def lamRoot (ζ : ℂ) (d : ℕ) : ℝ := ∏ i ∈ Icc 1 (d / 2), max 1 (chord ζ d (2 * i))

section

variable {ζ : ℂ} {d : ℕ}

theorem chord_mod (hζ : IsPrimitiveRoot ζ d) (n : ℕ) : chord ζ d (n % d) = chord ζ d n := by
  have h : ζ ^ (n % d) = ζ ^ n := by
    conv_rhs => rw [← Nat.div_add_mod n d, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  simp only [chord, h, Nat.dvd_mod_iff dvd_rfl]

theorem chord_congr (hζ : IsPrimitiveRoot ζ d) {m n : ℕ} (h : m % d = n % d) :
    chord ζ d m = chord ζ d n := by rw [← chord_mod hζ m, h, chord_mod hζ]

theorem chord_pos (hζ : IsPrimitiveRoot ζ d) (n : ℕ) : 0 < chord ζ d n := by
  rw [chord]
  split_ifs with h
  · exact one_pos
  · rw [norm_pos_iff, sub_ne_zero]
    exact fun h' => h ((hζ.pow_eq_one_iff_dvd n).1 h'.symm)

theorem chord_le_two (hζ : IsPrimitiveRoot ζ d) (hd : d ≠ 0) (n : ℕ) : chord ζ d n ≤ 2 := by
  rw [chord]
  split_ifs
  · norm_num
  · refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_pow, hζ.norm'_eq_one hd]
    norm_num

theorem chord_symm (hζ : IsPrimitiveRoot ζ d) (hd : d ≠ 0) {n : ℕ} (hn : n ≤ d) :
    chord ζ d (d - n) = chord ζ d n := by
  have h1 : d ∣ d - n ↔ d ∣ n := by
    constructor <;> intro h
    · have := Nat.dvd_sub (dvd_refl d) h
      rwa [Nat.sub_sub_self hn] at this
    · exact Nat.dvd_sub (dvd_refl d) h
  rw [chord, chord]
  simp only [h1]
  split_ifs
  · rfl
  · have h2 : ζ ^ (d - n) * ζ ^ n = 1 := by rw [← pow_add, Nat.sub_add_cancel hn, hζ.pow_eq_one]
    have h3 : ‖ζ ^ n‖ = 1 := by rw [norm_pow, hζ.norm'_eq_one hd, one_pow]
    calc ‖1 - ζ ^ (d - n)‖ = ‖1 - ζ ^ (d - n)‖ * ‖ζ ^ n‖ := by rw [h3, mul_one]
      _ = ‖-(1 - ζ ^ n)‖ := by rw [← norm_mul]; congr 1; linear_combination -h2
      _ = _ := norm_neg _

/-- The product of the nonzero `|1 - ζ^r|` over all residues is `d`. -/
theorem prod_chord (hζ : IsPrimitiveRoot ζ d) (hd : d ≠ 0) :
    ∏ r ∈ range d, chord ζ d r = d := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  rw [prod_range_succ']
  have h0 : chord ζ (n + 1) 0 = 1 := by simp [chord]
  have h1 := congrArg norm hζ.prod_one_sub_pow_eq_order
  rw [norm_prod] at h1
  rw [h0, mul_one, Nat.cast_succ]
  have h2 : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
    rw [← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
  rw [← h2, ← h1]
  refine prod_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [chord, ite_eq_right]
  intro h
  have := Nat.le_of_dvd (by omega) h
  omega

theorem injOn_window (hd : Odd d) (A s L : ℕ) (hL : L ≤ d) :
    Set.InjOn (fun j => (A + 2 * j) % d) (Ico s (s + L) : Finset ℕ) := by
  intro i hi j hj h
  rw [mem_coe, mem_Ico] at hi hj
  have h1 : (A + 2 * i) ≡ A + 2 * j [MOD d] := h
  have h2 : 2 * i ≡ 2 * j [MOD d] := Nat.ModEq.add_left_cancel' _ h1
  have h3 : i ≡ j [MOD d] := Nat.ModEq.cancel_left_of_coprime
    (by simpa using hd.coprime_two_right) h2
  rcases le_total i j with h | h
  · have := (Nat.modEq_iff_dvd' h).1 h3
    by_contra hne
    have := Nat.le_of_dvd (by omega) this
    omega
  · have := (Nat.modEq_iff_dvd' h).1 h3.symm
    by_contra hne
    have := Nat.le_of_dvd (by omega) this
    omega

theorem prod_window (hζ : IsPrimitiveRoot ζ d) (hd : Odd d) (A s L : ℕ) (hL : L ≤ d) :
    ∏ j ∈ Ico s (s + L), chord ζ d (A + 2 * j) =
      ∏ r ∈ (Ico s (s + L)).image (fun j => (A + 2 * j) % d), chord ζ d r := by
  rw [prod_image (injOn_window hd A s L hL)]
  exact prod_congr rfl fun j _ => (chord_mod hζ _).symm

theorem image_subset_range (hd : Odd d) (A s L : ℕ) :
    (Ico s (s + L)).image (fun j => (A + 2 * j) % d) ⊆ range d := by
  intro r hr
  obtain ⟨j, _, rfl⟩ := mem_image.1 hr
  exact mem_range.2 (Nat.mod_lt _ hd.pos)

theorem prod_full_window (hζ : IsPrimitiveRoot ζ d) (hd : Odd d) (A s : ℕ) :
    ∏ j ∈ Ico s (s + d), chord ζ d (A + 2 * j) = d := by
  rw [prod_window hζ hd A s d le_rfl, ← prod_chord hζ hd.pos.ne']
  congr 1
  refine eq_of_subset_of_card_le (image_subset_range hd A s d) ?_
  rw [card_image_of_injOn (injOn_window hd A s d le_rfl)]
  simp

theorem prod_windows (hζ : IsPrimitiveRoot ζ d) (hd : Odd d) (A s : ℕ) : ∀ k : ℕ,
    ∏ j ∈ Ico s (s + k * d), chord ζ d (A + 2 * j) = (d : ℝ) ^ k
  | 0 => by simp
  | k + 1 => by
    rw [← prod_Ico_consecutive _ (show s ≤ s + k * d by omega)
      (show s + k * d ≤ s + (k + 1) * d by rw [add_mul]; omega), prod_windows hζ hd A s k,
      show s + (k + 1) * d = s + k * d + d by ring, prod_full_window hζ hd, pow_succ]

/-- `Λ`, as a product over all residues. -/
noncomputable def lamAll (ζ : ℂ) (d : ℕ) : ℝ := ∏ r ∈ range d, max 1 (chord ζ d r)

theorem lamAll_pos : 0 < lamAll ζ d := prod_pos fun _ _ => lt_max_of_lt_left one_pos

theorem lamRoot_pos : 0 < lamRoot ζ d := prod_pos fun _ _ => lt_max_of_lt_left one_pos

theorem prod_subset_le (hζ : IsPrimitiveRoot ζ d) {T S : Finset ℕ} (h : T ⊆ S) :
    ∏ r ∈ T, chord ζ d r ≤ ∏ r ∈ S, max 1 (chord ζ d r) :=
  (prod_le_prod₀ (fun r _ => (chord_pos hζ r).le) fun _ _ => le_max_right _ _).trans
    (prod_le_prod_of_subset_of_one_le₀ h (fun _ _ => zero_le_one.trans (le_max_left _ _))
      fun _ _ _ => le_max_left _ _)

theorem le_mul_prod_subset (hζ : IsPrimitiveRoot ζ d) {T S : Finset ℕ} (h : T ⊆ S) :
    ∏ r ∈ S, chord ζ d r ≤ (∏ r ∈ T, chord ζ d r) * ∏ r ∈ S, max 1 (chord ζ d r) := by
  rw [← prod_sdiff h, mul_comm]
  exact mul_le_mul_of_nonneg_left (prod_subset_le hζ sdiff_subset)
    (prod_nonneg fun r _ => (chord_pos hζ r).le)

theorem window_le (hζ : IsPrimitiveRoot ζ d) (hd : Odd d) (A s L : ℕ) (hL : L ≤ d) :
    ∏ j ∈ Ico s (s + L), chord ζ d (A + 2 * j) ≤ lamAll ζ d := by
  rw [prod_window hζ hd A s L hL]
  exact prod_subset_le hζ (image_subset_range hd A s L)

theorem le_window (hζ : IsPrimitiveRoot ζ d) (hd : Odd d) (A s L : ℕ) (hL : L ≤ d) :
    (d : ℝ) ≤ (∏ j ∈ Ico s (s + L), chord ζ d (A + 2 * j)) * lamAll ζ d := by
  rw [prod_window hζ hd A s L hL, ← prod_chord hζ hd.pos.ne']
  exact le_mul_prod_subset hζ (image_subset_range hd A s L)

/-- A product over all residues splits into the even and the odd numbers below `d`, and these
have the same product. -/
theorem prod_range_eq_sq (hd : Odd d) (f : ℕ → ℝ) (h0 : f 0 = 1)
    (hf : ∀ n ≤ d, f (d - n) = f n) :
    ∏ r ∈ range d, f r = (∏ i ∈ Icc 1 (d / 2), f (2 * i)) ^ 2 ∧
      ∏ i ∈ range (d / 2), f (2 * i + 1) = ∏ i ∈ Icc 1 (d / 2), f (2 * i) := by
  obtain ⟨h, rfl⟩ := hd
  rw [show (2 * h + 1) / 2 = h by omega]
  have h1 : ∏ i ∈ range h, f (2 * i + 1) = ∏ i ∈ Icc 1 h, f (2 * i) := by
    refine prod_bij' (fun i _ => h - i) (fun i _ => h - i) ?_ ?_ ?_ ?_ ?_
    · intro i hi; rw [mem_range] at hi; rw [mem_Icc]; omega
    · intro i hi; rw [mem_Icc] at hi; rw [mem_range]; omega
    · intro i hi; rw [mem_range] at hi; omega
    · intro i hi; rw [mem_Icc] at hi; omega
    · intro i hi
      rw [mem_range] at hi
      rw [← hf (2 * i + 1) (by omega)]
      congr 1
      omega
  have h2 : ∀ h : ℕ, ∏ r ∈ range (2 * h + 1), f r =
      f 0 * ((∏ i ∈ range h, f (2 * i + 1)) * ∏ i ∈ Icc 1 h, f (2 * i)) := by
    intro h
    induction h with
    | zero => simp
    | succ h ih =>
      rw [show 2 * (h + 1) + 1 = 2 * h + 1 + 1 + 1 by ring, prod_range_succ, prod_range_succ, ih,
        prod_range_succ, ← insert_Icc_right_eq_Icc_add_one (by omega), prod_insert (by simp)]
      rw [show 2 * (h + 1) = 2 * h + 1 + 1 by ring]
      ring
  exact ⟨by rw [h2, h0, h1]; ring, h1⟩

theorem lamAll_eq (hζ : IsPrimitiveRoot ζ d) (hd : Odd d) : lamAll ζ d = lamRoot ζ d ^ 2 :=
  (prod_range_eq_sq hd (fun r => max 1 (chord ζ d r)) (by simp [chord]) fun n hn => by
    rw [chord_symm hζ hd.pos.ne' hn]).1

/-- The first factor in the proof of Lemma 8.1, for all `d`. -/
theorem first_factor (hζ : IsPrimitiveRoot ζ d) (hd : Odd d) {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    (∏ j ∈ Ico 1 a, chord ζ d (2 * b + 1 + 2 * j)) * d ≤
      lamRoot ζ d ^ 4 * ∏ j ∈ Icc 1 a, chord ζ d (2 * j + 1) := by
  set k := (a - 1) / d with hk
  set ρ := (a - 1) % d with hρ
  have h1 : a = 1 + k * d + ρ := by
    have := Nat.div_add_mod' (a - 1) d
    rw [← hk, ← hρ] at this
    omega
  have h2 : ρ < d := Nat.mod_lt _ hd.pos
  have e1 : ∏ j ∈ Ico 1 a, chord ζ d (2 * b + 1 + 2 * j) =
      (d : ℝ) ^ k * ∏ j ∈ Ico (1 + k * d) (1 + k * d + ρ), chord ζ d (2 * b + 1 + 2 * j) := by
    rw [h1, ← prod_Ico_consecutive _ (show 1 ≤ 1 + k * d by omega)
      (show 1 + k * d ≤ 1 + k * d + ρ by omega), prod_windows hζ hd]
  have e2 : ∏ j ∈ Icc 1 a, chord ζ d (2 * j + 1) =
      (d : ℝ) ^ k * ∏ j ∈ Ico (1 + k * d) (1 + k * d + (ρ + 1)), chord ζ d (1 + 2 * j) := by
    rw [← Ico_add_one_right_eq_Icc, h1, show 1 + k * d + ρ + 1 = 1 + k * d + (ρ + 1) by ring,
      ← prod_Ico_consecutive _ (show 1 ≤ 1 + k * d by omega)
      (show 1 + k * d ≤ 1 + k * d + (ρ + 1) by omega)]
    simp_rw [add_comm (2 * _) 1]
    rw [prod_windows hζ hd]
  have h3 := window_le hζ hd (2 * b + 1) (1 + k * d) ρ h2.le
  have h4 := le_window hζ hd 1 (1 + k * d) (ρ + 1) h2
  rw [e1, e2, show lamRoot ζ d ^ 4 = lamAll ζ d * lamAll ζ d by rw [lamAll_eq hζ hd]; ring]
  have h5 := lamAll_pos (ζ := ζ) (d := d)
  have h6 : (0 : ℝ) ≤ (d : ℝ) ^ k := by positivity
  have h7 := mul_le_mul h3 h4 (Nat.cast_nonneg d) h5.le
  nlinarith [mul_le_mul_of_nonneg_left h7 h6]

/-- The sharper bound for the first factor if `d > a`. -/
theorem first_factor' (hζ : IsPrimitiveRoot ζ d) (hd : Odd d) {a : ℕ} (ha : 1 ≤ a) (had : a < d)
    (hda : d ≤ 2 * a + 1) (b : ℕ) :
    (∏ j ∈ Ico 1 a, chord ζ d (2 * b + 1 + 2 * j)) * d ≤
      2 * lamRoot ζ d ^ 3 * ∏ j ∈ Icc 1 a, chord ζ d (2 * j + 1) := by
  have h1 : ∏ j ∈ Ico 1 a, chord ζ d (2 * b + 1 + 2 * j) ≤ lamRoot ζ d ^ 2 := by
    have := window_le hζ hd (2 * b + 1) 1 (a - 1) (by omega)
    rwa [lamAll_eq hζ hd, show 1 + (a - 1) = a by omega] at this
  obtain ⟨hsq, hodd⟩ := prod_range_eq_sq hd (chord ζ d) (by simp [chord])
    fun n hn => chord_symm hζ hd.pos.ne' hn
  rw [prod_chord hζ hd.pos.ne'] at hsq
  have h2 := hd.pos
  obtain ⟨h, rfl⟩ := id hd
  rw [show (2 * h + 1) / 2 = h by omega] at hsq hodd
  set E := ∏ i ∈ Icc 1 h, chord ζ (2 * h + 1) (2 * i) with hE
  have hE0 : 0 < E := prod_pos fun _ _ => chord_pos hζ _
  have hl : lamRoot ζ (2 * h + 1) = ∏ i ∈ Icc 1 h, max 1 (chord ζ (2 * h + 1) (2 * i)) := by
    rw [lamRoot, show (2 * h + 1) / 2 = h by omega]
  set l := lamRoot ζ (2 * h + 1) with hldef
  have hl0 : 0 < l := lamRoot_pos
  -- the odd exponents below `d`
  have e1 : E = chord ζ (2 * h + 1) 1 * ∏ j ∈ Ico 1 h, chord ζ (2 * h + 1) (2 * j + 1) := by
    rcases Nat.eq_zero_or_pos h with rfl | hh
    · rw [← hodd]
      simp [chord]
    · rw [← hodd, range_eq_Ico, prod_eq_prod_Ico_succ_bot hh]
  -- the exponents above `d`
  have e2 : ∏ j ∈ Ico (h + 1) (a + 1), chord ζ (2 * h + 1) (2 * j + 1) =
      ∏ i ∈ Icc 1 (a - h), chord ζ (2 * h + 1) (2 * i) := by
    rw [← Ico_add_one_right_eq_Icc, show h + 1 = 1 + h by ring,
      show a + 1 = a - h + 1 + h by omega, ← prod_Ico_add']
    refine prod_congr rfl fun i _ => chord_congr hζ ?_
    rw [show 2 * (i + h) + 1 = 2 * i + (2 * h + 1) by ring, Nat.add_mod_right]
  have h3 : E ≤ (∏ i ∈ Icc 1 (a - h), chord ζ (2 * h + 1) (2 * i)) * l := by
    have h4 := prod_sdiff (f := fun i => chord ζ (2 * h + 1) (2 * i))
      (show Icc 1 (a - h) ⊆ Icc 1 h from Icc_subset_Icc_right (by omega))
    rw [hE, ← h4, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun r _ => (chord_pos hζ _).le)
    rw [hl]
    exact (prod_le_prod₀ (fun r _ => (chord_pos hζ _).le) fun _ _ => le_max_right _ _).trans
      (prod_le_prod_of_subset_of_one_le₀ sdiff_subset
        (fun _ _ => zero_le_one.trans (le_max_left _ _)) fun _ _ _ => le_max_left _ _)
  have e3 : ∏ j ∈ Icc 1 a, chord ζ (2 * h + 1) (2 * j + 1) =
      (∏ j ∈ Ico 1 h, chord ζ (2 * h + 1) (2 * j + 1)) *
        ∏ i ∈ Icc 1 (a - h), chord ζ (2 * h + 1) (2 * i) := by
    rw [← e2, ← Ico_add_one_right_eq_Icc]
    rcases Nat.eq_zero_or_pos h with rfl | hh
    · simp
    · rw [← prod_Ico_consecutive _ hh (show h ≤ a + 1 by omega),
        prod_eq_prod_Ico_succ_bot (show h < a + 1 by omega)]
      congr 1
      rw [chord, ite_eq_left dvd_rfl, one_mul]
  rw [e3]
  set O := ∏ j ∈ Ico 1 h, chord ζ (2 * h + 1) (2 * j + 1)
  set T := ∏ i ∈ Icc 1 (a - h), chord ζ (2 * h + 1) (2 * i)
  have hO : 0 < O := prod_pos fun _ _ => chord_pos hζ _
  have hT : 0 < T := prod_pos fun _ _ => chord_pos hζ _
  have h5 : E ≤ 2 * O := by
    rw [e1]
    exact mul_le_mul_of_nonneg_right (chord_le_two hζ hd.pos.ne' 1) hO.le
  have h6 : E * E ≤ 2 * O * (T * l) := mul_le_mul h5 h3 hE0.le (by positivity)
  rw [hsq]
  calc _ ≤ l ^ 2 * E ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ l ^ 2 * (2 * O * (T * l)) := by rw [pow_two E]; gcongr
    _ = _ := by ring

end

/-- The product of the multiples of `d` among the denominator exponents. -/
def multX (a d : ℕ) : ℕ := ∏ j ∈ (Icc 1 a).filter fun j => d ∣ 2 * j + 1, (2 * j + 1)

theorem norm_prod_factorAt {ι : Type*} {ζ : ℂ} {d : ℕ} (hζ : IsPrimitiveRoot ζ d) (S : Finset ι)
    (f : ι → ℕ) : ‖∏ j ∈ S, factorAt ζ (f j)‖ =
      (∏ j ∈ S, chord ζ d (f j)) * ∏ j ∈ S, if d ∣ f j then (f j : ℝ) else 1 := by
  rw [norm_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [factorAt, chord, ← hζ.eq_orderOf]
  split_ifs
  · rw [one_mul, Complex.norm_natCast]
  · rw [mul_one]

/-- The bound for the second factor: a residue in terms of the values at `b0 ≤ b`. -/
theorem norm_residue_le {a b0 b d : ℕ} (hab : b0 ≤ b) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ d)
    {F : ℝ} (hF0 : 0 ≤ F)
    (hF : (∏ j ∈ Ico 1 a, chord ζ d (2 * b + 1 + 2 * j)) * d ≤
      F * ∏ j ∈ Icc 1 a, chord ζ d (2 * j + 1)) (hd : 0 < d) :
    ‖residue a b ζ‖ ≤ cQ a b * (F / d * (2 * b0 + 2 * a) ^ (countX a d - 1) / (cQ a b0 * multX a d)) := by
  have hc := cQ_pos a b
  have hc0 := cQ_pos a b0
  have hX : 0 < multX a d := prod_pos fun _ _ => by omega
  have hc' : (0 : ℝ) < cQ a b := by exact_mod_cast hc
  have hc0' : (0 : ℝ) < cQ a b0 := by exact_mod_cast hc0
  have hX' : (0 : ℝ) < multX a d := by exact_mod_cast hX
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [residue, ← hζ.eq_orderOf]
  split_ifs with hcount
  swap
  · rw [norm_zero]; positivity
  rw [norm_div, norm_prod_factorAt hζ, norm_prod_factorAt hζ, hcount, Nat.add_sub_cancel]
  set D := ∏ j ∈ Icc 1 a, chord ζ d (2 * j + 1)
  have hD : 0 < D := prod_pos fun _ _ => chord_pos hζ _
  have e1 : (∏ j ∈ Icc 1 a, if d ∣ 2 * j + 1 then ((2 * j + 1 : ℕ) : ℝ) else 1) = multX a d := by
    rw [← prod_filter, multX, Nat.cast_prod]
  rw [e1]
  set n := countM a b d with hn
  set A := ∏ j ∈ Ico 1 a, if d ∣ 2 * b + 1 + 2 * j then ((2 * b + 1 + 2 * j : ℕ) : ℝ) else 1
  have hA : 0 ≤ A := prod_nonneg fun _ _ => by split_ifs <;> positivity
  have e2 : A * ∏ j ∈ Ico 1 a, ((2 * b0 + 1 + 2 * j : ℕ) : ℝ) ≤
      (2 * b0 + 2 * a) ^ n * ∏ j ∈ Ico 1 a, ((2 * b + 1 + 2 * j : ℕ) : ℝ) := by
    have : (2 * b0 + 2 * a : ℝ) ^ n = ∏ j ∈ Ico 1 a, if d ∣ 2 * b + 1 + 2 * j then (2 * b0 + 2 * a : ℝ) else 1 := by
      rw [← prod_filter, prod_const, hn, countM]
    rw [this, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun j _ => by split_ifs <;> positivity) fun j hj => ?_
    rw [mem_Ico] at hj
    have h1 : ((2 * b0 + 1 + 2 * j : ℕ) : ℝ) ≤ 2 * b0 + 2 * a := by
      exact_mod_cast (show 2 * b0 + 1 + 2 * j ≤ 2 * b0 + 2 * a by omega)
    have h2 : ((2 * b0 + 1 + 2 * j : ℕ) : ℝ) ≤ ((2 * b + 1 + 2 * j : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * b0 + 1 + 2 * j ≤ 2 * b + 1 + 2 * j by omega)
    split_ifs
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    · rw [one_mul, one_mul]; exact h2
  have e3 : A * cQ a b0 ≤ (2 * b0 + 2 * a) ^ n * cQ a b := by
    have h0 : (0 : ℝ) < ∏ j ∈ Icc 1 a, ((2 * j + 1 : ℕ) : ℝ) := prod_pos fun _ _ => by positivity
    rw [cQ, cQ]
    push_cast at e2 h0 ⊢
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right e2 h0.le
  rw [div_le_iff₀ (by positivity)]
  set N := ∏ j ∈ Ico 1 a, chord ζ d (2 * b + 1 + 2 * j)
  have hN : 0 ≤ N := prod_nonneg fun _ _ => (chord_pos hζ _).le
  have e4 : N ≤ F / d * D := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd']
    exact hF
  have e5 : A ≤ (2 * b0 + 2 * a) ^ n * cQ a b / cQ a b0 := by rwa [le_div_iff₀ hc0']
  calc N * A ≤ (F / d * D) * ((2 * b0 + 2 * a) ^ n * cQ a b / cQ a b0) :=
        mul_le_mul e4 e5 hA (by positivity)
    _ = _ := by field_simp

end BBKQProductMonotonicity

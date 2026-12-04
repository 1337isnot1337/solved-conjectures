import Conjectures.FuTangHanZengGamma.Words
import Conjectures.FuTangHanZengGamma.Ballot

/-!
# Groups of encodings and their invariants

For a good pair of words `x` (the encoding of a 123-avoiding derangement) we define

* the cut-off `rr x`, the largest `i ≤ n/2` with `Φ(i) ≤ 0` and `Ψ(n-i) ≤ 0`;
* the central word `central x r`, the letter counts `sv x j` for `r ≤ j < n - r`;
* the key `key x = (r, central word, H_r + J_r)`.

We prove the invariants of a group (all `x` with the same key): `K = H_r + J_r` is at least
the number `M` of mixed central letters (`K_cases`, `card_mixed_le`), `Φ` and `Ψ` are determined by
the key on `[r, n - r]` (`Phi_agree`), the active indices lie in the central window
(`mem_act_iff`) and all of them use the same colour (`act_uniform`). We also relate the left and
right parts of the words to ballot paths (`height_lam`, `nonneg_lam_iff`, …).
-/

namespace FtzGamma

open Finset

variable {n : ℕ}

/-! ### General identities -/

section general

variable (x : Word n)

lemma Phi_eq_add_sum {i i' : ℕ} (h : i ≤ i') :
    Phi x i' = Phi x i + ∑ j ∈ Ico i i', (sv x j : ℤ) := by
  induction i', h using Nat.le_induction with
  | base => simp
  | succ i' hi ih => rw [Phi_succ, ih, sum_Ico_succ_top hi]; ring

lemma Psi_eq_sub_sum {i i' : ℕ} (h : i ≤ i') :
    Psi x i' = Psi x i - ∑ j ∈ Ico i i', (2 - (sv x j : ℤ)) := by
  induction i', h using Nat.le_induction with
  | base => simp
  | succ i' hi ih => rw [Psi_succ, ih, sum_Ico_succ_top hi]; ring

lemma bit_eq_zero_or_one (p : Fin n → Bool) (j : ℕ) : bit p j = 0 ∨ bit p j = 1 := by
  have := bit_le_one p j; omega

lemma sv_eq_two_iff (j : ℕ) : sv x j = 2 ↔ bit x.1 j = 1 ∧ bit x.2 j = 1 := by
  have := bit_le_one x.1 j; have := bit_le_one x.2 j; unfold sv; omega

lemma sv_eq_zero_iff (j : ℕ) : sv x j = 0 ↔ bit x.1 j = 0 ∧ bit x.2 j = 0 := by
  unfold sv; omega

lemma cnt_last {a b : ℕ} (h : a < b) : cnt x.2 a b = bit x.2 a + cnt x.2 (a + 1) b :=
  sum_eq_sum_Ico_succ_bot h _

lemma Hh_zero : Hh x 0 = 0 := by simp [Hh]

lemma Jh_zero : Jh x 0 = 0 := by simp [Jh]

lemma Hh_succ {i : ℕ} (hi : i < n) : Hh x (i + 1) = Hh x i + bit x.1 i - bit x.2 (n - 1 - i) := by
  have h1 := cnt_succ x.1 (Nat.zero_le i)
  have h2 := cnt_last x (show n - (i + 1) < n by omega)
  rw [show n - (i + 1) + 1 = n - i by omega, show n - (i + 1) = n - 1 - i by omega] at h2
  unfold Hh
  rw [h1, show n - (i + 1) = n - 1 - i by omega, h2]
  push_cast; ring

lemma Jh_succ {i : ℕ} (hi : i < n) : Jh x (i + 1) = Jh x i + bit x.2 i - bit x.1 (n - 1 - i) := by
  have h1 := cnt_succ x.2 (Nat.zero_le i)
  have h2 := cnt_last (x.2, x.1) (show n - (i + 1) < n by omega)
  rw [show n - (i + 1) + 1 = n - i by omega, show n - (i + 1) = n - 1 - i by omega] at h2
  simp only at h2
  unfold Jh
  rw [h1, show n - (i + 1) = n - 1 - i by omega, h2]
  push_cast; ring

lemma dyckAt_iff_Hh {i : ℕ} (hi : i < n) : DyckAt x i ↔ (bit x.2 (n - 1 - i) : ℤ) ≤ Hh x i := by
  have h2 := cnt_last x (show n - (i + 1) < n by omega)
  rw [show n - (i + 1) + 1 = n - i by omega, show n - (i + 1) = n - 1 - i by omega] at h2
  unfold DyckAt Hh
  rw [show n - (i + 1) = n - 1 - i by omega, h2]
  omega

lemma dyckAt'_iff_Jh {i : ℕ} (hi : i < n) : DyckAt' x i ↔ (bit x.1 (n - 1 - i) : ℤ) ≤ Jh x i := by
  have h2 := cnt_last (x.2, x.1) (show n - (i + 1) < n by omega)
  rw [show n - (i + 1) + 1 = n - i by omega, show n - (i + 1) = n - 1 - i by omega] at h2
  simp only at h2
  unfold DyckAt' Jh
  rw [show n - (i + 1) = n - 1 - i by omega, h2]
  omega

lemma dyckAt'_of_dyck (hb : Balanced x) (hd : Dyck x) {i : ℕ} (hi : i < n) : DyckAt' x i := by
  have := (dyckAt_iff_dyckAt' x hb (show n - 1 - i < n by omega)).mp (hd _ (by omega))
  rwa [show n - 1 - (n - 1 - i) = i by omega] at this

lemma Hh_nonneg (hd : Dyck x) {i : ℕ} (hi : i < n) : 0 ≤ Hh x i := by
  have := (dyckAt_iff_Hh x hi).mp (hd i hi)
  have : (0 : ℤ) ≤ bit x.2 (n - 1 - i) := by positivity
  linarith

lemma Jh_nonneg (hb : Balanced x) (hd : Dyck x) {i : ℕ} (hi : i < n) : 0 ≤ Jh x i := by
  have := (dyckAt'_iff_Jh x hi).mp (dyckAt'_of_dyck x hb hd hi)
  have : (0 : ℤ) ≤ bit x.1 (n - 1 - i) := by positivity
  linarith

/-- Splitting the letter counts at `r` and `n - r`. -/
lemma cnt_diff_eq {r : ℕ} (hr : 2 * r ≤ n) :
    (cnt x.1 0 n : ℤ) - cnt x.2 0 n
      = Hh x r - Jh x r + ∑ j ∈ Ico r (n - r), ((bit x.1 j : ℤ) - bit x.2 j) := by
  rw [sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum]
  change _ = _ + ((cnt x.1 r (n - r) : ℤ) - cnt x.2 r (n - r))
  have a1 := cnt_add x.1 (Nat.zero_le r) (show r ≤ n - r by omega)
  have a2 := cnt_add x.1 (Nat.zero_le (n - r)) (Nat.sub_le n r)
  have b1 := cnt_add x.2 (Nat.zero_le r) (show r ≤ n - r by omega)
  have b2 := cnt_add x.2 (Nat.zero_le (n - r)) (Nat.sub_le n r)
  unfold Hh Jh
  omega

lemma sum_bit_sub_eq (I : Finset ℕ) :
    ∑ j ∈ I, ((bit x.1 j : ℤ) - bit x.2 j)
      = 2 * ((I.filter fun j => sv x j = 1 ∧ bit x.1 j = 1).card : ℤ)
        - (I.filter fun j => sv x j = 1).card := by
  rw [card_filter, card_filter]
  push_cast
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  have := bit_le_one x.1 j
  have := bit_le_one x.2 j
  unfold sv
  split_ifs <;> omega

lemma card_mixed_le (I : Finset ℕ) :
    ((I.filter fun j => sv x j = 1).card : ℤ) ≤ ∑ j ∈ I, (sv x j : ℤ) ∧
    ((I.filter fun j => sv x j = 1).card : ℤ) ≤ ∑ j ∈ I, (2 - (sv x j : ℤ)) := by
  rw [card_filter]
  push_cast
  constructor <;> refine sum_le_sum fun j _ => ?_ <;> have := sv_le_two x j <;> split_ifs <;> omega

end general

/-! ### The cut-off -/

/-- The cut-off: the largest `i ≤ n/2` with `Φ(i) ≤ 0` and `Ψ(n-i) ≤ 0`. -/
def rr (x : Word n) : ℕ := Nat.findGreatest (fun i => Phi x i ≤ 0 ∧ Psi x (n - i) ≤ 0) (n / 2)

lemma rr_le (x : Word n) : rr x ≤ n / 2 := Nat.findGreatest_le _

lemma two_rr_le (x : Word n) : 2 * rr x ≤ n := by have := rr_le x; omega

lemma cut_rr {x : Word n} (hb : Balanced x) : Phi x (rr x) ≤ 0 ∧ Psi x (n - rr x) ≤ 0 :=
  Nat.findGreatest_spec (P := fun i => Phi x i ≤ 0 ∧ Psi x (n - i) ≤ 0) (Nat.zero_le _) (by
    refine ⟨by rw [Phi_zero]; omega, ?_⟩
    rw [Nat.sub_zero, Psi_n x hb]; have := kA_le x; omega)

lemma not_cut {x : Word n} {i : ℕ} (h1 : rr x < i) (h2 : i ≤ n / 2) :
    ¬(Phi x i ≤ 0 ∧ Psi x (n - i) ≤ 0) :=
  Nat.findGreatest_is_greatest h1 h2

lemma rr_eq_iff {x : Word n} {r : ℕ} (hr : r ≤ n / 2) (hc : Phi x r ≤ 0 ∧ Psi x (n - r) ≤ 0)
    (hg : ∀ i, r < i → i ≤ n / 2 → ¬(Phi x i ≤ 0 ∧ Psi x (n - i) ≤ 0)) : rr x = r :=
  Nat.findGreatest_eq_iff.mpr ⟨hr, fun _ => hc, fun i h1 h2 => hg i h1 h2⟩

/-! ### `K = H_r + J_r` -/

section K

variable (x : Word n)

lemma Kr_eq_Phi (hb : Balanced x) {r : ℕ} (hr : 2 * r ≤ n) :
    Hh x r + Jh x r = 2 * Phi x r + ∑ j ∈ Ico r (n - r), (sv x j : ℤ) := by
  rw [← Phi_add_Phi x hb r, Phi_eq_add_sum x (show r ≤ n - r by omega)]; ring

lemma Kr_eq_Psi (hb : Balanced x) {r : ℕ} (hr : 2 * r ≤ n) :
    Hh x r + Jh x r = 2 * Psi x (n - r) + ∑ j ∈ Ico r (n - r), (2 - (sv x j : ℤ)) := by
  rw [← Psi_add_Psi x hb (show r ≤ n by omega), Psi_eq_sub_sum x (show r ≤ n - r by omega)]; ring

lemma Kr_nonneg (hb : Balanced x) (hd : Dyck x) {r : ℕ} (hr : 2 * r ≤ n) :
    0 ≤ Hh x r + Jh x r := by
  by_cases h : r < n
  · have := Hh_nonneg x hd h; have := Jh_nonneg x hb hd h; linarith
  · obtain rfl : r = 0 := by omega
    simp [Hh_zero, Jh_zero]

lemma mem_goodWords {x : Word n} : x ∈ goodWords n ↔ Balanced x ∧ Dyck x ∧ NoFix x := by
  classical
  simp [goodWords]

/-- The four inequalities at the boundary of the central window. -/
lemma bounds {x : Word n} (hx : x ∈ goodWords n) :
    Phi x (rr x) ≤ 0 ∧ 0 ≤ Psi x (rr x) ∧ 0 ≤ Phi x (n - rr x) ∧ Psi x (n - rr x) ≤ 0 := by
  obtain ⟨hb, hd, -⟩ := mem_goodWords.mp hx
  have hr := two_rr_le x
  obtain ⟨c1, c2⟩ := cut_rr hb
  have h0 := Kr_nonneg x hb hd hr
  have e1 := Phi_add_Phi x hb (rr x)
  have e2 := Psi_add_Psi x hb (show rr x ≤ n by omega)
  refine ⟨c1, by linarith, by linarith, c2⟩

/-- `K` equals the number of letters A or the number of letters B in the central window. -/
theorem K_cases {x : Word n} (hx : x ∈ goodWords n) :
    Hh x (rr x) + Jh x (rr x) = ∑ j ∈ Ico (rr x) (n - rr x), (sv x j : ℤ) ∨
    Hh x (rr x) + Jh x (rr x) = ∑ j ∈ Ico (rr x) (n - rr x), (2 - (sv x j : ℤ)) := by
  obtain ⟨hb, hd, hf⟩ := mem_goodWords.mp hx
  have hr := two_rr_le x
  have hle := rr_le x
  have e1 := Kr_eq_Phi x hb hr
  have e2 := Kr_eq_Psi x hb hr
  have h0 := Kr_nonneg x hb hd hr
  obtain ⟨c1, c2⟩ := cut_rr hb
  have hnc : ∀ i, rr x < i → i ≤ n / 2 → ¬(Phi x i ≤ 0 ∧ Psi x (n - i) ≤ 0) :=
    fun i h1 h2 => not_cut h1 h2
  generalize rr x = r at *
  rcases Nat.lt_or_ge r (n / 2) with hlt | hge
  · rcases not_and_or.mp (hnc (r + 1) (by omega) (by omega)) with h | h
    · left
      have s1 := Phi_succ x r
      have s2 := sv_le_two x r
      have nf := (hf r (by omega)).1
      have nf' : ¬(sv x r = 2 ∧ Phi x r = -1) := fun ⟨a, b⟩ =>
        nf ⟨((sv_eq_two_iff x r).mp a).1, ((sv_eq_two_iff x r).mp a).2, b⟩
      have : Phi x r = 0 := by omega
      linarith
    · right
      have s1 : Psi x (n - r) = Psi x (n - (r + 1)) + sv x (n - (r + 1)) - 2 := by
        rw [show n - r = n - (r + 1) + 1 by omega]; exact Psi_succ x _
      have s2 := sv_le_two x (n - (r + 1))
      have nf := (hf (n - (r + 1)) (by omega)).2
      have nf' : ¬(sv x (n - (r + 1)) = 0 ∧ Psi x (n - (r + 1)) = 1) := fun ⟨a, b⟩ =>
        nf ⟨((sv_eq_zero_iff x _).mp a).1, ((sv_eq_zero_iff x _).mp a).2, b⟩
      have : Psi x (n - r) = 0 := by omega
      linarith
  · rcases Nat.lt_or_ge (n - r) (r + 1) with h1 | h1
    · left
      rw [show n - r = r by omega, Ico_self, sum_empty] at e1 ⊢
      omega
    · have hnr : n - r = r + 1 := by omega
      rw [hnr] at e1 e2 c2 ⊢
      simp only [Nat.Ico_succ_singleton, sum_singleton] at e1 e2 ⊢
      have := sv_le_two x r
      omega

end K

/-! ### Keys -/

/-- The central word of `x` at the cut-off `r`. -/
def central (x : Word n) (r : ℕ) : ℕ → ℕ := fun l => if l < n - 2 * r then sv x (r + l) else 0

/-- The key of `x`: cut-off, central word and `K = H_r + J_r`. -/
def key (x : Word n) : ℕ × (ℕ → ℕ) × ℤ := (rr x, central x (rr x), Hh x (rr x) + Jh x (rr x))

/-- The mixed central indices of a key. -/
def mixedSet (n r : ℕ) (D : ℕ → ℕ) : Finset ℕ := (Ico r (n - r)).filter fun j => D (j - r) = 1

lemma central_sub {x : Word n} {r j : ℕ} (h1 : r ≤ j) (h2 : j < n - r) :
    central x r (j - r) = sv x j := by
  unfold central; rw [ite_eq_left (by omega), show r + (j - r) = j by omega]

lemma central_le_two (x : Word n) (r l : ℕ) : central x r l ≤ 2 := by
  unfold central; split_ifs
  · exact sv_le_two x _
  · omega

lemma filter_mixed {x : Word n} {r : ℕ} {D : ℕ → ℕ} (hD : central x r = D) :
    (Ico r (n - r)).filter (fun j => sv x j = 1) = mixedSet n r D := by
  unfold mixedSet
  refine filter_congr fun j hj => ?_
  rw [mem_Ico] at hj
  rw [← hD, central_sub hj.1 hj.2]

lemma filter_mixed' {x : Word n} {r : ℕ} {D : ℕ → ℕ} (hD : central x r = D) :
    (Ico r (n - r)).filter (fun j => sv x j = 1 ∧ bit x.1 j = 1)
      = (mixedSet n r D).filter fun j => bit x.1 j = 1 := by
  rw [← filter_mixed hD, filter_filter]

/-! ### Agreement inside a group -/

lemma Phi_agree {x y : Word n} (hx : Balanced x) (hy : Balanced y) {r : ℕ} (hr : 2 * r ≤ n)
    (hK : Hh x r + Jh x r = Hh y r + Jh y r) (hs : ∀ j, r ≤ j → j < n - r → sv x j = sv y j)
    {i : ℕ} (hi1 : r ≤ i) (hi2 : i ≤ n - r) : Phi x i = Phi y i := by
  have hσ : ∑ j ∈ Ico r (n - r), (sv x j : ℤ) = ∑ j ∈ Ico r (n - r), (sv y j : ℤ) :=
    sum_congr rfl fun j hj => by rw [mem_Ico] at hj; rw [hs j hj.1 hj.2]
  have e1 := Kr_eq_Phi x hx hr
  have e2 := Kr_eq_Phi y hy hr
  have hr' : Phi x r = Phi y r := by linarith
  rw [Phi_eq_add_sum x hi1, Phi_eq_add_sum y hi1, hr']
  congr 1
  exact sum_congr rfl fun j hj => by rw [mem_Ico] at hj; rw [hs j hj.1 (by omega)]

lemma Psi_agree {x y : Word n} (hx : Balanced x) (hy : Balanced y) {r : ℕ} (hr : 2 * r ≤ n)
    (hK : Hh x r + Jh x r = Hh y r + Jh y r) (hs : ∀ j, r ≤ j → j < n - r → sv x j = sv y j)
    {i : ℕ} (hi1 : r ≤ i) (hi2 : i ≤ n - r) : Psi x i = Psi y i := by
  unfold Psi; rw [Phi_agree hx hy hr hK hs hi1 hi2]

/-! ### Active indices -/

lemma mem_act_iff {x : Word n} {r : ℕ} (_hr : 2 * r ≤ n) (h1 : Phi x r ≤ 0) (h2 : 0 ≤ Psi x r)
    (h3 : 0 ≤ Phi x (n - r)) (h4 : Psi x (n - r) ≤ 0) (j : ℕ) :
    j ∈ act x ↔ (r ≤ j ∧ j < n - r) ∧ sv x j = 1 ∧ ¬(Phi x (j + 1) ≤ 0 ↔ 0 ≤ Psi x (j + 1)) := by
  classical
  simp only [act, mem_filter, mem_range]
  constructor
  · rintro ⟨hjn, hs, hne⟩
    refine ⟨⟨?_, ?_⟩, hs, hne⟩
    · by_contra hc
      apply hne
      have := Phi_mono x (show j + 1 ≤ r by omega)
      have := Psi_anti x (show j + 1 ≤ r by omega)
      constructor <;> intro <;> linarith
    · by_contra hc
      apply hne
      have := Phi_mono x (show n - r ≤ j by omega)
      have := Psi_anti x (show n - r ≤ j by omega)
      have e1 := Phi_succ x j
      have e2 := Psi_succ x j
      rw [hs] at e1 e2
      push_cast at e1 e2
      constructor <;> intro <;> linarith
  · rintro ⟨⟨_, hj⟩, hs, hne⟩
    exact ⟨by omega, hs, hne⟩

lemma act_uniform {x : Word n} {j j' : ℕ} (hj : j ∈ act x) (hj' : j' ∈ act x) :
    (Phi x (j + 1) ≤ 0 ↔ Phi x (j' + 1) ≤ 0) := by
  classical
  simp only [act, mem_filter] at hj hj'
  obtain ⟨-, -, h⟩ := hj
  obtain ⟨-, -, h'⟩ := hj'
  rcases le_total j j' with hle | hle
  · have a := Phi_mono x (show j + 1 ≤ j' + 1 by omega)
    have b := Psi_anti x (show j + 1 ≤ j' + 1 by omega)
    have hP : Phi x (j' + 1) ≤ 0 → Phi x (j + 1) ≤ 0 := fun h => a.trans h
    have hQ : 0 ≤ Psi x (j' + 1) → 0 ≤ Psi x (j + 1) := fun h => h.trans b
    tauto
  · have a := Phi_mono x (show j' + 1 ≤ j + 1 by omega)
    have b := Psi_anti x (show j' + 1 ≤ j + 1 by omega)
    have hP : Phi x (j + 1) ≤ 0 → Phi x (j' + 1) ≤ 0 := fun h => a.trans h
    have hQ : 0 ≤ Psi x (j + 1) → 0 ≤ Psi x (j' + 1) := fun h => h.trans b
    tauto

/-! ### Ballot paths read on the words -/

/-- Letter `j` of a binary word as a boolean, `false` outside the word. -/
def bget (p : Fin n → Bool) (j : ℕ) : Bool := decide (bit p j = 1)

lemma toNat_bget (p : Fin n → Bool) (j : ℕ) : (bget p j).toNat = bit p j := by
  unfold bget; rcases bit_eq_zero_or_one p j with h | h <;> simp [h]

/-- The left path: letter `l` is `(w_{n-1-l}, p_l)`. -/
def lam (x : Word n) (r : ℕ) : Fin r → Step := fun l => (bget x.2 (n - 1 - l), bget x.1 l)

/-- The right path: letter `l` is `(p_{n-1-l}, w_l)`. -/
def rho (x : Word n) (r : ℕ) : Fin r → Step := fun l => (bget x.1 (n - 1 - l), bget x.2 l)

lemma stepAt_lam (x : Word n) {r l : ℕ} (hl : l < r) :
    stepAt (lam x r) l = (bget x.2 (n - 1 - l), bget x.1 l) := by
  simp [stepAt, hl, lam]

lemma stepAt_rho (x : Word n) {r l : ℕ} (hl : l < r) :
    stepAt (rho x r) l = (bget x.1 (n - 1 - l), bget x.2 l) := by
  simp [stepAt, hl, rho]

lemma height_lam (x : Word n) {r i : ℕ} (hr : r ≤ n) (hi : i ≤ r) :
    height (lam x r) i = Hh x i := by
  induction i with
  | zero => simp [height, Hh_zero]
  | succ i ih =>
    rw [height_succ, ih (by omega), stepAt_lam x (by omega), Hh_succ x (by omega)]
    simp only [toNat_bget]

lemma height_rho (x : Word n) {r i : ℕ} (hr : r ≤ n) (hi : i ≤ r) :
    height (rho x r) i = Jh x i := by
  induction i with
  | zero => simp [height, Jh_zero]
  | succ i ih =>
    rw [height_succ, ih (by omega), stepAt_rho x (by omega), Jh_succ x (by omega)]
    simp only [toNat_bget]

lemma nonneg_lam_iff (x : Word n) {r : ℕ} (hr : r ≤ n) :
    Nonneg (lam x r) ↔ ∀ i < r, DyckAt x i := by
  unfold Nonneg
  refine forall₂_congr fun i hi => ?_
  rw [stepAt_lam x hi, height_lam x hr hi.le, dyckAt_iff_Hh x (by omega)]
  simp only [toNat_bget]

lemma nonneg_rho_iff (x : Word n) {r : ℕ} (hr : r ≤ n) :
    Nonneg (rho x r) ↔ ∀ i < r, DyckAt' x i := by
  unfold Nonneg
  refine forall₂_congr fun i hi => ?_
  rw [stepAt_rho x hi, height_rho x hr hi.le, dyckAt'_iff_Jh x (by omega)]
  simp only [toNat_bget]

end FtzGamma

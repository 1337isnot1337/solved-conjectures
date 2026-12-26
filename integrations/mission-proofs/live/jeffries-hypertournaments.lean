import Mathlib
import Definitions.Def_Prove2MePolynomialHypertournaments

open Prove2MePolynomialHypertournaments

-- ==== BEGIN JeffriesHypertournaments ====

/-!
# Jeffries's hypertournament conjecture: realizing all group rankings by dice

Formalizes the written result in `results/jeffries-hypertournaments/` (Jeffries, Conjecture 6.27,
for every group size `r`). A die is a map `Fin F → ℕ` of face labels; `wins lab S i` counts the
tuples of faces of the players of `S` in which `i` rolls strictly highest.

Main statements:

* `JeffriesHypertournaments.core_exact`: for any finite field setup, the layered construction
  (balanced Prouhet blocks of a min-wise independent polynomial family, plus signed switches at
  Thue--Morse dilations) has the exact scores `wins S i * |S| = F^|S| + |S| (#below - #above)`.
* `JeffriesHypertournaments.exists_dice_exact`: with `F = g r * n!` faces and labels
  `n a + 1 .. n a + n` on layer `a`, the exact score formula for every rank prescription.
* `JeffriesHypertournaments.exists_dice_rank`: win counts ordered exactly as prescribed ranks.
* `JeffriesHypertournaments.jeffries_conjecture_6_27`: every family of weak orders on the groups
  of size `2..r` is realized simultaneously by dice with `g r * n!` faces and distinct positive
  labels.

The construction is a variant of the written one (see the documentation page); the polynomial
face bound `O_r(n^r)` of the written proof is not formalized.

See `results/jeffries-hypertournaments/FORMALIZATION.md`.
-/

namespace JeffriesHypertournaments

open Finset Polynomial

/-! ## Generic summation lemmas -/

theorem sum_range_mul_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a b : ℕ) :
    ∑ h ∈ range (a * b), f h = ∑ i ∈ range b, ∑ j ∈ range a, f (j + a * i) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    congr 1
    ring

/-! ## Signs: the Prouhet--Thue--Morse identity for dilations -/

/-- `sg K l = (-1)^(number of binary ones of l)` for `l < 2^K`. -/
def sg : ℕ → ℕ → ℤ
  | 0, _ => 1
  | K + 1, l => if l < 2 ^ K then sg K l else - sg K (l - 2 ^ K)

theorem sg_zero (K : ℕ) : sg K 0 = 1 := by
  induction K with
  | zero => rfl
  | succ K ih => simp [sg, ih]

theorem sum_sg_pow (K : ℕ) : ∀ j, j < K → ∑ l ∈ range (2 ^ K), sg K l * (l : ℤ) ^ j = 0 := by
  induction K with
  | zero => intro j hj; omega
  | succ K ih =>
    intro j hj
    have h2 : 2 ^ (K + 1) = 2 ^ K + 2 ^ K := by ring
    rw [h2, sum_range_add]
    have e1 : ∑ x ∈ range (2 ^ K), sg (K + 1) x * (x : ℤ) ^ j
        = ∑ x ∈ range (2 ^ K), sg K x * (x : ℤ) ^ j := by
      refine sum_congr rfl fun x hx => ?_
      simp [sg, mem_range.1 hx]
    have e2 : ∑ x ∈ range (2 ^ K), sg (K + 1) (2 ^ K + x) * ((2 ^ K + x : ℕ) : ℤ) ^ j
        = - ∑ i ∈ range (j + 1), (2 : ℤ) ^ (K * (j - i)) * (j.choose i : ℤ) *
            ∑ x ∈ range (2 ^ K), sg K x * (x : ℤ) ^ i := by
      have pt : ∀ x ∈ range (2 ^ K), sg (K + 1) (2 ^ K + x) * ((2 ^ K + x : ℕ) : ℤ) ^ j
          = - ∑ i ∈ range (j + 1), (2 : ℤ) ^ (K * (j - i)) * (j.choose i : ℤ) *
              (sg K x * (x : ℤ) ^ i) := by
        intro x hx
        have hx' : ¬ (2 ^ K + x < 2 ^ K) := by omega
        simp only [sg, hx', ↓reduceIte, Nat.add_sub_cancel_left]
        push_cast
        rw [add_comm ((2:ℤ) ^ K) (x : ℤ), add_pow, mul_sum, ← sum_neg_distrib]
        refine sum_congr rfl fun i hi => ?_
        rw [← pow_mul, mul_comm K]
        ring
      rw [sum_congr rfl pt, sum_neg_distrib, sum_comm]
      simp_rw [mul_sum]
    rw [e1, e2, sum_range_succ]
    have hz : ∑ i ∈ range j, (2 : ℤ) ^ (K * (j - i)) * (j.choose i : ℤ) *
            ∑ x ∈ range (2 ^ K), sg K x * (x : ℤ) ^ i = 0 := by
      refine sum_eq_zero fun i hi => ?_
      rw [ih i (by have := mem_range.1 hi; omega), mul_zero]
    rw [hz]
    simp

/-- The dilation identity: `∑_{l=1}^{2^K-1} λ_l l^j = [j = 0]` for `j < K`,
with `λ_l = - sg K l`. -/
theorem sum_lam_pow (K j : ℕ) (hj : j < K) :
    ∑ l ∈ range (2 ^ K - 1), (- sg K (l + 1)) * ((l + 1 : ℕ) : ℤ) ^ j
      = if j = 0 then 1 else 0 := by
  have h := sum_sg_pow K j hj
  have hK : 2 ^ K = (2 ^ K - 1) + 1 := by
    have := Nat.one_le_two_pow (n := K); omega
  rw [hK, sum_range_succ'] at h
  simp only [Nat.cast_zero, sg_zero, one_mul] at h
  simp_rw [neg_mul, sum_neg_distrib]
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp only [pow_zero, mul_one] at h ⊢
    simp only [↓reduceIte]
    linarith
  · rw [zero_pow (by omega)] at h
    simp only [add_zero] at h
    rw [h]
    simp; omega

/-- Polynomial form of the dilation identity. -/
theorem sum_lam_prod {V : Type*} [DecidableEq V] (K : ℕ) (B : Finset V) (hB : B.card < K)
    (α : ℤ) (e : V → ℤ) :
    ∑ l ∈ range (2 ^ K - 1), (- sg K (l + 1)) * ∏ v ∈ B, (((l + 1 : ℕ) : ℤ) * α + e v)
      = ∏ v ∈ B, e v := by
  have hexp : ∀ x : ℤ, ∏ v ∈ B, (x * α + e v)
      = ∑ W ∈ B.powerset, (∏ v ∈ W, e v) * α ^ (B \ W).card * x ^ (B \ W).card := by
    intro x
    rw [show (∏ v ∈ B, (x * α + e v)) = ∏ v ∈ B, (e v + x * α) by
      refine prod_congr rfl fun v _ => by ring]
    rw [prod_add]
    refine sum_congr rfl fun W _ => ?_
    rw [prod_const, mul_pow]
    ring
  simp_rw [hexp, mul_sum]
  rw [sum_comm]
  rw [sum_eq_single B]
  · have : ∀ l : ℕ, (- sg K (l + 1)) * ((∏ v ∈ B, e v) * α ^ (B \ B).card
        * ((l + 1 : ℕ) : ℤ) ^ (B \ B).card) = (∏ v ∈ B, e v) * ((- sg K (l + 1)) * ((l + 1 : ℕ) : ℤ) ^ 0) := by
      intro l; simp; ring
    simp_rw [this, ← mul_sum]
    rw [sum_lam_pow K 0 (by omega)]
    simp
  · intro W hW hne
    have hlt : 0 < (B \ W).card := by
      rw [card_pos]
      obtain ⟨x, hxB, hxW⟩ : ∃ x ∈ B, x ∉ W := by
        by_contra hc
        push Not at hc
        exact hne (le_antisymm (mem_powerset.1 hW) hc)
      exact ⟨x, mem_sdiff.2 ⟨hxB, hxW⟩⟩
    have hle : (B \ W).card < K := lt_of_le_of_lt (card_le_card sdiff_subset) hB
    have : ∀ l : ℕ, (- sg K (l + 1)) * ((∏ v ∈ W, e v) * α ^ (B \ W).card
        * ((l + 1 : ℕ) : ℤ) ^ (B \ W).card) = ((∏ v ∈ W, e v) * α ^ (B \ W).card) *
          ((- sg K (l + 1)) * ((l + 1 : ℕ) : ℤ) ^ (B \ W).card) := by
      intro l; ring
    simp_rw [this, ← mul_sum]
    rw [sum_lam_pow K _ hle]; simp [Nat.pos_iff_ne_zero.mp hlt]
  · intro h; exact absurd (mem_powerset.2 le_rfl) h




/-! ## Prouhet's digit-sum classes -/

/-- Digit-sum class modulo `m` of the `K` lowest base-`m` digits of `z`. -/
def cls (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | K + 1, z => (z % m + cls m K (z / m)) % m

theorem cls_lt {m : ℕ} (hm : 0 < m) (K z : ℕ) : cls m K z < m := by
  cases K with
  | zero => simpa [cls] using hm
  | succ K => exact Nat.mod_lt _ hm

theorem cls_zero (m K : ℕ) : cls m K 0 = 0 := by
  induction K with
  | zero => rfl
  | succ K ih => simp [cls, ih]

theorem cls_of_lt {m : ℕ} (K z : ℕ) (hK : 0 < K) (hz : z < m) : cls m K z = z := by
  obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  simp [cls, Nat.div_eq_of_lt hz, cls_zero, Nat.mod_eq_of_lt hz]

theorem cls_succ_split {m : ℕ} (hm : 0 < m) (K y z : ℕ) (hy : y < m) :
    cls m (K + 1) (y + m * z) = (y + cls m K z) % m := by
  simp only [cls]
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hm, Nat.mod_eq_of_lt hy,
    Nat.div_eq_of_lt hy, zero_add]

theorem mod_two_range {k m : ℕ} (h : k < 2 * m) : k % m = if k < m then k else k - m := by
  split_ifs with hk
  · exact Nat.mod_eq_of_lt hk
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem add_mod_eq_iff {m y a c : ℕ} (hy : y < m) (ha : a < m) (hc : c < m) :
    (y + a) % m = c ↔ a = (c + m - y) % m := by
  rw [mod_two_range (k := y + a) (by omega), mod_two_range (k := c + m - y) (by omega)]
  split_ifs <;> omega

/-- The signed weight `m·[cls z = c] - 1`. -/
def wt (m K c z : ℕ) : ℤ := (if cls m K z = c then (m : ℤ) else 0) - 1

theorem wt_split {m : ℕ} (hm : 0 < m) (K c y z : ℕ) (hy : y < m) (hc : c < m) :
    wt m (K + 1) c (y + m * z) = wt m K ((c + m - y) % m) z := by
  unfold wt
  rw [cls_succ_split hm K y z hy]
  have := add_mod_eq_iff (a := cls m K z) hy (cls_lt hm K z) hc
  by_cases h : cls m K z = (c + m - y) % m
  · have h1 := this.2 h
    rw [if_pos h1, if_pos h]
  · have h2 : ¬ (y + cls m K z) % m = c := fun h' => h (this.1 h')
    simp only [h2, h, ↓reduceIte]

theorem sum_wt_over_digit {m : ℕ} (hm : 0 < m) (K c z : ℕ) (hc : c < m) :
    ∑ y ∈ range m, wt m K ((c + m - y) % m) z = 0 := by
  unfold wt
  rw [sum_sub_distrib, ← sum_filter]
  have hfil : (range m).filter (fun y => cls m K z = (c + m - y) % m)
      = {(c + m - cls m K z) % m} := by
    ext y
    simp only [mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨hy, h⟩
      have h1 := (add_mod_eq_iff hy (cls_lt hm K z) hc).2 h
      have h2 := (add_mod_eq_iff (a := y) (cls_lt hm K z) hy hc).1 (by rw [add_comm]; exact h1)
      exact h2
    · rintro rfl
      refine ⟨Nat.mod_lt _ hm, ?_⟩
      have hy : (c + m - cls m K z) % m < m := Nat.mod_lt _ hm
      apply (add_mod_eq_iff hy (cls_lt hm K z) hc).1
      rw [add_comm]
      exact (add_mod_eq_iff (cls_lt hm K z) hy hc).2 rfl
  rw [hfil]
  simp

/-- Prouhet: the digit-sum classes have equal power sums below degree `K`. -/
theorem prouhet {m : ℕ} (hm : 0 < m) (K : ℕ) :
    ∀ j c, j < K → c < m → ∑ z ∈ range (m ^ K), wt m K c z * (z : ℤ) ^ j = 0 := by
  induction K with
  | zero => intro j c hj; omega
  | succ K ih =>
    intro j c hj hc
    rw [pow_succ', sum_range_mul_split]
    have pt : ∀ z ∈ range (m ^ K), ∀ y ∈ range m,
        wt m (K + 1) c (y + m * z) * ((y + m * z : ℕ) : ℤ) ^ j
          = ∑ i ∈ range (j + 1), ((j.choose i : ℤ) * (m : ℤ) ^ i * (y : ℤ) ^ (j - i)) *
              (wt m K ((c + m - y) % m) z * (z : ℤ) ^ i) := by
      intro z _ y hy
      rw [wt_split hm K c y z (mem_range.1 hy) hc]
      push_cast
      rw [add_comm (y : ℤ), add_pow, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      ring
    rw [sum_congr rfl fun z hz => sum_congr rfl (pt z hz)]
    rw [sum_congr rfl fun z _ => sum_comm, sum_comm]
    refine sum_eq_zero fun i hi => ?_
    have hij : i ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rcases Nat.lt_or_ge i K with hiK | hiK
    · rw [sum_comm]
      refine sum_eq_zero fun y hy => ?_
      rw [← mul_sum, ih i _ hiK (Nat.mod_lt _ hm), mul_zero]
    · have hiK' : i = K := by omega
      have hji : j - i = 0 := by omega
      refine sum_eq_zero fun z _ => ?_
      have : ∀ y ∈ range m, ((j.choose i : ℤ) * (m : ℤ) ^ i * (y : ℤ) ^ (j - i)) *
          (wt m K ((c + m - y) % m) z * (z : ℤ) ^ i)
          = ((j.choose i : ℤ) * (m : ℤ) ^ i * (z : ℤ) ^ i) * wt m K ((c + m - y) % m) z := by
        intro y _; rw [hji]; ring
      rw [sum_congr rfl this, ← mul_sum, sum_wt_over_digit hm K c z hc, mul_zero]




/-! ## Dice games -/

/-- `wins lab S i`: the number of tuples of faces, one face for each player of `S`
(player `v` rolling die `v`, whose faces are labelled `lab v a`, `a : Fin F`), in which
player `i` rolls strictly higher than every other player of `S`.  The probability that
`i` wins the game on `S` is `wins lab S i / F ^ S.card`. -/
def wins {n F : ℕ} (lab : Fin n → Fin F → ℕ) (S : Finset (Fin n)) (i : Fin n) : ℕ :=
  (univ.filter (fun f : S → Fin F =>
    ∃ k : S, (k : Fin n) = i ∧ ∀ j : S, j ≠ k → lab j (f j) < lab k (f k))).card

theorem sum_wins {n F : ℕ} (lab : Fin n → Fin F → ℕ)
    (hinj : ∀ v a w b, lab v a = lab w b → v = w) (S : Finset (Fin n)) (hS : S.Nonempty) :
    ∑ i ∈ S, wins lab S i = F ^ S.card := by
  classical
  unfold wins
  simp_rw [card_filter]
  rw [sum_comm]
  have hone : ∀ f : S → Fin F, (∑ i ∈ S, if (∃ k : S, (k : Fin n) = i ∧
      ∀ j : S, j ≠ k → lab j (f j) < lab k (f k)) then 1 else 0) = 1 := by
    intro f
    have : Nonempty S := hS.coe_sort
    obtain ⟨k, -, hk⟩ := exists_max_image (univ : Finset S) (fun k => lab k (f k)) univ_nonempty
    have hiff : ∀ i ∈ S, (∃ k' : S, (k' : Fin n) = i ∧
        ∀ j : S, j ≠ k' → lab j (f j) < lab k' (f k')) ↔ i = k := by
      intro i hi
      constructor
      · rintro ⟨k', rfl, hk'⟩
        by_contra hne
        have hne' : k ≠ k' := fun h => hne (by rw [h])
        have := hk' k hne'
        have := hk k' (mem_univ _)
        omega
      · rintro rfl
        refine ⟨k, rfl, fun j hj => ?_⟩
        have h1 := hk j (mem_univ _)
        rcases lt_or_eq_of_le h1 with h | h
        · exact h
        · exact absurd (Subtype.ext (hinj _ _ _ _ h)) hj
    rw [sum_congr rfl (fun i hi => by rw [if_congr (hiff i hi) rfl rfl])]
    rw [sum_ite_eq']
    simp
  rw [sum_congr rfl (fun f _ => hone f)]
  simp

/-! ## Layered dice -/

/-- Position of `v` in a layer whose order is given by the injective key `κ`. -/
def pos {n : ℕ} (κ : Fin n → ℕ) (v : Fin n) : ℕ := (univ.filter (fun w => κ w < κ v)).card

theorem pos_lt {n : ℕ} (κ : Fin n → ℕ) (v : Fin n) : pos κ v < n := by
  unfold pos
  calc (univ.filter (fun w => κ w < κ v)).card < (univ : Finset (Fin n)).card := by
        apply card_lt_card
        refine ⟨filter_subset _ _, fun h => ?_⟩
        have := h (mem_univ v)
        simp at this
    _ = n := by simp

theorem pos_lt_pos_iff {n : ℕ} (κ : Fin n → ℕ) (v w : Fin n) :
    pos κ v < pos κ w ↔ κ v < κ w := by
  unfold pos
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have : univ.filter (fun u => κ u < κ w) ⊆ univ.filter (fun u => κ u < κ v) := by
      intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      omega
    have := card_le_card this
    omega
  · intro h
    apply card_lt_card
    refine ⟨fun u hu => ?_, fun hsub => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hu ⊢
      omega
    · have := hsub (show v ∈ univ.filter (fun u => κ u < κ w) by simp [h])
      simp at this

theorem pos_injective {n : ℕ} (κ : Fin n → ℕ) (hκ : Function.Injective κ) :
    Function.Injective (pos κ) := by
  intro v w h
  by_contra hne
  rcases lt_or_gt_of_ne (fun e => hne (hκ e)) with h1 | h1
  · have := (pos_lt_pos_iff κ v w).2 h1; omega
  · have := (pos_lt_pos_iff κ w v).2 h1; omega

/-- Labels of layered dice: face `a` of die `v` carries the label `n*a + pos + 1`, so layer
`a` uses exactly the labels `n*a+1, …, n*a+n`. -/
def labN {n : ℕ} (key : ℕ → Fin n → ℕ) (v : Fin n) (a : ℕ) : ℕ := n * a + pos (key a) v + 1

theorem labN_lt_iff {n : ℕ} (key : ℕ → Fin n → ℕ) (v w : Fin n) (a b : ℕ) :
    labN key v a < labN key w b ↔ a < b ∨ (a = b ∧ key a v < key a w) := by
  unfold labN
  have hv := pos_lt (key a) v
  have hw := pos_lt (key b) w
  constructor
  · intro h
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact Or.inl hab
    · exact Or.inr ⟨rfl, (pos_lt_pos_iff _ v w).1 (by omega)⟩
    · have : n * (b + 1) ≤ n * a := Nat.mul_le_mul_left n hab
      rw [Nat.mul_succ] at this
      omega
  · rintro (hab | ⟨rfl, h⟩)
    · have : n * (a + 1) ≤ n * b := Nat.mul_le_mul_left n hab
      rw [Nat.mul_succ] at this
      omega
    · have := (pos_lt_pos_iff _ v w).2 h
      omega

theorem labN_inj {n : ℕ} (key : ℕ → Fin n → ℕ) (hkey : ∀ h, Function.Injective (key h))
    (v w : Fin n) (a b : ℕ) (h : labN key v a = labN key w b) : v = w ∧ a = b := by
  by_contra hc
  have hne : labN key v a ≠ labN key w b := by
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact ne_of_lt ((labN_lt_iff key v w a b).2 (Or.inl hab))
    · have hvw : v ≠ w := fun e => hc ⟨e, rfl⟩
      rcases lt_or_gt_of_ne (fun e => hvw (hkey a e)) with h1 | h1
      · exact ne_of_lt ((labN_lt_iff key v w a a).2 (Or.inr ⟨rfl, h1⟩))
      · exact ne_of_gt ((labN_lt_iff key w v a a).2 (Or.inr ⟨rfl, h1⟩))
    · exact ne_of_gt ((labN_lt_iff key w v b a).2 (Or.inl hab))
  exact hne h

/-- Contribution of layer `h` (with order key `κ`) to the win count of `i` in the game `S`. -/
def contrib {n : ℕ} (κ : Fin n → ℕ) (h : ℕ) (S : Finset (Fin n)) (i : Fin n) : ℕ :=
  ∏ v ∈ S.erase i, (h + if κ v < κ i then 1 else 0)

theorem card_lab_lt {n F : ℕ} (key : ℕ → Fin n → ℕ) (j i : Fin n) (h : ℕ) (hF : h < F) :
    (univ.filter (fun a : Fin F => labN key j a < labN key i h)).card
      = h + if key h j < key h i then 1 else 0 := by
  rw [card_filter, Fin.sum_univ_eq_sum_range (fun a => if labN key j a < labN key i h then 1 else 0)]
  have hval : ∀ x, (if labN key j x < labN key i h then 1 else 0)
      = (if x < h then 1 else 0) + (if x = h then (if key h j < key h i then 1 else 0) else 0) := by
    intro x
    rcases lt_trichotomy x h with hx | rfl | hx
    · have : labN key j x < labN key i h := (labN_lt_iff key j i x h).2 (Or.inl hx)
      simp [this, hx, Nat.ne_of_lt hx]
    · by_cases hk : key x j < key x i
      · have : labN key j x < labN key i x := (labN_lt_iff key j i x x).2 (Or.inr ⟨rfl, hk⟩)
        simp [this, hk]
      · have : ¬ labN key j x < labN key i x := by
          rw [labN_lt_iff]; rintro (h1 | ⟨_, h1⟩) <;> [omega; exact hk h1]
        simp [this, hk]
    · have : ¬ labN key j x < labN key i h := by
        rw [labN_lt_iff]; rintro (h1 | ⟨h1, _⟩) <;> omega
      simp [this, Nat.ne_of_gt hx, Nat.not_lt_of_gt hx]
  rw [sum_congr rfl (fun x _ => hval x), sum_add_distrib, sum_ite_eq' (range F) h]
  have : (range F).filter (fun x => x < h) = range h := by
    ext x; simp only [mem_filter, mem_range]; omega
  rw [← sum_filter, this]
  simp [hF]

theorem wins_eq_sum {n F : ℕ} (key : ℕ → Fin n → ℕ) (S : Finset (Fin n)) (i : Fin n)
    (hi : i ∈ S) :
    wins (fun v (a : Fin F) => labN key v a) S i
      = ∑ h ∈ range F, contrib (key h) h S i := by
  classical
  unfold wins
  set ki : S := ⟨i, hi⟩
  rw [card_eq_sum_card_fiberwise (f := fun g : S → Fin F => g ki) (t := univ)
    (fun _ _ => mem_univ _)]
  rw [← Fin.sum_univ_eq_sum_range (fun h => contrib (key h) h S i)]
  refine sum_congr rfl fun h _ => ?_
  have hset : (univ.filter (fun g : S → Fin F => ∃ k : S, (k : Fin n) = i ∧
      ∀ j : S, j ≠ k → labN key j (g j) < labN key k (g k))).filter (fun g => g ki = h)
      = Fintype.piFinset (fun j : S => if j = ki then ({h} : Finset (Fin F))
          else univ.filter (fun a : Fin F => labN key j a < labN key i h)) := by
    ext g
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨⟨k, hk, hmax⟩, hg⟩
      have hkk : k = ki := Subtype.ext hk
      subst hkk
      intro j
      by_cases hj : j = ki
      · subst hj; simp [hg]
      · rw [if_neg hj]
        simp only [mem_filter, mem_univ, true_and]
        have := hmax j hj
        rwa [hg] at this
    · intro hg
      have hgk : g ki = h := by simpa using hg ki
      refine ⟨⟨ki, rfl, fun j hj => ?_⟩, hgk⟩
      have := hg j
      rw [if_neg hj] at this
      simp only [mem_filter, mem_univ, true_and] at this
      rw [hgk]; exact this
  rw [hset, Fintype.card_piFinset]
  have : ∀ j : S, (if j = ki then ({h} : Finset (Fin F))
          else univ.filter (fun a : Fin F => labN key j a < labN key i h)).card
        = (fun v : Fin n => if v = i then 1 else
            h.val + if key h v < key h i then 1 else 0) j := by
    intro j
    by_cases hj : j = ki
    · subst hj; simp [ki]
    · have hj' : (j : Fin n) ≠ i := fun e => hj (Subtype.ext e)
      simp only [hj, hj', ↓reduceIte]
      exact card_lab_lt key j i h h.isLt
  rw [Finset.prod_congr rfl (fun j _ => this j)]
  rw [prod_coe_sort S (fun v : Fin n => if v = i then 1 else
            h.val + if key h v < key h i then 1 else 0)]
  rw [← mul_prod_erase S _ hi]
  simp only [↓reduceIte, one_mul, contrib]
  refine prod_congr rfl fun v hv => ?_
  rw [if_neg (ne_of_mem_erase hv)]




/-- Effect of interchanging two players that are adjacent in a layer. -/
theorem contrib_swap_diff {n : ℕ} (κ : Fin n → ℕ) (hκ : Function.Injective κ) (i j : Fin n)
    (hij : i ≠ j) (hadj : ∀ v, v ≠ i → v ≠ j → (κ v < κ i ↔ κ v < κ j)) (h : ℕ)
    (T : Finset (Fin n)) (w : Fin n) (hw : w ∈ T) :
    (contrib (fun v => κ (Equiv.swap i j v)) h T w : ℤ) - contrib κ h T w
      = if i ∈ T ∧ j ∈ T then
          (if w = i then (if κ i < κ j then 1 else -1) *
              ∏ v ∈ (T.erase i).erase j, ((h : ℤ) + if κ v < κ i then 1 else 0)
           else if w = j then -((if κ i < κ j then 1 else -1) *
              ∏ v ∈ (T.erase i).erase j, ((h : ℤ) + if κ v < κ i then 1 else 0))
           else 0)
        else 0 := by
  have hadj' : ∀ v, v ≠ i → v ≠ j → (κ i < κ v ↔ κ j < κ v) := by
    intro v hvi hvj
    have hvi' : κ v ≠ κ i := fun e => hvi (hκ e)
    have hvj' : κ v ≠ κ j := fun e => hvj (hκ e)
    have := hadj v hvi hvj
    omega
  have hne : κ i ≠ κ j := fun e => hij (hκ e)
  unfold contrib
  push_cast
  by_cases hwi : w = i
  · subst hwi
    by_cases hjT : j ∈ T
    · have hj' : j ∈ T.erase w := mem_erase.2 ⟨Ne.symm hij, hjT⟩
      rw [if_pos ⟨hw, hjT⟩, if_pos rfl, ← mul_prod_erase (T.erase w) _ hj',
        ← mul_prod_erase (T.erase w) _ hj']
      have hrest : ∏ v ∈ (T.erase w).erase j,
          ((h : ℤ) + if κ (Equiv.swap w j v) < κ (Equiv.swap w j w) then 1 else 0)
          = ∏ v ∈ (T.erase w).erase j, ((h : ℤ) + if κ v < κ w then 1 else 0) := by
        refine prod_congr rfl fun v hv => ?_
        have hvj := ne_of_mem_erase hv
        have hvi := ne_of_mem_erase (mem_of_mem_erase hv)
        rw [Equiv.swap_apply_of_ne_of_ne hvi hvj, Equiv.swap_apply_left]
        simp only [hadj v hvi hvj]
      rw [hrest, Equiv.swap_apply_right, Equiv.swap_apply_left]
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · simp only [hlt, not_lt.2 hlt.le, ↓reduceIte]; ring
      · simp only [hlt, not_lt.2 hlt.le, ↓reduceIte]; ring
    · rw [if_neg (fun hh => hjT hh.2)]
      rw [sub_eq_zero]
      refine prod_congr rfl fun v hv => ?_
      have hvi := ne_of_mem_erase hv
      have hvj : v ≠ j := fun e => hjT (e ▸ mem_of_mem_erase hv)
      rw [Equiv.swap_apply_of_ne_of_ne hvi hvj, Equiv.swap_apply_left]
      simp only [hadj v hvi hvj]
  · by_cases hwj : w = j
    · subst hwj
      by_cases hiT : i ∈ T
      · have hi' : i ∈ T.erase w := mem_erase.2 ⟨hij, hiT⟩
        rw [if_pos ⟨hiT, hw⟩, if_neg hwi, if_pos rfl,
          ← mul_prod_erase (T.erase w) _ hi', ← mul_prod_erase (T.erase w) _ hi']
        have hrest : ∏ v ∈ (T.erase w).erase i,
            ((h : ℤ) + if κ (Equiv.swap i w v) < κ (Equiv.swap i w w) then 1 else 0)
            = ∏ v ∈ (T.erase i).erase w, ((h : ℤ) + if κ v < κ i then 1 else 0) := by
          rw [erase_right_comm]
          refine prod_congr rfl fun v hv => ?_
          have hvj := ne_of_mem_erase hv
          have hvi := ne_of_mem_erase (mem_of_mem_erase hv)
          rw [Equiv.swap_apply_of_ne_of_ne hvi hvj, Equiv.swap_apply_right]
        have hrest2 : ∏ v ∈ (T.erase w).erase i, ((h : ℤ) + if κ v < κ w then 1 else 0)
            = ∏ v ∈ (T.erase i).erase w, ((h : ℤ) + if κ v < κ i then 1 else 0) := by
          rw [erase_right_comm]
          refine prod_congr rfl fun v hv => ?_
          have hvj := ne_of_mem_erase hv
          have hvi := ne_of_mem_erase (mem_of_mem_erase hv)
          simp only [hadj v hvi hvj]
        rw [hrest, hrest2, Equiv.swap_apply_right, Equiv.swap_apply_left]
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · simp only [hlt, not_lt.2 hlt.le, ↓reduceIte]; ring
        · simp only [hlt, not_lt.2 hlt.le, ↓reduceIte]; ring
      · rw [if_neg (fun hh => hiT hh.1)]
        rw [sub_eq_zero]
        refine prod_congr rfl fun v hv => ?_
        have hvj := ne_of_mem_erase hv
        have hvi : v ≠ i := fun e => hiT (e ▸ mem_of_mem_erase hv)
        rw [Equiv.swap_apply_of_ne_of_ne hvi hvj, Equiv.swap_apply_right]
        simp only [hadj v hvi hvj]
    · have hz : (∏ v ∈ T.erase w,
          ((h : ℤ) + if κ (Equiv.swap i j v) < κ (Equiv.swap i j w) then 1 else 0))
          = ∏ v ∈ T.erase w, ((h : ℤ) + if κ v < κ w then 1 else 0) := by
        refine prod_congr rfl fun v _ => ?_
        rw [Equiv.swap_apply_of_ne_of_ne hwi hwj]
        by_cases hvi : v = i
        · subst hvi; rw [Equiv.swap_apply_left]; simp only [hadj' w hwi hwj]
        · by_cases hvj : v = j
          · subst hvj; rw [Equiv.swap_apply_right]; simp only [hadj' w hwi hwj]
          · rw [Equiv.swap_apply_of_ne_of_ne hvi hvj]
      rw [hz, sub_self]
      split_ifs <;> rfl




/-! ## Generic counting lemmas -/

/-- In a nonempty finite set, exactly one element is the strict maximum of an injective
function. -/
theorem sum_strict_max_eq_one {α : Type*} [DecidableEq α] (M : Finset α) (hM : M.Nonempty)
    (f : α → ℕ) (hf : Set.InjOn f M) :
    (∑ w ∈ M, if (∀ u ∈ M, u ≠ w → f u < f w) then 1 else 0) = 1 := by
  obtain ⟨k, hkM, hk⟩ := exists_max_image M f hM
  have hiff : ∀ w ∈ M, (∀ u ∈ M, u ≠ w → f u < f w) ↔ w = k := by
    intro w hw
    constructor
    · intro h
      by_contra hne
      have h1 := h k hkM (Ne.symm hne)
      have h2 := hk w hw
      omega
    · rintro rfl u hu hne
      rcases lt_or_eq_of_le (hk u hu) with h | h
      · exact h
      · exact absurd (hf hu hkM h) hne
  rw [sum_congr rfl (fun w hw => by rw [if_congr (hiff w hw) rfl rfl]), sum_ite_eq' M k]
  simp [hkM]

/-- Exactly a `1/|M|` fraction of the permutations of `Fin r` makes a prescribed element of `M`
the largest (for an injective labelling `s` of `M` by `Fin r`). -/
theorem card_perm_max {α : Type*} [DecidableEq α] {r : ℕ} (M : Finset α) (s : α → Fin r)
    (hs : Set.InjOn s M) (i : α) (hi : i ∈ M) :
    M.card * (univ.filter (fun π : Equiv.Perm (Fin r) =>
      ∀ w ∈ M, w ≠ i → π (s w) < π (s i))).card = r.factorial := by
  set E : α → Finset (Equiv.Perm (Fin r)) := fun k =>
    univ.filter (fun π : Equiv.Perm (Fin r) => ∀ w ∈ M, w ≠ k → π (s w) < π (s k)) with hE
  have heq : ∀ k ∈ M, (E k).card = (E i).card := by
    intro k hk
    by_cases hki : k = i
    · rw [hki]
    have hsk : s k ≠ s i := fun e => hki (hs hk hi e)
    set τ := Equiv.swap (s i) (s k)
    have key : ∀ π : Equiv.Perm (Fin r), π ∈ E i → π * τ ∈ E k := by
      intro π hπ
      simp only [hE, mem_filter, mem_univ, true_and] at hπ ⊢
      intro w hw hwk
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, τ, Equiv.swap_apply_right]
      by_cases hwi : w = i
      · subst hwi; rw [Equiv.swap_apply_left]; exact hπ k hk hki
      · have h1 : s w ≠ s i := fun e => hwi (hs hw hi e)
        have h2 : s w ≠ s k := fun e => hwk (hs hw hk e)
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        exact hπ w hw hwi
    have key' : ∀ π : Equiv.Perm (Fin r), π ∈ E k → π * τ ∈ E i := by
      intro π hπ
      simp only [hE, mem_filter, mem_univ, true_and] at hπ ⊢
      intro w hw hwi
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, τ, Equiv.swap_apply_left]
      by_cases hwk : w = k
      · subst hwk; rw [Equiv.swap_apply_right]; exact hπ i hi (Ne.symm hki)
      · have h1 : s w ≠ s i := fun e => hwi (hs hw hi e)
        have h2 : s w ≠ s k := fun e => hwk (hs hw hk e)
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        exact hπ w hw hwk
    have hinv : ∀ π : Equiv.Perm (Fin r), π * τ * τ = π := by
      intro π; rw [mul_assoc, Equiv.swap_mul_self, mul_one]
    refine (card_nbij' (fun π => π * τ) (fun π => π * τ) (fun π hπ => key' π hπ)
      (fun π hπ => key π hπ) (fun π _ => hinv π) (fun π _ => hinv π))
  have hsum : ∑ k ∈ M, (E k).card = r.factorial := by
    simp only [hE, card_filter]
    rw [sum_comm]
    have : ∀ π : Equiv.Perm (Fin r),
        (∑ k ∈ M, if (∀ w ∈ M, w ≠ k → π (s w) < π (s k)) then 1 else 0) = 1 := by
      intro π
      refine sum_strict_max_eq_one M ⟨i, hi⟩ (fun k => (π (s k) : ℕ)) ?_
      intro a ha b hb hab
      exact hs ha hb (π.injective (Fin.ext hab))
    simp only [Fin.lt_def] at this ⊢
    rw [sum_congr rfl (fun π _ => this π)]
    simp [Fintype.card_perm]
  rw [← hsum, sum_congr rfl heq, sum_const, smul_eq_mul]

/-! ## The polynomial family -/

section Family

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Value at `y` of the monic polynomial `X^r + ∑_{j<r} c_j X^j`. -/
def val (r : ℕ) (c : Fin r → K) (y : K) : K := y ^ r + ∑ j : Fin r, c j * y ^ (j : ℕ)

omit [Fintype K] in
theorem fiber_card_le {n r : ℕ} (hr : 1 ≤ r) (ι : Fin n → K) (hι : Function.Injective ι)
    (c : Fin r → K) (y0 : K) :
    (univ.filter (fun v : Fin n => val r c (ι v) = y0)).card ≤ r := by
  set q : K[X] := (∑ j : Fin r, C (c j) * X ^ (j : ℕ)) - C y0
  have hq : q.degree < r := by
    refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt (degree_sum_fin_lt _) ?_)
    exact lt_of_le_of_lt degree_C_le (by exact_mod_cast hr)
  set p : K[X] := X ^ r + q
  have hpm : p.Monic := monic_X_pow_add hq
  have hpd : p.natDegree = r := by
    rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  have heval : ∀ y, p.eval y = val r c y - y0 := by
    intro y
    simp [p, q, val, eval_finsetSum]
    ring
  rw [← card_image_of_injective _ hι]
  refine le_of_le_of_eq ?_ hpd
  apply card_le_degree_of_subset_roots
  intro a ha
  rw [Finset.mem_val, mem_image] at ha
  obtain ⟨v, hv, rfl⟩ := ha
  simp only [mem_filter, mem_univ, true_and] at hv
  rw [mem_roots hpm.ne_zero, IsRoot.def, heval, hv, sub_self]

/-- Data of the construction: a finite field `K`, the players embedded into `K \ {0}`, and a
numbering of `K` starting with `0`. -/
structure Setup (n r : ℕ) (K : Type*) [Field K] [Fintype K] [DecidableEq K] where
  ι : Fin n → K
  ι_inj : Function.Injective ι
  ι_ne : ∀ v, ι v ≠ 0
  num : K ≃ Fin (Fintype.card K)
  num_zero : (num 0 : ℕ) = 0
  hr : 1 ≤ r

variable {n r : ℕ} (P : Setup n r K)

/-- Rank of `v` inside its fibre `{w : f(w) = f(v)}`. -/
def baseSlot (c : Fin r → K) (v : Fin n) : ℕ :=
  (univ.filter (fun w => val r c (P.ι w) = val r c (P.ι v) ∧ w < v)).card

theorem baseSlot_lt (c : Fin r → K) (v : Fin n) : baseSlot P c v < r := by
  refine lt_of_lt_of_le (card_lt_card ?_) (fiber_card_le P.hr P.ι P.ι_inj c (val r c (P.ι v)))
  refine ⟨fun w hw => ?_, fun h => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hw ⊢; exact hw.1
  · have := h (show v ∈ univ.filter (fun w => val r c (P.ι w) = val r c (P.ι v)) by simp)
    simp at this

theorem baseSlot_inj (c : Fin r → K) (v w : Fin n) (hval : val r c (P.ι v) = val r c (P.ι w))
    (h : baseSlot P c v = baseSlot P c w) : v = w := by
  have aux : ∀ v w : Fin n, val r c (P.ι v) = val r c (P.ι w) → v < w →
      baseSlot P c v < baseSlot P c w := by
    intro v w hval hvw
    apply card_lt_card
    refine ⟨fun u hu => ?_, fun hsub => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hu ⊢
      exact ⟨hu.1.trans hval, hu.2.trans hvw⟩
    · have := hsub (show v ∈ univ.filter (fun u => val r c (P.ι u) = val r c (P.ι w) ∧ u < w) by
        simp [hval, hvw])
      simp at this
  rcases lt_trichotomy v w with hvw | rfl | hvw
  · have := aux v w hval hvw; omega
  · rfl
  · have := aux w v hval.symm hvw; omega

/-- Slot assignment, optionally permuted by `σ` on the zero fibre. -/
def slot (σ : Equiv.Perm (Fin r)) (c : Fin r → K) (v : Fin n) : Fin r :=
  if val r c (P.ι v) = 0 then σ ⟨baseSlot P c v, baseSlot_lt P c v⟩
  else ⟨baseSlot P c v, baseSlot_lt P c v⟩

theorem slot_inj (σ : Equiv.Perm (Fin r)) (c : Fin r → K) (v w : Fin n)
    (hval : val r c (P.ι v) = val r c (P.ι w)) (h : slot P σ c v = slot P σ c w) : v = w := by
  apply baseSlot_inj P c v w hval
  unfold slot at h
  rw [← hval] at h
  split_ifs at h
  · exact congrArg Fin.val (σ.injective h)
  · exact congrArg Fin.val h

/-- The family index: a monic polynomial (by coefficients) and a tie-breaking permutation. -/
abbrev Fam (r : ℕ) (K : Type*) := (Fin r → K) × Equiv.Perm (Fin r)

/-- The order key of a family member: first by the numbered value of the polynomial,
then by the permuted slot. -/
def famKey (σ : Equiv.Perm (Fin r)) (x : Fam r K) (v : Fin n) : ℕ :=
  (P.num (val r x.1 (P.ι v)) : ℕ) * r + (x.2 (slot P σ x.1 v) : ℕ)

theorem lex_lt_iff {a a' b b' r : ℕ} (hb : b < r) (hb' : b' < r) :
    a * r + b < a' * r + b' ↔ a < a' ∨ (a = a' ∧ b < b') := by
  constructor
  · intro h
    rcases lt_trichotomy a a' with h1 | rfl | h1
    · exact Or.inl h1
    · exact Or.inr ⟨rfl, by omega⟩
    · have : (a' + 1) * r ≤ a * r := Nat.mul_le_mul_right r h1
      rw [Nat.succ_mul] at this
      omega
  · rintro (h1 | ⟨rfl, h1⟩)
    · have : (a + 1) * r ≤ a' * r := Nat.mul_le_mul_right r h1
      rw [Nat.succ_mul] at this
      omega
    · omega

theorem famKey_lt_iff (σ : Equiv.Perm (Fin r)) (x : Fam r K) (v w : Fin n) :
    famKey P σ x v < famKey P σ x w ↔
      (P.num (val r x.1 (P.ι v)) : ℕ) < P.num (val r x.1 (P.ι w)) ∨
      ((P.num (val r x.1 (P.ι v)) : ℕ) = P.num (val r x.1 (P.ι w)) ∧
        (x.2 (slot P σ x.1 v) : ℕ) < x.2 (slot P σ x.1 w)) :=
  lex_lt_iff (Fin.isLt _) (Fin.isLt _)

theorem famKey_inj (σ : Equiv.Perm (Fin r)) (x : Fam r K) :
    Function.Injective (famKey P σ x) := by
  intro v w h
  unfold famKey at h
  have h1 : (P.num (val r x.1 (P.ι v)) : ℕ) = P.num (val r x.1 (P.ι w)) := by
    rcases lt_trichotomy (P.num (val r x.1 (P.ι v)) : ℕ) (P.num (val r x.1 (P.ι w))) with
      h2 | h2 | h2
    · have := (lex_lt_iff (Fin.isLt (x.2 (slot P σ x.1 v))) (Fin.isLt (x.2 (slot P σ x.1 w)))).2
        (Or.inl h2); omega
    · exact h2
    · have := (lex_lt_iff (Fin.isLt (x.2 (slot P σ x.1 w))) (Fin.isLt (x.2 (slot P σ x.1 v)))).2
        (Or.inl h2); omega
  rw [h1] at h
  have h3 : x.2 (slot P σ x.1 v) = x.2 (slot P σ x.1 w) := Fin.ext (by omega)
  have hval : val r x.1 (P.ι v) = val r x.1 (P.ι w) := P.num.injective (Fin.ext h1)
  exact slot_inj P σ x.1 v w hval (x.2.injective h3)

/-! ### Uniformity of the values on at most `r` players -/

/-- The vector of polynomial values on a set `A` of players. -/
def Φ (A : Finset (Fin n)) (c : Fin r → K) : A → K := fun v => val r c (P.ι v)

theorem Φ_add (A : Finset (Fin n)) (c d : Fin r → K) :
    Φ P A (c + d) = Φ P A c + (Φ P A d - Φ P A 0) := by
  funext v
  simp only [Φ, val, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, zero_mul, sum_const_zero,
    add_zero, add_mul, sum_add_distrib]
  ring

theorem Φ_surj (A : Finset (Fin n)) (hA : A.card ≤ r) (w : A → K) : ∃ c, Φ P A c = w := by
  classical
  set w' : Fin n → K := fun v => if h : v ∈ A then w ⟨v, h⟩ else 0
  set L := Lagrange.interpolate A P.ι (fun v => w' v - P.ι v ^ r)
  have hinj : Set.InjOn P.ι ↑A := P.ι_inj.injOn
  have hdeg : L.degree < A.card := Lagrange.degree_interpolate_lt _ hinj
  have hnat : L.natDegree < r := by
    by_cases hL : L = 0
    · rw [hL, natDegree_zero]; exact P.hr
    · rw [natDegree_lt_iff_degree_lt hL]
      exact lt_of_lt_of_le hdeg (by exact_mod_cast hA)
  refine ⟨fun j => L.coeff j, ?_⟩
  funext v
  simp only [Φ, val]
  have : ∑ j : Fin r, L.coeff j * P.ι v ^ (j : ℕ) = L.eval (P.ι v) := by
    rw [eval_eq_sum_range' hnat, Fin.sum_univ_eq_sum_range (fun j => L.coeff j * P.ι v ^ j)]
  rw [this, Lagrange.eval_interpolate_at_node _ hinj v.2]
  simp [w', v.2]

theorem fiber_card_eq (A : Finset (Fin n)) (hA : A.card ≤ r) (w w' : A → K) :
    (univ.filter (fun c => Φ P A c = w)).card = (univ.filter (fun c => Φ P A c = w')).card := by
  obtain ⟨c0, hc0⟩ := Φ_surj P A hA w
  obtain ⟨c1, hc1⟩ := Φ_surj P A hA w'
  have hd : Φ P A (c1 - c0) - Φ P A 0 = w' - w := by
    have := Φ_add P A c0 (c1 - c0)
    rw [add_sub_cancel, hc0, hc1] at this
    rw [this]; abel
  have hd' : Φ P A (c0 - c1) - Φ P A 0 = w - w' := by
    have := Φ_add P A c1 (c0 - c1)
    rw [add_sub_cancel, hc0, hc1] at this
    rw [this]; abel
  refine card_nbij' (fun c => c + (c1 - c0)) (fun c => c + (c0 - c1)) ?_ ?_ ?_ ?_
  · intro c hc
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hc ⊢
    rw [Φ_add, hc, hd]; abel
  · intro c hc
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hc ⊢
    rw [Φ_add, hc, hd']; abel
  · intro c _; simp only; abel
  · intro c _; simp only; abel

/-- Number of coefficient vectors in each fibre of `Φ`. -/
def fibN (A : Finset (Fin n)) : ℕ := (univ.filter (fun c => Φ P A c = Φ P A 0)).card

theorem sum_uniform (A : Finset (Fin n)) (hA : A.card ≤ r) (H : (A → K) → ℚ) :
    ∑ c : Fin r → K, H (Φ P A c) = (fibN P A : ℚ) * ∑ w : A → K, H w := by
  rw [← sum_fiberwise univ (Φ P A) (fun c => H (Φ P A c)), mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_congr rfl (fun c hc => by rw [(mem_filter.1 hc).2]), sum_const, nsmul_eq_mul,
    fibN, fiber_card_eq P A hA (Φ P A 0) w]

theorem fibN_mul (A : Finset (Fin n)) (hA : A.card ≤ r) :
    fibN P A * Fintype.card K ^ A.card = Fintype.card K ^ r := by
  have h := card_eq_sum_card_fiberwise (f := Φ P A) (s := univ) (t := univ)
    (fun _ _ => mem_univ _)
  rw [card_univ, Fintype.card_fun, Fintype.card_fin] at h
  rw [sum_congr rfl (fun w _ => fiber_card_eq P A hA w (Φ P A 0)), sum_const, card_univ,
    Fintype.card_fun, Fintype.card_coe, smul_eq_mul] at h
  rw [h, fibN, mul_comm]

/-! ### The share of the maximum -/

/-- Share of `i` in the maximum of the numbered values `w` on `A`. -/
def G (A : Finset (Fin n)) (i : A) (w : A → K) : ℚ :=
  if (∀ v : A, (P.num (w v) : ℕ) ≤ P.num (w i)) then
    1 / ((univ.filter (fun v : A => w v = w i)).card : ℚ) else 0

theorem sum_G_over_i (A : Finset (Fin n)) (hA : A.Nonempty) (w : A → K) :
    ∑ i : A, G P A i w = 1 := by
  have : Nonempty A := hA.coe_sort
  obtain ⟨μ, -, hμ⟩ := exists_max_image (univ : Finset A) (fun v => (P.num (w v) : ℕ))
    univ_nonempty
  set m0 := (univ.filter (fun v : A => w v = w μ)).card
  have hG : ∀ i : A, G P A i w = if w i = w μ then 1 / (m0 : ℚ) else 0 := by
    intro i
    unfold G
    by_cases h : w i = w μ
    · have hc : ∀ v : A, (P.num (w v) : ℕ) ≤ P.num (w i) := by
        intro v; rw [h]; exact hμ v (mem_univ _)
      rw [if_pos hc, if_pos h, h]
    · have hc : ¬ ∀ v : A, (P.num (w v) : ℕ) ≤ P.num (w i) := by
        intro hc
        have h1 := hc μ
        have h2 := hμ i (mem_univ _)
        exact h (P.num.injective (Fin.ext (le_antisymm h2 h1)))
      simp only [hc, ↓reduceIte, h]
  rw [sum_congr rfl (fun i _ => hG i), ← sum_filter, sum_const, nsmul_eq_mul]
  have hpos : (m0 : ℚ) ≠ 0 := by
    have : 0 < m0 := card_pos.2 ⟨μ, by simp⟩
    exact_mod_cast this.ne'
  field_simp
  rfl

theorem sum_G_symm (A : Finset (Fin n)) (i i' : A) :
    ∑ w : A → K, G P A i w = ∑ w : A → K, G P A i' w := by
  set τ := Equiv.swap i i'
  let e : (A → K) ≃ (A → K) :=
    { toFun := fun w => w ∘ τ, invFun := fun w => w ∘ τ,
      left_inv := fun w => by funext v; simp [τ, Equiv.swap_apply_self],
      right_inv := fun w => by funext v; simp [τ, Equiv.swap_apply_self] }
  rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun w _ => ?_
  have hwi : (e w) i = w i' := by simp [e, τ]
  unfold G
  rw [hwi]
  have hc : (∀ v : A, (P.num ((e w) v) : ℕ) ≤ P.num (w i')) ↔
      ∀ v : A, (P.num (w v) : ℕ) ≤ P.num (w i') := by
    constructor
    · intro h v; have := h (τ v); simpa [e, τ, Equiv.swap_apply_self] using this
    · intro h v; exact h (τ v)
  have hcard : (univ.filter (fun v : A => (e w) v = w i')).card
      = (univ.filter (fun v : A => w v = w i')).card := by
    refine card_nbij' τ τ ?_ ?_ ?_ ?_
    · intro v hv; simpa [e] using hv
    · intro v hv; simpa [e, τ, Equiv.swap_apply_self] using hv
    · intro v _; simp [τ, Equiv.swap_apply_self]
    · intro v _; simp [τ, Equiv.swap_apply_self]
  simp only [hc, hcard]

theorem card_mul_sum_G (A : Finset (Fin n)) (i : A) :
    (A.card : ℚ) * ∑ w : A → K, G P A i w = (Fintype.card K : ℚ) ^ A.card := by
  have hA : A.Nonempty := ⟨i.1, i.2⟩
  have : (A.card : ℚ) * ∑ w : A → K, G P A i w = ∑ i' : A, ∑ w : A → K, G P A i' w := by
    rw [sum_congr rfl (fun i' _ => sum_G_symm P A i' i), sum_const, card_univ,
      Fintype.card_coe, nsmul_eq_mul]
  rw [this, sum_comm, sum_congr rfl (fun w _ => sum_G_over_i P A hA w), sum_const, card_univ,
    Fintype.card_fun, Fintype.card_coe]
  simp

/-! ### Exact min-wise independence of the family -/

/-- `i` comes last among `A` in the order given by the key `κ`. -/
def isLast {n : ℕ} (κ : Fin n → ℕ) (A : Finset (Fin n)) (i : Fin n) : Prop :=
  ∀ v ∈ A, v ≠ i → κ v < κ i

instance {n : ℕ} (κ : Fin n → ℕ) (A : Finset (Fin n)) (i : Fin n) :
    Decidable (isLast κ A i) := by unfold isLast; infer_instance

theorem card_subtype_filter (A : Finset (Fin n)) (p : Fin n → Prop) [DecidablePred p] :
    (univ.filter (fun v : A => p v.1)).card = (A.filter p).card := by
  refine card_bij (fun v _ => v.1) ?_ ?_ ?_
  · intro v hv; simp only [mem_filter, mem_univ, true_and] at hv ⊢; exact ⟨v.2, hv⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro b hb
    simp only [mem_filter] at hb
    exact ⟨⟨b, hb.1⟩, by simp [hb.2], rfl⟩

theorem count_perm (σ : Equiv.Perm (Fin r)) (c : Fin r → K) (A : Finset (Fin n)) (i : Fin n)
    (hi : i ∈ A) :
    ((univ.filter (fun π => isLast (famKey P σ (c, π)) A i)).card : ℚ)
      = (r.factorial : ℚ) * G P A ⟨i, hi⟩ (Φ P A c) := by
  unfold G
  by_cases hmax : ∀ v : A, (P.num (Φ P A c v) : ℕ) ≤ P.num (Φ P A c ⟨i, hi⟩)
  · rw [if_pos hmax]
    set M := A.filter (fun v => val r c (P.ι v) = val r c (P.ι i))
    have hfil : univ.filter (fun π => isLast (famKey P σ (c, π)) A i)
        = univ.filter (fun π : Equiv.Perm (Fin r) =>
            ∀ w ∈ M, w ≠ i → π (slot P σ c w) < π (slot P σ c i)) := by
      ext π
      simp only [mem_filter, mem_univ, true_and]
      unfold isLast
      constructor
      · intro h w hw hwi
        have hw' := mem_filter.1 hw
        have hk := (famKey_lt_iff P σ (c, π) w i).1 (h w hw'.1 hwi)
        dsimp only at hk
        rw [hw'.2] at hk
        rcases hk with hk | ⟨_, hk⟩
        · exact absurd hk (lt_irrefl _)
        · exact hk
      · intro h v hv hvi
        rw [famKey_lt_iff]
        have hle := hmax ⟨v, hv⟩
        simp only [Φ] at hle
        dsimp only
        by_cases heq : val r c (P.ι v) = val r c (P.ι i)
        · right
          refine ⟨by rw [heq], ?_⟩
          exact h v (mem_filter.2 ⟨hv, heq⟩) hvi
        · left
          refine lt_of_le_of_ne hle (fun e => heq (P.num.injective (Fin.ext e)))
    have hinj : Set.InjOn (slot P σ c) ↑M := by
      intro a ha b hb hab
      have ha' := (mem_filter.1 ha).2
      have hb' := (mem_filter.1 hb).2
      exact slot_inj P σ c a b (ha'.trans hb'.symm) hab
    have hcp := card_perm_max M (slot P σ c) hinj i (mem_filter.2 ⟨hi, rfl⟩)
    rw [hfil]
    have hM : (univ.filter (fun v : A => Φ P A c v = Φ P A c ⟨i, hi⟩)).card = M.card := by
      simp only [Φ]
      exact card_subtype_filter A (fun v => val r c (P.ι v) = val r c (P.ι i))
    rw [hM]
    have hMpos : (M.card : ℚ) ≠ 0 := by
      have : 0 < M.card := card_pos.2 ⟨i, mem_filter.2 ⟨hi, rfl⟩⟩
      exact_mod_cast this.ne'
    field_simp
    exact_mod_cast (mul_comm _ _).trans hcp
  · rw [if_neg hmax, mul_zero]
    push Not at hmax
    obtain ⟨⟨v, hv⟩, hlt⟩ := hmax
    simp only [Φ] at hlt
    rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    intro π _ hl
    have hvi : v ≠ i := by rintro rfl; exact lt_irrefl _ hlt
    have hk := (famKey_lt_iff P σ (c, π) v i).1 (hl v hv hvi)
    dsimp only at hk
    rcases hk with hk | ⟨hk, _⟩ <;> omega

/-- **Exact min-wise independence.** For every set `A` of at most `r` players and every
`i ∈ A`, exactly a `1/|A|` fraction of the family puts `i` last among `A`. -/
theorem minwise (σ : Equiv.Perm (Fin r)) (A : Finset (Fin n)) (hA : A.card ≤ r) (i : Fin n)
    (hi : i ∈ A) :
    A.card * (univ.filter (fun x : Fam r K => isLast (famKey P σ x) A i)).card
      = Fintype.card K ^ r * r.factorial := by
  have hsplit : ((univ.filter (fun x : Fam r K => isLast (famKey P σ x) A i)).card : ℚ)
      = ∑ c : Fin r → K, ((univ.filter (fun π => isLast (famKey P σ (c, π)) A i)).card : ℚ) := by
    rw [card_filter]
    push_cast
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ => ?_
    rw [card_filter]; push_cast; rfl
  have hq : ((A.card * (univ.filter (fun x : Fam r K => isLast (famKey P σ x) A i)).card : ℕ) : ℚ)
      = ((Fintype.card K ^ r * r.factorial : ℕ) : ℚ) := by
    push_cast
    rw [hsplit, sum_congr rfl (fun c _ => count_perm P σ c A i hi), ← mul_sum,
      sum_uniform P A hA (G P A ⟨i, hi⟩)]
    have h1 := card_mul_sum_G P A ⟨i, hi⟩
    have h2 : ((fibN P A : ℕ) : ℚ) * (Fintype.card K : ℚ) ^ A.card = (Fintype.card K : ℚ) ^ r := by
      exact_mod_cast fibN_mul P A hA
    calc (A.card : ℚ) * ((r.factorial : ℚ) * ((fibN P A : ℚ) * ∑ w : A → K, G P A ⟨i, hi⟩ w))
        = (r.factorial : ℚ) * (fibN P A : ℚ) * ((A.card : ℚ) * ∑ w : A → K, G P A ⟨i, hi⟩ w) := by
          ring
      _ = _ := by rw [h1, mul_assoc, h2, mul_comm]
  exact_mod_cast hq

end Family


/-! ## Balanced blocks: Prouhet's digit sums over the family -/

section Block

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n r : ℕ} (P : Setup n r K)

/-- Size of the family. -/
abbrev famSize (r : ℕ) (K : Type*) [Fintype K] : ℕ := Fintype.card (Fam r K)

omit [Field K] [DecidableEq K] in
theorem famSize_eq : famSize r K = Fintype.card K ^ r * r.factorial := by
  simp [famSize, Fam, Fintype.card_prod, Fintype.card_perm]

omit [DecidableEq K] in
theorem famSize_pos : 0 < famSize r K := Fintype.card_pos

/-- Length of a balanced block. -/
abbrev blockLen (r : ℕ) (K : Type*) [Fintype K] : ℕ := famSize r K ^ (r - 1)

/-- Family member used at local index `z` of a block (Prouhet's digit-sum class). -/
noncomputable def blockFam (z : ℕ) : Fam r K :=
  (Fintype.equivFin (Fam r K)).symm ⟨cls (famSize r K) (r - 1) z, cls_lt famSize_pos _ _⟩

/-- Order key at local index `z` of a block with slot permutation `σ`. -/
noncomputable def blockKey (σ : Equiv.Perm (Fin r)) (z : ℕ) : Fin n → ℕ :=
  famKey P σ (blockFam z)

theorem blockKey_inj (σ : Equiv.Perm (Fin r)) (z : ℕ) : Function.Injective (blockKey P σ z) :=
  famKey_inj P σ _

omit [DecidableEq K] in
theorem blockFam_of_lt (hr : 2 ≤ r) (x : Fam r K) :
    blockFam (r := r) ((Fintype.equivFin (Fam r K)) x : ℕ) = x := by
  unfold blockFam
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  simp only
  exact cls_of_lt _ _ (by omega) (Fin.isLt _)

theorem block_balance_pow (σ : Equiv.Perm (Fin r)) (A : Finset (Fin n)) (hA : A.card ≤ r)
    (i : Fin n) (hi : i ∈ A) (j : ℕ) (hj : j < r - 1) :
    (A.card : ℤ) * ∑ z ∈ range (blockLen r K),
        (if isLast (blockKey P σ z) A i then (z : ℤ) ^ j else 0)
      = ∑ z ∈ range (blockLen r K), (z : ℤ) ^ j := by
  set m := famSize r K with hm
  have hm0 : 0 < m := famSize_pos
  set e := Fintype.equivFin (Fam r K)
  set T := ∑ z ∈ range (blockLen r K), (z : ℤ) ^ j
  let clsF : ℕ → Fin m := fun z => ⟨cls m (r - 1) z, cls_lt hm0 _ _⟩
  -- each class has a `1/m` share of the power sum
  have hclass : ∀ c : Fin m, (m : ℤ) * ∑ z ∈ (range (blockLen r K)).filter (fun z => clsF z = c),
      (z : ℤ) ^ j = T := by
    intro c
    have h := prouhet hm0 (r - 1) j c hj c.isLt
    simp only [wt, sub_mul, one_mul, sum_sub_distrib] at h
    rw [sub_eq_zero] at h
    change (m : ℤ) * ∑ z ∈ (range (m ^ (r - 1))).filter (fun z => clsF z = c), (z : ℤ) ^ j
      = ∑ x ∈ range (m ^ (r - 1)), (x : ℤ) ^ j
    rw [← h, mul_sum, sum_filter]
    refine sum_congr rfl fun z _ => ?_
    by_cases hz : cls m (r - 1) z = c
    · have : clsF z = c := Fin.ext hz
      simp [this, hz]
    · have : ¬ clsF z = c := fun h' => hz (congrArg Fin.val h')
      simp [this, hz]
  have hfib : ∑ z ∈ range (blockLen r K), (if isLast (blockKey P σ z) A i then (z : ℤ) ^ j else 0)
      = ∑ c : Fin m, if isLast (famKey P σ (e.symm c)) A i then
          ∑ z ∈ (range (blockLen r K)).filter (fun z => clsF z = c), (z : ℤ) ^ j else 0 := by
    rw [← sum_fiberwise (range (blockLen r K)) clsF]
    refine sum_congr rfl fun c _ => ?_
    have hk : ∀ z ∈ (range (blockLen r K)).filter (fun z => clsF z = c),
        blockKey P σ z = famKey P σ (e.symm c) := by
      intro z hz
      have := (mem_filter.1 hz).2
      simp only [blockKey, blockFam]
      congr 2
    by_cases hl : isLast (famKey P σ (e.symm c)) A i
    · rw [if_pos hl]
      refine sum_congr rfl fun z hz => ?_
      rw [hk z hz, if_pos hl]
    · rw [if_neg hl]
      refine sum_eq_zero fun z hz => ?_
      rw [hk z hz, if_neg hl]
  have hcount : (A.card : ℤ) * ((univ.filter (fun c : Fin m =>
      isLast (famKey P σ (e.symm c)) A i)).card : ℤ) = m := by
    have h1 := minwise P σ A hA i hi
    have h2 : (univ.filter (fun c : Fin m => isLast (famKey P σ (e.symm c)) A i)).card
        = (univ.filter (fun x : Fam r K => isLast (famKey P σ x) A i)).card := by
      refine card_nbij' (fun c => e.symm c) (fun x => e x) ?_ ?_ ?_ ?_
      · intro c hc; simpa using hc
      · intro x hx; simpa using hx
      · intro c _; simp
      · intro x _; simp
    rw [h2]
    rw [hm, famSize_eq]
    exact_mod_cast h1
  have key : (m : ℤ) * ((A.card : ℤ) * ∑ z ∈ range (blockLen r K),
      (if isLast (blockKey P σ z) A i then (z : ℤ) ^ j else 0)) = (m : ℤ) * T := by
    rw [hfib, mul_sum, mul_sum]
    have : ∀ c : Fin m, (m : ℤ) * ((A.card : ℤ) * (if isLast (famKey P σ (e.symm c)) A i then
          ∑ z ∈ (range (blockLen r K)).filter (fun z => clsF z = c), (z : ℤ) ^ j else 0))
        = (A.card : ℤ) * (if isLast (famKey P σ (e.symm c)) A i then T else 0) := by
      intro c
      split_ifs
      · rw [← hclass c]; ring
      · simp
    rw [sum_congr rfl (fun c _ => this c), ← mul_sum, sum_ite, sum_const_zero, add_zero,
      sum_const, nsmul_eq_mul, ← mul_assoc, hcount, mul_comm]
  exact mul_left_cancel₀ (by exact_mod_cast hm0.ne') key

/-- **Balance of a block** placed on an arithmetic progression `s0 + c0*z`. -/
theorem block_balance (σ : Equiv.Perm (Fin r)) (A : Finset (Fin n)) (hA : A.card ≤ r)
    (i : Fin n) (hi : i ∈ A) (k : ℕ) (hk : k ≤ r - 2) (hr : 2 ≤ r) (s0 c0 : ℕ) :
    (A.card : ℤ) * ∑ z ∈ range (blockLen r K),
        (if isLast (blockKey P σ z) A i then ((s0 + c0 * z : ℕ) : ℤ) ^ k else 0)
      = ∑ z ∈ range (blockLen r K), ((s0 + c0 * z : ℕ) : ℤ) ^ k := by
  have hexp : ∀ z : ℕ, ((s0 + c0 * z : ℕ) : ℤ) ^ k
      = ∑ j ∈ range (k + 1), ((c0 : ℤ) ^ j * (s0 : ℤ) ^ (k - j) * (k.choose j : ℤ)) * (z : ℤ) ^ j := by
    intro z
    push_cast
    rw [add_comm, add_pow]
    refine sum_congr rfl fun j _ => ?_
    ring
  have h1 : ∀ z : ℕ, (if isLast (blockKey P σ z) A i then ((s0 + c0 * z : ℕ) : ℤ) ^ k else 0)
      = ∑ j ∈ range (k + 1), ((c0 : ℤ) ^ j * (s0 : ℤ) ^ (k - j) * (k.choose j : ℤ)) *
          (if isLast (blockKey P σ z) A i then (z : ℤ) ^ j else 0) := by
    intro z
    split_ifs
    · exact hexp z
    · simp
  simp_rw [h1, hexp]
  rw [sum_comm, mul_sum, sum_comm (s := range (blockLen r K))]
  refine sum_congr rfl fun j hj => ?_
  rw [← mul_sum, ← mul_sum, mul_left_comm,
    block_balance_pow P σ A hA i hi j (by have := mem_range.1 hj; omega)]

end Block

/-! ## The layout of all layers and the balanced baseline -/

section Layout

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n r : ℕ} (P : Setup n r K)

/-- Number of dilation scales `L = 2^(r-1) - 1`. -/
def LL (r : ℕ) : ℕ := 2 ^ (r - 1) - 1

/-- Number of slot-pair intervals `C = r^2`. -/
def CC (r : ℕ) : ℕ := r * r

/-- Dilation signs `λ_l = -(-1)^{ν(l)}`. -/
def lam (r l : ℕ) : ℤ := - sg (r - 1) l

theorem sg_cases (K l : ℕ) : sg K l = 1 ∨ sg K l = -1 := by
  induction K generalizing l with
  | zero => left; rfl
  | succ K ih =>
    simp only [sg]
    split_ifs
    · exact ih l
    · rcases ih (l - 2 ^ K) with h | h <;> rw [h] <;> simp

/-- Slot permutation of the designated block for scale `l` and pair interval `p`. -/
def sigmaOf (l p : ℕ) : Equiv.Perm (Fin r) :=
  if lam r l = -1 then
    Equiv.swap ⟨p / r % r, Nat.mod_lt _ (by have := P.hr; omega)⟩
      ⟨p % r, Nat.mod_lt _ (by have := P.hr; omega)⟩
  else 1

/-- The baseline order key of layer `h` (regions of length `N`, one per scale). -/
noncomputable def baseKey (N h : ℕ) : Fin n → ℕ :=
  if 1 ≤ h / N ∧ h % N < h / N * (JeffriesHypertournaments.CC r * blockLen r K) then
    (if (h % N) % (h / N) = 0 then
      blockKey P (sigmaOf P (h / N) ((h % N) / (h / N) / blockLen r K))
        ((h % N) / (h / N) % blockLen r K)
    else blockKey P 1 ((h % N) / (h / N) % blockLen r K))
  else blockKey P 1 ((h % N) % blockLen r K)

theorem baseKey_inj (N h : ℕ) : Function.Injective (baseKey P N h) := by
  unfold baseKey
  split_ifs <;> exact blockKey_inj P _ _

omit [DecidableEq K] in
theorem blockLen_pos : 0 < blockLen r K := pow_pos famSize_pos _

/-- Decoding a designated layer. -/
theorem baseKey_desig (N l p z : ℕ) (hl : 1 ≤ l) (hz : z < blockLen r K) (hp : p < JeffriesHypertournaments.CC r)
    (hN : l * (JeffriesHypertournaments.CC r * blockLen r K) ≤ N) :
    baseKey P N (l * (z + blockLen r K * p) + N * l)
      = blockKey P (sigmaOf P l p) z := by
  have hD := blockLen_pos (r := r) (K := K)
  have hx : z + blockLen r K * p < JeffriesHypertournaments.CC r * blockLen r K := by
    have : blockLen r K * (p + 1) ≤ blockLen r K * JeffriesHypertournaments.CC r := Nat.mul_le_mul_left _ hp
    rw [Nat.mul_succ] at this
    rw [mul_comm (JeffriesHypertournaments.CC r)]; omega
  have hy : l * (z + blockLen r K * p) < l * (JeffriesHypertournaments.CC r * blockLen r K) :=
    Nat.mul_lt_mul_of_pos_left hx (by omega)
  have hNpos : 0 < N := by
    have : 0 < l * (JeffriesHypertournaments.CC r * blockLen r K) := by
      apply Nat.mul_pos (by omega); apply Nat.mul_pos _ hD
      unfold JeffriesHypertournaments.CC; have := P.hr; positivity
    omega
  have h1 : (l * (z + blockLen r K * p) + N * l) / N = l := by
    rw [Nat.add_mul_div_left _ _ hNpos, Nat.div_eq_of_lt (by omega), zero_add]
  have h2 : (l * (z + blockLen r K * p) + N * l) % N = l * (z + blockLen r K * p) := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have h3 : l * (z + blockLen r K * p) % l = 0 := Nat.mul_mod_right _ _
  have h4 : l * (z + blockLen r K * p) / l = z + blockLen r K * p := by
    rw [Nat.mul_div_cancel_left _ (by omega)]
  have h5 : (z + blockLen r K * p) / blockLen r K = p := by
    rw [Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hz, zero_add]
  have h6 : (z + blockLen r K * p) % blockLen r K = z := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz]
  unfold baseKey
  rw [h1, h2, if_pos ⟨hl, hy⟩, if_pos h3, h4, h5, h6]

/-- Decoding a non-designated layer of the designated region. -/
theorem baseKey_off (N l ρ x : ℕ) (hl : 1 ≤ l) (hρ : ρ < l) (hρ0 : ρ ≠ 0)
    (hx : x < JeffriesHypertournaments.CC r * blockLen r K) (hN : l * (JeffriesHypertournaments.CC r * blockLen r K) ≤ N) :
    baseKey P N (ρ + l * x + N * l) = blockKey P 1 (x % blockLen r K) := by
  have hy : ρ + l * x < l * (JeffriesHypertournaments.CC r * blockLen r K) := by
    have : l * (x + 1) ≤ l * (JeffriesHypertournaments.CC r * blockLen r K) := Nat.mul_le_mul_left _ hx
    rw [Nat.mul_succ] at this; omega
  have hNpos : 0 < N := by omega
  have h1 : (ρ + l * x + N * l) / N = l := by
    rw [Nat.add_mul_div_left _ _ hNpos, Nat.div_eq_of_lt (by omega), zero_add]
  have h2 : (ρ + l * x + N * l) % N = ρ + l * x := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have h3 : (ρ + l * x) % l = ρ := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hρ]
  have h4 : (ρ + l * x) / l = x := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hρ, zero_add]
  unfold baseKey
  rw [h1, h2, if_pos ⟨hl, hy⟩, if_neg (by rw [h3]; exact hρ0), h4]

/-- Decoding a plain layer. -/
theorem baseKey_plain (N l y : ℕ) (hy : y < N)
    (hcond : ¬ (1 ≤ l ∧ y < l * (JeffriesHypertournaments.CC r * blockLen r K))) :
    baseKey P N (y + N * l) = blockKey P 1 (y % blockLen r K) := by
  have hNpos : 0 < N := by omega
  have h1 : (y + N * l) / N = l := by
    rw [Nat.add_mul_div_left _ _ hNpos, Nat.div_eq_of_lt hy, zero_add]
  have h2 : (y + N * l) % N = y := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
  unfold baseKey
  rw [h1, h2, if_neg hcond]

/-- **The baseline is balanced**: for every `A` of size `2 ≤ t ≤ r`, `i ∈ A` and
`k ≤ r - t`, the weighted number of layers in which `i` is last among `A` is
`1/t` of the total weight. -/
theorem baseline_balance (N : ℕ) (hr : 2 ≤ r) (hDN : blockLen r K ∣ N)
    (hNbig : LL r * (JeffriesHypertournaments.CC r * blockLen r K) ≤ N)
    (A : Finset (Fin n)) (hA2 : 2 ≤ A.card) (hA : A.card ≤ r) (i : Fin n) (hi : i ∈ A)
    (k : ℕ) (hk : k ≤ r - A.card) :
    (A.card : ℤ) * ∑ h ∈ range (N * (LL r + 1)),
        (if isLast (baseKey P N h) A i then (h : ℤ) ^ k else 0)
      = ∑ h ∈ range (N * (LL r + 1)), (h : ℤ) ^ k := by
  have hD : 0 < blockLen r K := blockLen_pos
  set Φ : ℕ → ℤ := fun h =>
    (A.card : ℤ) * (if isLast (baseKey P N h) A i then (h : ℤ) ^ k else 0) - (h : ℤ) ^ k
    with hΦ
  have hblock : ∀ (σ : Equiv.Perm (Fin r)) (s0 c0 : ℕ),
      (∀ z < blockLen r K, baseKey P N (s0 + c0 * z) = blockKey P σ z) →
      ∑ z ∈ range (blockLen r K), Φ (s0 + c0 * z) = 0 := by
    intro σ s0 c0 hkey
    have hb := block_balance P σ A hA i hi k (by omega) hr s0 c0
    simp only [hΦ, sum_sub_distrib, ← mul_sum]
    rw [sub_eq_zero]
    rw [← hb]
    congr 1
    refine sum_congr rfl fun z hz => ?_
    rw [hkey z (mem_range.1 hz)]
  have hplainblocks : ∀ (s0 M : ℕ), (∀ u < M, ∀ z < blockLen r K,
      baseKey P N (s0 + blockLen r K * u + 1 * z) = blockKey P 1 z) →
      ∑ y ∈ range (blockLen r K * M), Φ (s0 + y) = 0 := by
    intro s0 M hk
    rw [sum_range_mul_split]
    refine sum_eq_zero fun u hu => ?_
    have := hblock 1 (s0 + blockLen r K * u) 1 (hk u (mem_range.1 hu))
    rw [← this]
    refine sum_congr rfl fun z _ => ?_
    congr 1; ring
  suffices hsum : ∑ h ∈ range (N * (LL r + 1)), Φ h = 0 by
    simp only [hΦ, sum_sub_distrib, ← mul_sum] at hsum
    linarith
  rw [sum_range_mul_split]
  refine sum_eq_zero fun l hl => ?_
  have hlL : l ≤ LL r := Nat.lt_succ_iff.1 (mem_range.1 hl)
  obtain ⟨Q, hQ⟩ := hDN
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · -- the initial region: plain blocks only
    have := hplainblocks 0 Q (by
      intro u hu z hz
      have hy : blockLen r K * u + 1 * z < N := by
        rw [hQ]; have : blockLen r K * (u + 1) ≤ blockLen r K * Q := Nat.mul_le_mul_left _ hu
        rw [Nat.mul_succ] at this; omega
      have := baseKey_plain P N 0 (blockLen r K * u + 1 * z) hy (by omega)
      rw [mul_zero, add_zero] at this
      rw [zero_add, this, one_mul, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz])
    rw [← hQ] at this
    simpa using this
  · -- region of scale `l`
    have hlCD : l * (JeffriesHypertournaments.CC r * blockLen r K) ≤ N :=
      le_trans (Nat.mul_le_mul_right _ hlL) hNbig
    have hdivrest : blockLen r K ∣ N - l * (JeffriesHypertournaments.CC r * blockLen r K) := by
      refine Nat.dvd_sub (⟨Q, hQ⟩) ?_
      exact Dvd.intro (l * JeffriesHypertournaments.CC r) (by ring)
    obtain ⟨Q', hQ'⟩ := hdivrest
    have hsplit : N = l * (JeffriesHypertournaments.CC r * blockLen r K) + blockLen r K * Q' := by omega
    rw [show range N = range (l * (JeffriesHypertournaments.CC r * blockLen r K) + blockLen r K * Q') by rw [← hsplit],
      sum_range_add]
    have hrest : ∑ y ∈ range (blockLen r K * Q'), Φ (l * (JeffriesHypertournaments.CC r * blockLen r K) + y + N * l) = 0 := by
      have := hplainblocks (l * (JeffriesHypertournaments.CC r * blockLen r K) + N * l) Q' (by
        intro u hu z hz
        have hy : l * (JeffriesHypertournaments.CC r * blockLen r K) + blockLen r K * u + 1 * z < N := by
          have : blockLen r K * (u + 1) ≤ blockLen r K * Q' := Nat.mul_le_mul_left _ hu
          rw [Nat.mul_succ] at this; omega
        have := baseKey_plain P N l (l * (JeffriesHypertournaments.CC r * blockLen r K) + blockLen r K * u + 1 * z) hy (by omega)
        rw [show l * (JeffriesHypertournaments.CC r * blockLen r K) + N * l + blockLen r K * u + 1 * z
            = l * (JeffriesHypertournaments.CC r * blockLen r K) + blockLen r K * u + 1 * z + N * l by ring, this]
        congr 1
        rw [show l * (JeffriesHypertournaments.CC r * blockLen r K) + blockLen r K * u + 1 * z = z + blockLen r K * (l * JeffriesHypertournaments.CC r + u) by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz])
      rw [← this]
      refine sum_congr rfl fun y _ => ?_
      congr 1; ring
    rw [hrest, add_zero]
    -- designated region: residues `ρ` modulo `l`, then pair intervals
    rw [sum_range_mul_split (fun y => Φ (y + N * l)) l (JeffriesHypertournaments.CC r * blockLen r K), sum_comm]
    refine sum_eq_zero fun ρ hρ => ?_
    have hρl : ρ < l := mem_range.1 hρ
    rw [mul_comm (JeffriesHypertournaments.CC r) (blockLen r K), sum_range_mul_split]
    refine sum_eq_zero fun p hp => ?_
    have hpC : p < JeffriesHypertournaments.CC r := mem_range.1 hp
    by_cases hρ0 : ρ = 0
    · subst hρ0
      have := hblock (sigmaOf P l p) (l * (blockLen r K * p) + N * l) l (by
        intro z hz
        rw [show l * (blockLen r K * p) + N * l + l * z = l * (z + blockLen r K * p) + N * l by ring]
        exact baseKey_desig P N l p z hl1 hz hpC hlCD)
      rw [← this]
      refine sum_congr rfl fun z _ => ?_
      congr 1; ring
    · have := hblock 1 (ρ + l * (blockLen r K * p) + N * l) l (by
        intro z hz
        have hx : z + blockLen r K * p < JeffriesHypertournaments.CC r * blockLen r K := by
          have : blockLen r K * (p + 1) ≤ blockLen r K * JeffriesHypertournaments.CC r := Nat.mul_le_mul_left _ hpC
          rw [Nat.mul_succ] at this; rw [mul_comm (JeffriesHypertournaments.CC r)]; omega
        rw [show ρ + l * (blockLen r K * p) + N * l + l * z = ρ + l * (z + blockLen r K * p) + N * l by ring,
          baseKey_off P N l ρ (z + blockLen r K * p) hl1 hρl hρ0 hx hlCD, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hz])
      rw [← this]
      refine sum_congr rfl fun z _ => ?_
      congr 1; ring

end Layout

/-! ## Transfers -/

section Transfer

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n r : ℕ} (P : Setup n r K)

/-- Rank of `v` within `S` (number of smaller members). -/
def rk (S : Finset (Fin n)) (v : Fin n) : ℕ := (S.filter (· < v)).card

theorem rk_lt {S : Finset (Fin n)} {v : Fin n} (hv : v ∈ S) : rk S v < S.card := by
  unfold rk
  apply card_lt_card
  refine ⟨filter_subset _ _, fun h => ?_⟩
  have := h hv
  simp at this

theorem rk_inj {S : Finset (Fin n)} {v w : Fin n} (hv : v ∈ S) (hw : w ∈ S)
    (h : rk S v = rk S w) : v = w := by
  have aux : ∀ v w : Fin n, v ∈ S → v < w → rk S v < rk S w := by
    intro v w hv hvw
    apply card_lt_card
    refine ⟨fun u hu => ?_, fun hsub => ?_⟩
    · simp only [mem_filter] at hu ⊢; exact ⟨hu.1, hu.2.trans hvw⟩
    · have := hsub (show v ∈ S.filter (· < w) by simp [hv, hvw])
      simp at this
  rcases lt_trichotomy v w with hvw | rfl | hvw
  · have := aux v w hv hvw; omega
  · rfl
  · have := aux w v hw hvw; omega

/-- The polynomial `X^(r-|S|) ∏_{v∈S} (X - v)`; its zero fibre among the players is `S`. -/
noncomputable def polyS (S : Finset (Fin n)) : K[X] :=
  X ^ (r - S.card) * ∏ v ∈ S, (X - C (P.ι v))

/-- Its coefficient vector below the leading term. -/
noncomputable def cS (S : Finset (Fin n)) : Fin r → K := fun j => (polyS P S).coeff j

theorem val_cS (S : Finset (Fin n)) (hS : S.card ≤ r) (y : K) :
    val r (cS P S) y = y ^ (r - S.card) * ∏ v ∈ S, (y - P.ι v) := by
  have hm : (polyS P S).Monic :=
    (monic_X_pow _).mul (monic_prod_of_monic _ _ (fun v _ => monic_X_sub_C (P.ι v)))
  have hd : (polyS P S).natDegree = r := by
    unfold polyS
    rw [(monic_X_pow _).natDegree_mul (monic_prod_of_monic _ _ (fun v _ => monic_X_sub_C (P.ι v))),
      natDegree_X_pow, natDegree_finsetProd_X_sub_C_eq_card]
    omega
  have he : (polyS P S).eval y = y ^ (r - S.card) * ∏ v ∈ S, (y - P.ι v) := by
    simp [polyS, eval_prod]
  have hc : (polyS P S).coeff r = 1 := by have := hm.coeff_natDegree; rwa [hd] at this
  rw [← he, eval_eq_sum_range, hd, sum_range_succ, hc, one_mul, val, add_comm]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun j => (polyS P S).coeff j * y ^ j) r

theorem val_cS_eq_zero_iff (S : Finset (Fin n)) (hS : S.card ≤ r) (v : Fin n) :
    val r (cS P S) (P.ι v) = 0 ↔ v ∈ S := by
  rw [val_cS P S hS, mul_eq_zero, prod_eq_zero_iff]
  constructor
  · rintro (h | ⟨w, hw, h⟩)
    · exact absurd (pow_eq_zero_iff'.1 h).1 (P.ι_ne v)
    · rw [sub_eq_zero] at h; rwa [P.ι_inj h]
  · intro hv; right; exact ⟨v, hv, sub_self _⟩

theorem cS_inj {S S' : Finset (Fin n)} (hS : S.card ≤ r) (hS' : S'.card ≤ r)
    (h : cS P S = cS P S') : S = S' := by
  ext v
  rw [← val_cS_eq_zero_iff P S hS, ← val_cS_eq_zero_iff P S' hS', h]

theorem baseSlot_cS (S : Finset (Fin n)) (hS : S.card ≤ r) (v : Fin n) (hv : v ∈ S) :
    baseSlot P (cS P S) v = rk S v := by
  unfold baseSlot rk
  congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and]
  rw [(val_cS_eq_zero_iff P S hS v).2 hv, val_cS_eq_zero_iff P S hS]

/-- A permutation of `Fin r` ordering the slots by an injective key. -/
noncomputable def rankPerm {r : ℕ} (κ : Fin r → ℕ) (hκ : Function.Injective κ) :
    Equiv.Perm (Fin r) :=
  Equiv.ofBijective (fun k => ⟨pos κ k, pos_lt κ k⟩)
    (Finite.injective_iff_bijective.1 (fun _ _ h => pos_injective κ hκ (congrArg Fin.val h)))

theorem rankPerm_lt_iff {r : ℕ} (κ : Fin r → ℕ) (hκ : Function.Injective κ) (a b : Fin r) :
    rankPerm κ hκ a < rankPerm κ hκ b ↔ κ a < κ b := by
  rw [Fin.lt_def]
  exact pos_lt_pos_iff κ a b

/-- Parity of `|R| - |U|`, where `R = S \ {i, j}`. -/
def epsE (S : Finset (Fin n)) (i j : Fin n) (U : Finset (Fin n)) : Prop :=
  Even (((S.erase i).erase j).card - U.card)

instance (S : Finset (Fin n)) (i j : Fin n) (U : Finset (Fin n)) : Decidable (epsE S i j U) := by
  unfold epsE; infer_instance

/-- Category of a slot in the switching layer: `U` first, then the pair, then the rest. -/
def cat (S : Finset (Fin n)) (i j : Fin n) (U : Finset (Fin n)) (k : Fin r) : ℕ :=
  if ∃ u ∈ U, rk S u = k then 0
  else if (k : ℕ) = rk S i then (if epsE S i j U then 1 else 2)
  else if (k : ℕ) = rk S j then (if epsE S i j U then 2 else 1) else 3

def catKey (S : Finset (Fin n)) (i j : Fin n) (U : Finset (Fin n)) (k : Fin r) : ℕ :=
  cat S i j U k * r + k

theorem catKey_inj (S : Finset (Fin n)) (i j : Fin n) (U : Finset (Fin n)) :
    Function.Injective (catKey (r := r) S i j U) := by
  intro a b h
  unfold catKey at h
  rcases lt_trichotomy (cat S i j U a) (cat S i j U b) with h1 | h1 | h1
  · have := (lex_lt_iff a.isLt b.isLt).2 (Or.inl h1); omega
  · rw [h1] at h; exact Fin.ext (by omega)
  · have := (lex_lt_iff b.isLt a.isLt).2 (Or.inl h1); omega

/-- The tie-breaking permutation used at the switching layer for `U`. -/
noncomputable def piU (S : Finset (Fin n)) (i j : Fin n) (U : Finset (Fin n)) :
    Equiv.Perm (Fin r) :=
  rankPerm (catKey S i j U) (catKey_inj S i j U)

/-- Pair-interval index of the ordered pair `(i, j)` in `S`. -/
def pIdx (r : ℕ) (S : Finset (Fin n)) (i j : Fin n) : ℕ := rk S i * r + rk S j

/-- Local index (inside the pair interval) of the switching layer for `U`. -/
noncomputable def zU (S : Finset (Fin n)) (i j : Fin n) (U : Finset (Fin n)) : ℕ :=
  ((Fintype.equivFin (Fam r K)) (cS P S, piU S i j U) : ℕ)

theorem zU_lt (hr : 2 ≤ r) (S : Finset (Fin n)) (i j : Fin n) (U : Finset (Fin n)) :
    zU P S i j U < blockLen r K := by
  unfold zU
  exact lt_of_lt_of_le (Fin.isLt _) (Nat.le_self_pow (by omega) _)

theorem pIdx_lt {S : Finset (Fin n)} (hS : S.card ≤ r) {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S) :
    pIdx r S i j < JeffriesHypertournaments.CC r := by
  unfold pIdx JeffriesHypertournaments.CC
  have h1 := rk_lt hi
  have h2 := rk_lt hj
  have : rk S i * r + rk S j < (rk S i + 1) * r := by rw [Nat.succ_mul]; omega
  have h3 : (rk S i + 1) * r ≤ r * r := Nat.mul_le_mul_right _ (by omega)
  omega

theorem pIdx_div {S : Finset (Fin n)} (hS : S.card ≤ r) {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S) :
    pIdx r S i j / r % r = rk S i ∧ pIdx r S i j % r = rk S j := by
  have h1 := rk_lt hi
  have h2 := rk_lt hj
  unfold pIdx
  have hr : 0 < r := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt (by omega), zero_add,
      Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- The layer of the switch for `(S, i, j, U)` at scale `l + 1`. -/
noncomputable def hOf (N : ℕ) (S : Finset (Fin n)) (i j : Fin n) (U : Finset (Fin n)) (l : ℕ) :
    ℕ :=
  (l + 1) * (zU P S i j U + blockLen r K * pIdx r S i j) + N * (l + 1)

/-- **Local configuration at a switching layer.** -/
theorem switch_config (N : ℕ) (hr : 2 ≤ r) (hNbig : LL r * (JeffriesHypertournaments.CC r * blockLen r K) ≤ N)
    (S : Finset (Fin n)) (hS : S.card ≤ r) (i j : Fin n) (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
    (U : Finset (Fin n)) (hU : U ⊆ (S.erase i).erase j) (l : ℕ) (hl : l < LL r) :
    let κ := baseKey P N (hOf P N S i j U l)
    (∀ v, v ≠ i → v ≠ j → (κ v < κ i ↔ κ v < κ j)) ∧
    (∀ v, v ≠ i → v ≠ j → (κ v < κ i ↔ v ∈ U)) ∧
    ((if κ i < κ j then (1 : ℤ) else -1) =
      lam r (l + 1) * (if epsE S i j U then 1 else -1)) := by
  intro κ
  have hU' : ∀ u ∈ U, u ∈ S ∧ u ≠ i ∧ u ≠ j := by
    intro u hu
    have := hU hu
    simp only [mem_erase] at this
    exact ⟨this.2.2, this.2.1, this.1⟩
  -- the key is the family key of `(cS S, piU)` with the scale's slot permutation
  have hkey : κ = famKey P (sigmaOf P (l + 1) (pIdx r S i j)) (cS P S, piU S i j U) := by
    have h1 := baseKey_desig P N (l + 1) (pIdx r S i j) (zU P S i j U) (by omega)
      (zU_lt P hr S i j U) (pIdx_lt hS hi hj)
      (le_trans (Nat.mul_le_mul_right _ (by omega)) hNbig)
    simp only [κ, hOf]
    rw [h1, blockKey, zU, blockFam_of_lt hr]
  set σ := sigmaOf P (l + 1) (pIdx r S i j) with hσ
  set π := piU (r := r) S i j U
  -- values on `S` are zero and the key there is `π (slot)`
  have hval0 : ∀ v ∈ S, (P.num (val r (cS P S) (P.ι v)) : ℕ) = 0 := by
    intro v hv; rw [(val_cS_eq_zero_iff P S hS v).2 hv, P.num_zero]
  have hvalpos : ∀ v ∉ S, 1 ≤ (P.num (val r (cS P S) (P.ι v)) : ℕ) := by
    intro v hv
    by_contra h0
    have h0' : (P.num (val r (cS P S) (P.ι v)) : ℕ) = (P.num 0 : ℕ) := by rw [P.num_zero]; omega
    exact hv ((val_cS_eq_zero_iff P S hS v).1 (P.num.injective (Fin.ext h0')))
  have hkS : ∀ v ∈ S, κ v = (π (slot P σ (cS P S) v) : ℕ) := by
    intro v hv; rw [hkey, famKey, hval0 v hv, zero_mul, zero_add]
  have hkout : ∀ v ∉ S, r ≤ κ v := by
    intro v hv
    rw [hkey, famKey]
    have := hvalpos v hv
    have : 1 * r ≤ (P.num (val r (cS P S) (P.ι v)) : ℕ) * r := Nat.mul_le_mul_right _ this
    simp only at this ⊢
    omega
  have hkSlt : ∀ v ∈ S, κ v < r := by
    intro v hv; rw [hkS v hv]; exact Fin.isLt _
  -- slots
  have hrki : rk S i < r := lt_of_lt_of_le (rk_lt hi) hS
  have hrkj : rk S j < r := lt_of_lt_of_le (rk_lt hj) hS
  have hrk : ∀ v ∈ S, rk S v < r := fun v hv => lt_of_lt_of_le (rk_lt hv) hS
  have hslot : ∀ v (hv : v ∈ S), slot P σ (cS P S) v = σ ⟨rk S v, hrk v hv⟩ := by
    intro v hv
    unfold slot
    rw [if_pos ((val_cS_eq_zero_iff P S hS v).2 hv)]
    congr 1
    exact Fin.ext (baseSlot_cS P S hS v hv)
  have hpd := pIdx_div hS hi hj
  have hσfix : ∀ v (hv : v ∈ S), v ≠ i → v ≠ j → σ ⟨rk S v, hrk v hv⟩ = ⟨rk S v, hrk v hv⟩ := by
    intro v hv hvi hvj
    rw [hσ, sigmaOf]
    split_ifs
    · apply Equiv.swap_apply_of_ne_of_ne
      · intro h; apply hvi; apply rk_inj hv hi
        have := congrArg Fin.val h; simp only at this; rw [this, hpd.1]
      · intro h; apply hvj; apply rk_inj hv hj
        have := congrArg Fin.val h; simp only at this; rw [this, hpd.2]
    · rfl
  have hlam : lam r (l + 1) = 1 ∨ lam r (l + 1) = -1 := by
    unfold lam; rcases sg_cases (r - 1) (l + 1) with h | h <;> rw [h] <;> simp
  have hσi : σ ⟨rk S i, hrki⟩ = (if lam r (l + 1) = -1 then ⟨rk S j, hrkj⟩ else ⟨rk S i, hrki⟩) := by
    rw [hσ, sigmaOf]
    split_ifs
    · have e1 : (⟨pIdx r S i j / r % r, Nat.mod_lt _ (by have := P.hr; omega)⟩ : Fin r)
          = ⟨rk S i, hrki⟩ := Fin.ext hpd.1
      have e2 : (⟨pIdx r S i j % r, Nat.mod_lt _ (by have := P.hr; omega)⟩ : Fin r)
          = ⟨rk S j, hrkj⟩ := Fin.ext hpd.2
      rw [e1, e2, Equiv.swap_apply_left]
    · rfl
  have hσj : σ ⟨rk S j, hrkj⟩ = (if lam r (l + 1) = -1 then ⟨rk S i, hrki⟩ else ⟨rk S j, hrkj⟩) := by
    rw [hσ, sigmaOf]
    split_ifs
    · have e1 : (⟨pIdx r S i j / r % r, Nat.mod_lt _ (by have := P.hr; omega)⟩ : Fin r)
          = ⟨rk S i, hrki⟩ := Fin.ext hpd.1
      have e2 : (⟨pIdx r S i j % r, Nat.mod_lt _ (by have := P.hr; omega)⟩ : Fin r)
          = ⟨rk S j, hrkj⟩ := Fin.ext hpd.2
      rw [e1, e2, Equiv.swap_apply_right]
    · rfl
  -- categories
  have hrkij : rk S i ≠ rk S j := fun h => hij (rk_inj hi hj h)
  have hnotU : ∀ v ∈ S, v ∉ U → ¬ ∃ u ∈ U, rk S u = rk S v := by
    rintro v hv hvU ⟨u, hu, h⟩
    exact hvU (rk_inj (hU' u hu).1 hv h ▸ hu)
  have hiU : i ∉ U := fun h => (hU' i h).2.1 rfl
  have hjU : j ∉ U := fun h => (hU' j h).2.2 rfl
  have catU : ∀ u (hu : u ∈ U), cat S i j U ⟨rk S u, hrk u (hU' u hu).1⟩ = 0 := by
    intro u hu; unfold cat; rw [if_pos ⟨u, hu, rfl⟩]
  have cati : cat S i j U ⟨rk S i, hrki⟩ = if epsE S i j U then 1 else 2 := by
    unfold cat; rw [if_neg (hnotU i hi hiU), if_pos rfl]
  have catj : cat S i j U ⟨rk S j, hrkj⟩ = if epsE S i j U then 2 else 1 := by
    unfold cat; rw [if_neg (hnotU j hj hjU), if_neg (Ne.symm hrkij), if_pos rfl]
  have catR : ∀ v (hv : v ∈ S), v ≠ i → v ≠ j → v ∉ U → cat S i j U ⟨rk S v, hrk v hv⟩ = 3 := by
    intro v hv hvi hvj hvU
    unfold cat
    rw [if_neg (hnotU v hv hvU), if_neg (fun h => hvi (rk_inj hv hi h)),
      if_neg (fun h => hvj (rk_inj hv hj h))]
  have hπlt : ∀ a b : Fin r, cat S i j U a < cat S i j U b → (π a : ℕ) < π b := by
    intro a b h
    have := (rankPerm_lt_iff (catKey S i j U) (catKey_inj S i j U) a b).2
      (by unfold catKey; exact (lex_lt_iff a.isLt b.isLt).2 (Or.inl h))
    exact this
  have hcati12 : 1 ≤ cat S i j U ⟨rk S i, hrki⟩ ∧ cat S i j U ⟨rk S i, hrki⟩ ≤ 2 := by
    rw [cati]; split_ifs <;> omega
  have hcatj12 : 1 ≤ cat S i j U ⟨rk S j, hrkj⟩ ∧ cat S i j U ⟨rk S j, hrkj⟩ ≤ 2 := by
    rw [catj]; split_ifs <;> omega
  -- keys of `i` and `j` are `π` of the two pair slots, in some order
  have hki : κ i = (π (σ ⟨rk S i, hrki⟩) : ℕ) := by rw [hkS i hi, hslot i hi]
  have hkj : κ j = (π (σ ⟨rk S j, hrkj⟩) : ℕ) := by rw [hkS j hj, hslot j hj]
  have hki' : κ i = (π (if lam r (l + 1) = -1 then ⟨rk S j, hrkj⟩ else ⟨rk S i, hrki⟩) : ℕ) := by
    rw [hki, hσi]
  have hkj' : κ j = (π (if lam r (l + 1) = -1 then ⟨rk S i, hrki⟩ else ⟨rk S j, hrkj⟩) : ℕ) := by
    rw [hkj, hσj]
  have hpair : ∀ (v : Fin n), v ∈ S → v ≠ i → v ≠ j →
      ((κ v < κ i ↔ v ∈ U) ∧ (κ v < κ j ↔ v ∈ U)) := by
    intro v hv hvi hvj
    have hkv : κ v = (π ⟨rk S v, hrk v hv⟩ : ℕ) := by rw [hkS v hv, hslot v hv, hσfix v hv hvi hvj]
    have hci : ∀ c : Fin r, 1 ≤ cat S i j U c → cat S i j U c ≤ 2 →
        ((π ⟨rk S v, hrk v hv⟩ : ℕ) < π c ↔ v ∈ U) := by
      intro c hc1 hc2
      by_cases hvU : v ∈ U
      · simp only [hvU, iff_true]
        apply hπlt; rw [catU v hvU]; omega
      · simp only [hvU, iff_false, not_lt]
        apply le_of_lt; apply hπlt; rw [catR v hv hvi hvj hvU]; omega
    rw [hkv, hki', hkj']
    split_ifs
    · exact ⟨hci _ hcatj12.1 hcatj12.2, hci _ hcati12.1 hcati12.2⟩
    · exact ⟨hci _ hcati12.1 hcati12.2, hci _ hcatj12.1 hcatj12.2⟩
  have hout : ∀ v, v ∉ S → (¬ κ v < κ i) ∧ (¬ κ v < κ j) := by
    intro v hv
    have := hkout v hv
    have := hkSlt i hi
    have := hkSlt j hj
    constructor <;> omega
  refine ⟨?_, ?_, ?_⟩
  · intro v hvi hvj
    by_cases hv : v ∈ S
    · rw [(hpair v hv hvi hvj).1, (hpair v hv hvi hvj).2]
    · simp [(hout v hv).1, (hout v hv).2]
  · intro v hvi hvj
    by_cases hv : v ∈ S
    · exact (hpair v hv hvi hvj).1
    · simp only [(hout v hv).1, false_iff]
      exact fun h => hv (hU' v h).1
  · -- orientation
    have hpi : (π ⟨rk S i, hrki⟩ : ℕ) < π ⟨rk S j, hrkj⟩ ↔ epsE S i j U := by
      constructor
      · intro h
        by_contra he
        have : (π ⟨rk S j, hrkj⟩ : ℕ) < π ⟨rk S i, hrki⟩ := by
          apply hπlt; rw [cati, catj]; simp [he]
        omega
      · intro he; apply hπlt; rw [cati, catj]; simp [he]
    have hπne : (π ⟨rk S i, hrki⟩ : ℕ) ≠ π ⟨rk S j, hrkj⟩ := by
      intro h
      exact hrkij (congrArg Fin.val (π.injective (Fin.ext h)))
    rw [hki', hkj']
    rcases hlam with hl1 | hl1
    · have c1 : ¬ ((1 : ℤ) = -1) := by norm_num
      rw [hl1]
      simp only [c1, ↓reduceIte]
      by_cases he : epsE S i j U
      · simp [hpi.2 he, he]
      · have : ¬ (π ⟨rk S i, hrki⟩ : ℕ) < π ⟨rk S j, hrkj⟩ := fun h => he (hpi.1 h)
        simp [this, he]
    · rw [hl1]
      simp only [↓reduceIte]
      by_cases he : epsE S i j U
      · have : ¬ (π ⟨rk S j, hrkj⟩ : ℕ) < π ⟨rk S i, hrki⟩ := by
          have := hpi.2 he; omega
        simp [this, he]
      · have : (π ⟨rk S j, hrkj⟩ : ℕ) < π ⟨rk S i, hrki⟩ := by
          have h' : ¬ ((π ⟨rk S i, hrki⟩ : ℕ) < π ⟨rk S j, hrkj⟩) := fun h => he (hpi.1 h)
          omega
        simp [this, he]

end Transfer

/-! ## All switches together -/

section Switches

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n r : ℕ} (P : Setup n r K)

theorem desig_decode (D C N l p z : ℕ) (hD : 0 < D) (hl : 1 ≤ l) (hz : z < D) (hp : p < C)
    (hN : l * (C * D) ≤ N) :
    (l * (z + D * p) + N * l) / N = l ∧ (l * (z + D * p) + N * l) % N / l / D = p ∧
      (l * (z + D * p) + N * l) % N / l % D = z ∧ l * (z + D * p) + N * l < N * (l + 1) := by
  have hx : z + D * p < C * D := by
    have : D * (p + 1) ≤ D * C := Nat.mul_le_mul_left _ hp
    rw [Nat.mul_succ] at this
    rw [mul_comm C]; omega
  have hy : l * (z + D * p) < l * (C * D) := Nat.mul_lt_mul_of_pos_left hx (by omega)
  have hNpos : 0 < N := by omega
  have h2 : (l * (z + D * p) + N * l) % N = l * (z + D * p) := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Nat.add_mul_div_left _ _ hNpos, Nat.div_eq_of_lt (by omega), zero_add]
  · rw [h2, Nat.mul_div_cancel_left _ (by omega), Nat.add_mul_div_left _ _ hD,
      Nat.div_eq_of_lt hz, zero_add]
  · rw [h2, Nat.mul_div_cancel_left _ (by omega), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz]
  · rw [Nat.mul_succ]; omega

/-- The games: all sets of `2` to `r` players. -/
def games (n r : ℕ) : Finset (Finset (Fin n)) := univ.filter (fun S => 2 ≤ S.card ∧ S.card ≤ r)

/-- Switch instances `(S, i, j, U, l)`: a game `S`, a strictly ranked pair `i` above `j`,
a prefix set `U ⊆ S \ {i, j}`, and a scale `l + 1`. -/
abbrev Tup (n : ℕ) := Finset (Fin n) × Fin n × Fin n × Finset (Fin n) × ℕ

def insts (n r : ℕ) (ρ : Finset (Fin n) → Fin n → ℕ) : Finset (Tup n) :=
  (games n r ×ˢ (univ ×ˢ (univ ×ˢ (univ ×ˢ range (LL r))))).filter
    (fun x => x.2.1 ∈ x.1 ∧ x.2.2.1 ∈ x.1 ∧ ρ x.1 x.2.2.1 < ρ x.1 x.2.1 ∧
      x.2.2.2.1 ⊆ (x.1.erase x.2.1).erase x.2.2.1)

theorem mem_insts {ρ : Finset (Fin n) → Fin n → ℕ} {x : Tup n} :
    x ∈ insts n r ρ ↔ (2 ≤ x.1.card ∧ x.1.card ≤ r) ∧ x.2.2.2.2 < LL r ∧
      x.2.1 ∈ x.1 ∧ x.2.2.1 ∈ x.1 ∧ ρ x.1 x.2.2.1 < ρ x.1 x.2.1 ∧
      x.2.2.2.1 ⊆ (x.1.erase x.2.1).erase x.2.2.1 := by
  simp [insts, games, mem_filter, mem_product]
  tauto

noncomputable def hOfT (N : ℕ) (x : Tup n) : ℕ := hOf P N x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

theorem memU_iff (S : Finset (Fin n)) (hS : S.card ≤ r) (i j : Fin n) (hi : i ∈ S)
    (hj : j ∈ S) (U : Finset (Fin n)) (hU : U ⊆ (S.erase i).erase j) (v : Fin n)
    (hv : v ∈ (S.erase i).erase j) :
    v ∈ U ↔ piU S i j U ⟨rk S v, lt_of_lt_of_le (rk_lt (mem_of_mem_erase (mem_of_mem_erase hv))) hS⟩
      < piU S i j U ⟨rk S i, lt_of_lt_of_le (rk_lt hi) hS⟩ := by
  have hvS := mem_of_mem_erase (mem_of_mem_erase hv)
  have hvj := ne_of_mem_erase hv
  have hvi := ne_of_mem_erase (mem_of_mem_erase hv)
  have hU' : ∀ u ∈ U, u ∈ S ∧ u ≠ i ∧ u ≠ j := by
    intro u hu
    have := hU hu
    simp only [mem_erase] at this
    exact ⟨this.2.2, this.2.1, this.1⟩
  have hnotU : ∀ w ∈ S, w ∉ U → ¬ ∃ u ∈ U, rk S u = rk S w := by
    rintro w hw hwU ⟨u, hu, h⟩
    exact hwU (rk_inj (hU' u hu).1 hw h ▸ hu)
  have hiU : i ∉ U := fun h => (hU' i h).2.1 rfl
  have cati : 1 ≤ cat S i j U ⟨rk S i, lt_of_lt_of_le (rk_lt hi) hS⟩ ∧
      cat S i j U ⟨rk S i, lt_of_lt_of_le (rk_lt hi) hS⟩ ≤ 2 := by
    unfold cat; rw [if_neg (hnotU i hi hiU), if_pos rfl]; split_ifs <;> omega
  rw [Fin.lt_def]
  unfold piU
  rw [show ∀ a b : Fin r, ((rankPerm (catKey S i j U) (catKey_inj S i j U) a : ℕ) <
      rankPerm (catKey S i j U) (catKey_inj S i j U) b) ↔ catKey S i j U a < catKey S i j U b from
      fun a b => by rw [← Fin.lt_def]; exact rankPerm_lt_iff _ _ a b]
  unfold catKey
  rw [lex_lt_iff (Fin.isLt _) (Fin.isLt _)]
  constructor
  · intro hvU
    left
    have : cat S i j U ⟨rk S v, lt_of_lt_of_le (rk_lt hvS) hS⟩ = 0 := by
      unfold cat; rw [if_pos ⟨v, hvU, rfl⟩]
    omega
  · intro h
    by_contra hvU
    have : cat S i j U ⟨rk S v, lt_of_lt_of_le (rk_lt hvS) hS⟩ = 3 := by
      unfold cat
      rw [if_neg (hnotU v hvS hvU), if_neg (fun h => hvi (rk_inj hvS hi h)),
        if_neg (fun h => hvj (rk_inj hvS hj h))]
    omega

theorem hOfT_spec (N : ℕ) (hr : 2 ≤ r) (hNbig : LL r * (JeffriesHypertournaments.CC r * blockLen r K) ≤ N)
    {ρ : Finset (Fin n) → Fin n → ℕ} {x : Tup n} (hx : x ∈ insts n r ρ) :
    hOfT P N x / N = x.2.2.2.2 + 1 ∧
      hOfT P N x % N / (x.2.2.2.2 + 1) / blockLen r K = pIdx r x.1 x.2.1 x.2.2.1 ∧
      hOfT P N x % N / (x.2.2.2.2 + 1) % blockLen r K = zU P x.1 x.2.1 x.2.2.1 x.2.2.2.1 ∧
      hOfT P N x < N * (LL r + 1) := by
  rw [mem_insts] at hx
  obtain ⟨⟨_, hS⟩, hl, hi, hj, _, _⟩ := hx
  have := desig_decode (blockLen r K) (JeffriesHypertournaments.CC r) N (x.2.2.2.2 + 1) (pIdx r x.1 x.2.1 x.2.2.1)
    (zU P x.1 x.2.1 x.2.2.1 x.2.2.2.1) blockLen_pos (by omega) (zU_lt P hr _ _ _ _)
    (pIdx_lt hS hi hj) (le_trans (Nat.mul_le_mul_right _ (by omega)) hNbig)
  refine ⟨this.1, this.2.1, this.2.2.1, lt_of_lt_of_le this.2.2.2 ?_⟩
  exact Nat.mul_le_mul_left _ (by omega)

theorem hOfT_inj (N : ℕ) (hr : 2 ≤ r) (hNbig : LL r * (JeffriesHypertournaments.CC r * blockLen r K) ≤ N)
    (ρ : Finset (Fin n) → Fin n → ℕ) : Set.InjOn (hOfT P N) ↑(insts n r ρ) := by
  intro x hx y hy hxy
  have hx' := mem_insts.1 hx
  have hy' := mem_insts.1 hy
  have sx := hOfT_spec P N hr hNbig hx
  have sy := hOfT_spec P N hr hNbig hy
  rw [hxy] at sx
  have hl : x.2.2.2.2 = y.2.2.2.2 := by have := sx.1.symm.trans sy.1; omega
  rw [hl] at sx
  have hp : pIdx r x.1 x.2.1 x.2.2.1 = pIdx r y.1 y.2.1 y.2.2.1 := sx.2.1.symm.trans sy.2.1
  have hz : zU P x.1 x.2.1 x.2.2.1 x.2.2.2.1 = zU P y.1 y.2.1 y.2.2.1 y.2.2.2.1 :=
    sx.2.2.1.symm.trans sy.2.2.1
  unfold zU at hz
  have hz' := (Fintype.equivFin (Fam r K)).injective (Fin.ext hz)
  simp only [Prod.mk.injEq] at hz'
  have hS : x.1 = y.1 := cS_inj P hx'.1.2 hy'.1.2 hz'.1
  obtain ⟨S, i, j, U, l⟩ := x
  obtain ⟨S', i', j', U', l'⟩ := y
  simp only at hS hl hp hz' hx' hy'
  subst hS hl
  have hd := pIdx_div hx'.1.2 hx'.2.2.1 hx'.2.2.2.1
  have hd' := pIdx_div hy'.1.2 hy'.2.2.1 hy'.2.2.2.1
  rw [hp] at hd
  have hii : i = i' := rk_inj hx'.2.2.1 hy'.2.2.1 (hd.1.symm.trans hd'.1)
  have hjj : j = j' := rk_inj hx'.2.2.2.1 hy'.2.2.2.1 (hd.2.symm.trans hd'.2)
  subst hii hjj
  have hUU : U = U' := by
    ext v
    by_cases hv : v ∈ (S.erase i).erase j
    · rw [memU_iff S hx'.1.2 i j hx'.2.2.1 hx'.2.2.2.1 U hx'.2.2.2.2.2 v hv,
        memU_iff S hx'.1.2 i j hx'.2.2.1 hx'.2.2.2.1 U' hy'.2.2.2.2.2 v hv, hz'.2]
    · exact ⟨fun h => absurd (hx'.2.2.2.2.2 h) hv, fun h => absurd (hy'.2.2.2.2.2 h) hv⟩
  rw [hUU]

/-- The final order key of layer `h`: the baseline, with the two players of a switch
interchanged at every switching layer. -/
noncomputable def finalKey (N : ℕ) (ρ : Finset (Fin n) → Fin n → ℕ) (h : ℕ) : Fin n → ℕ := by
  classical
  exact if hh : ∃ x ∈ insts n r ρ, hOfT P N x = h then
    (fun v => baseKey P N h (Equiv.swap hh.choose.2.1 hh.choose.2.2.1 v))
  else baseKey P N h

theorem finalKey_inj (N : ℕ) (ρ : Finset (Fin n) → Fin n → ℕ) (h : ℕ) :
    Function.Injective (finalKey P N ρ h) := by
  unfold finalKey
  split_ifs
  · exact (baseKey_inj P N h).comp (Equiv.injective _)
  · exact baseKey_inj P N h

theorem finalKey_of_mem (N : ℕ) (hr : 2 ≤ r) (hNbig : LL r * (JeffriesHypertournaments.CC r * blockLen r K) ≤ N)
    (ρ : Finset (Fin n) → Fin n → ℕ) (x : Tup n) (hx : x ∈ insts n r ρ) :
    finalKey P N ρ (hOfT P N x) = fun v => baseKey P N (hOfT P N x) (Equiv.swap x.2.1 x.2.2.1 v) := by
  classical
  have hh : ∃ y ∈ insts n r ρ, hOfT P N y = hOfT P N x := ⟨x, hx, rfl⟩
  have hc := hh.choose_spec
  have heq : hh.choose = x := hOfT_inj P N hr hNbig ρ hc.1 hx hc.2
  unfold finalKey
  rw [dif_pos hh]
  simp only [heq]

theorem finalKey_of_not (N : ℕ) (ρ : Finset (Fin n) → Fin n → ℕ) (h : ℕ)
    (hh : ¬ ∃ x ∈ insts n r ρ, hOfT P N x = h) : finalKey P N ρ h = baseKey P N h := by
  classical
  unfold finalKey
  rw [dif_neg hh]

end Switches

/-! ## The effect of all switches, and the final scores -/

section Scores

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n r : ℕ} (P : Setup n r K)

/-- Inclusion--exclusion over the prefix sets. -/
theorem incl_excl (B R : Finset (Fin n)) :
    ∑ U ∈ R.powerset, (-1 : ℤ) ^ (R.card - U.card) * ∏ v ∈ B, (if v ∈ U then (1 : ℤ) else 0)
      = if B = R then 1 else 0 := by
  by_cases hBR : B ⊆ R
  · have hprod := prod_add (fun _ => (1 : ℤ)) (fun v => -(if v ∈ B then (0 : ℤ) else 1)) R
    have hl : ∏ v ∈ R, ((1 : ℤ) + -(if v ∈ B then (0 : ℤ) else 1)) = if B = R then 1 else 0 := by
      rw [show (∏ v ∈ R, ((1 : ℤ) + -(if v ∈ B then (0 : ℤ) else 1)))
          = ∏ v ∈ R, (if v ∈ B then (1 : ℤ) else 0) from
          prod_congr rfl (fun v _ => by split_ifs <;> simp), prod_boole]
      by_cases h : B = R
      · subst h; simp
      · rw [if_neg h, if_neg]
        intro hall
        exact h (Subset.antisymm hBR (fun v hv => hall v hv))
    rw [← hl, hprod]
    refine sum_congr rfl fun U hU => ?_
    have hUR := mem_powerset.1 hU
    rw [prod_const_one, one_mul, prod_neg, card_sdiff_of_subset hUR, prod_boole]
    have e : ∏ x ∈ R \ U, (if x ∈ B then (0 : ℤ) else 1)
        = ∏ x ∈ R \ U, (if x ∉ B then (1 : ℤ) else 0) :=
      prod_congr rfl (fun x _ => by split_ifs <;> simp_all)
    rw [e, prod_boole]
    congr 1
    have : (∀ v ∈ R \ U, ¬ (v ∈ B)) ↔ ∀ v ∈ B, v ∈ U := by
      constructor
      · intro h v hv
        by_contra hvU
        exact h v (mem_sdiff.2 ⟨hBR hv, hvU⟩) hv
      · intro h v hv hvB
        exact (mem_sdiff.1 hv).2 (h v hvB)
    by_cases h : ∀ v ∈ B, v ∈ U
    · rw [if_pos h, if_pos (this.2 h)]
    · rw [if_neg h, if_neg (fun h' => h (this.1 h'))]
  · rw [if_neg (fun h => hBR (by rw [h]))]
    refine sum_eq_zero fun U hU => ?_
    obtain ⟨v, hvB, hvR⟩ := not_subset.1 hBR
    have : v ∉ U := fun h => hvR (mem_powerset.1 hU h)
    rw [prod_eq_zero hvB (by simp [this]), mul_zero]

end Scores

section Scores2

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n r : ℕ} (P : Setup n r K)

/-- The integer sign `ε_U = (-1)^{|R|-|U|}`. -/
def epsZ (S : Finset (Fin n)) (i j : Fin n) (U : Finset (Fin n)) : ℤ :=
  if epsE S i j U then 1 else -1

theorem epsZ_eq (S : Finset (Fin n)) (i j : Fin n) (U : Finset (Fin n)) :
    epsZ S i j U = (-1) ^ (((S.erase i).erase j).card - U.card) := by
  unfold epsZ
  by_cases h : epsE S i j U
  · rw [if_pos h]
    have heven : Even (((S.erase i).erase j).card - U.card) := h
    rw [heven.neg_one_pow]
  · rw [if_neg h]
    have hodd : Odd (((S.erase i).erase j).card - U.card) :=
      Nat.not_even_iff_odd.1 (by simpa [epsE] using h)
    rw [hodd.neg_one_pow]

/-- The contribution of one switch to the score of `w` in the game `T`. -/
noncomputable def Eterm (N : ℕ) (T : Finset (Fin n)) (w : Fin n) (S : Finset (Fin n)) (i j : Fin n)
    (U : Finset (Fin n)) (l : ℕ) : ℤ :=
  (if i ∈ T ∧ j ∈ T then ((if w = i then 1 else 0) - (if w = j then 1 else 0)) else 0) *
    epsZ S i j U *
    (lam r (l + 1) * ∏ v ∈ (T.erase i).erase j,
      (((l + 1 : ℕ) : ℤ) * ((zU P S i j U + blockLen r K * pIdx r S i j + N : ℕ) : ℤ) +
        if v ∈ U then 1 else 0))

theorem delta_inst (N : ℕ) (hr : 2 ≤ r) (hNbig : LL r * (JeffriesHypertournaments.CC r * blockLen r K) ≤ N)
    (ρ : Finset (Fin n) → Fin n → ℕ) (x : Tup n) (hx : x ∈ insts n r ρ)
    (T : Finset (Fin n)) (w : Fin n) (hw : w ∈ T) :
    (contrib (finalKey P N ρ (hOfT P N x)) (hOfT P N x) T w : ℤ)
        - contrib (baseKey P N (hOfT P N x)) (hOfT P N x) T w
      = Eterm P N T w x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have hx' := mem_insts.1 hx
  obtain ⟨S, i, j, U, l⟩ := x
  simp only at hx' ⊢
  obtain ⟨⟨_, hS⟩, hl, hi, hj, hρ, hU⟩ := hx'
  have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ hρ
  rw [finalKey_of_mem P N hr hNbig ρ _ hx]
  obtain ⟨hadj, hpre, hori⟩ := switch_config P N hr hNbig S hS i j hi hj hij U hU l hl
  set κ := baseKey P N (hOfT P N (S, i, j, U, l))
  have hκ : κ = baseKey P N (hOf P N S i j U l) := rfl
  rw [contrib_swap_diff κ (baseKey_inj P N _) i j hij (by rw [hκ]; exact hadj) _ T w hw]
  have hprod : ∏ v ∈ (T.erase i).erase j, (((hOfT P N (S, i, j, U, l) : ℕ) : ℤ) +
        if κ v < κ i then 1 else 0)
      = ∏ v ∈ (T.erase i).erase j,
        (((l + 1 : ℕ) : ℤ) * ((zU P S i j U + blockLen r K * pIdx r S i j + N : ℕ) : ℤ) +
          if v ∈ U then 1 else 0) := by
    refine prod_congr rfl fun v hv => ?_
    have hvj := ne_of_mem_erase hv
    have hvi := ne_of_mem_erase (mem_of_mem_erase hv)
    congr 1
    · simp only [hOfT, hOf]; push_cast; ring
    · rw [hκ]; simp only [hpre v hvi hvj]
  rw [hprod, show (if κ i < κ j then (1 : ℤ) else -1) = lam r (l + 1) * epsZ S i j U from by
    rw [hκ]; exact hori]
  unfold Eterm
  by_cases hT : i ∈ T ∧ j ∈ T
  · rw [if_pos hT, if_pos hT]
    by_cases hwi : w = i
    · subst hwi; rw [if_pos rfl, if_pos rfl, if_neg hij]; ring
    · rw [if_neg hwi, if_neg hwi]
      by_cases hwj : w = j
      · rw [if_pos hwj, if_pos hwj]; ring
      · rw [if_neg hwj, if_neg hwj]; ring
  · rw [if_neg hT, if_neg hT]; ring

theorem sum_cond {ι : Type*} (s : Finset ι) (c : Prop) [Decidable c] (f : ι → ℤ) :
    (∑ x ∈ s, if c then f x else 0) = if c then ∑ x ∈ s, f x else 0 := by
  split_ifs <;> simp

/-- Summing the switches of one ordered pair over the scales and the prefix sets. -/
theorem sum_U_l (N : ℕ) (hr : 2 ≤ r) (T : Finset (Fin n)) (hT : T ∈ games n r) (w : Fin n)
    (S : Finset (Fin n)) (i j : Fin n) (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
    ∑ U : Finset (Fin n), ∑ l ∈ range (LL r),
        (if U ⊆ (S.erase i).erase j then Eterm P N T w S i j U l else 0)
      = if T = S then
          (if i ∈ T ∧ j ∈ T then ((if w = i then 1 else 0) - (if w = j then 1 else 0)) else 0)
        else 0 := by
  have hTc := (mem_filter.1 hT).2
  set g : ℤ := if i ∈ T ∧ j ∈ T then ((if w = i then 1 else 0) - (if w = j then 1 else 0)) else 0
  have hl : ∀ U : Finset (Fin n), ∑ l ∈ range (LL r), Eterm P N T w S i j U l
      = g * epsZ S i j U * ∏ v ∈ (T.erase i).erase j, (if v ∈ U then (1 : ℤ) else 0) := by
    intro U
    unfold Eterm
    rw [← mul_sum]
    by_cases hT' : i ∈ T ∧ j ∈ T
    · congr 1
      have hB : ((T.erase i).erase j).card < r - 1 := by
        rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hij, hT'.2⟩), card_erase_of_mem hT'.1]
        omega
      exact sum_lam_prod (r - 1) _ hB _ _
    · simp only [g, if_neg hT', zero_mul]
  simp_rw [sum_cond, hl]
  rw [← sum_filter, show (univ.filter fun U : Finset (Fin n) => U ⊆ (S.erase i).erase j)
      = ((S.erase i).erase j).powerset by ext U; simp]
  simp_rw [mul_assoc]
  rw [← mul_sum]
  simp_rw [epsZ_eq]
  rw [incl_excl]
  by_cases hT' : i ∈ T ∧ j ∈ T
  · have : ((T.erase i).erase j = (S.erase i).erase j) ↔ T = S := by
      constructor
      · intro h
        ext v
        by_cases hvi : v = i
        · subst hvi; simp [hi, hT'.1]
        · by_cases hvj : v = j
          · subst hvj; simp [hj, hT'.2]
          · have := congrArg (v ∈ ·) h
            simpa [hvi, hvj] using this
      · rintro rfl; rfl
    by_cases hTS : T = S
    · rw [if_pos (this.2 hTS), if_pos hTS, mul_one]
    · rw [if_neg (fun h => hTS (this.1 h)), if_neg hTS, mul_zero]
  · simp only [g, if_neg hT', zero_mul, ite_self]

/-- **Net effect of all switches** on the score of `w` in the game `T`. -/
theorem sum_Eterm (N : ℕ) (hr : 2 ≤ r) (ρ : Finset (Fin n) → Fin n → ℕ) (T : Finset (Fin n))
    (hT : T ∈ games n r) (w : Fin n) :
    ∑ x ∈ insts n r ρ, Eterm P N T w x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
      = ∑ i ∈ T, ∑ j ∈ T, (if ρ T j < ρ T i then
          ((if w = i then 1 else 0) - (if w = j then 1 else 0) : ℤ) else 0) := by
  unfold insts
  rw [sum_filter]
  simp only [sum_product]
  have hstep : ∀ S ∈ games n r, ∀ i j : Fin n,
      (∑ U : Finset (Fin n), ∑ l ∈ range (LL r),
        if (i ∈ S ∧ j ∈ S ∧ ρ S j < ρ S i ∧ U ⊆ (S.erase i).erase j) then
          Eterm P N T w S i j U l else 0)
      = if i ∈ S ∧ j ∈ S ∧ ρ S j < ρ S i then
          (if T = S then
            (if i ∈ T ∧ j ∈ T then ((if w = i then 1 else 0) - (if w = j then 1 else 0)) else 0)
          else 0) else 0 := by
    intro S hS i j
    by_cases hc : i ∈ S ∧ j ∈ S ∧ ρ S j < ρ S i
    · rw [if_pos hc]
      have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ hc.2.2
      rw [← sum_U_l P N hr T hT w S i j hc.1 hc.2.1 hij]
      refine sum_congr rfl fun U _ => sum_congr rfl fun l _ => ?_
      by_cases hU : U ⊆ (S.erase i).erase j
      · rw [if_pos ⟨hc.1, hc.2.1, hc.2.2, hU⟩, if_pos hU]
      · rw [if_neg (fun h => hU h.2.2.2), if_neg hU]
    · rw [if_neg hc]
      refine sum_eq_zero fun U _ => sum_eq_zero fun l _ => ?_
      rw [if_neg (fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩)]
  rw [sum_congr rfl (fun S hS => sum_congr rfl (fun i _ => sum_congr rfl
    (fun j _ => hstep S hS i j)))]
  rw [sum_eq_single T]
  · simp only [ite_true]
    have e1 : ∀ i j : Fin n, (if i ∈ T ∧ j ∈ T ∧ ρ T j < ρ T i then
        (if i ∈ T ∧ j ∈ T then ((if w = i then 1 else 0) - (if w = j then 1 else 0) : ℤ) else 0)
        else 0) = if i ∈ T then (if j ∈ T then (if ρ T j < ρ T i then
          ((if w = i then 1 else 0) - (if w = j then 1 else 0) : ℤ) else 0) else 0) else 0 := by
      intro i j
      by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp [hi, hj]
    simp_rw [e1, sum_cond]
    rw [sum_ite_mem, univ_inter]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_ite_mem, univ_inter]
  · intro S _ hST
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    simp [Ne.symm hST]
  · intro h; exact absurd hT h

end Scores2

section Final

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n r : ℕ} (P : Setup n r K)

/-- Net change `δ(T, w)` produced by the switches of the game `T`. -/
def delta (ρ : Finset (Fin n) → Fin n → ℕ) (T : Finset (Fin n)) (w : Fin n) : ℤ :=
  ∑ i ∈ T, ∑ j ∈ T, (if ρ T j < ρ T i then
    ((if w = i then 1 else 0) - (if w = j then 1 else 0) : ℤ) else 0)

theorem delta_eq (ρ : Finset (Fin n) → Fin n → ℕ) (T : Finset (Fin n)) (w : Fin n) (hw : w ∈ T) :
    delta ρ T w = ((T.filter (fun j => ρ T j < ρ T w)).card : ℤ)
      - (T.filter (fun i => ρ T w < ρ T i)).card := by
  unfold delta
  have e : ∀ i j : Fin n, (if ρ T j < ρ T i then
      ((if w = i then 1 else 0) - (if w = j then 1 else 0) : ℤ) else 0)
      = (if w = i then (if ρ T j < ρ T i then (1 : ℤ) else 0) else 0)
        - (if w = j then (if ρ T j < ρ T i then (1 : ℤ) else 0) else 0) := by
    intro i j; split_ifs <;> simp
  simp_rw [e, sum_sub_distrib, sum_cond]
  rw [sum_ite_eq T w, if_pos hw, sum_boole]
  congr 1
  rw [sum_congr rfl (fun i _ => sum_ite_eq T w _), sum_congr rfl (fun i _ => if_pos hw),
    sum_boole]

theorem sum_delta (ρ : Finset (Fin n) → Fin n → ℕ) (T : Finset (Fin n)) :
    ∑ w ∈ T, delta ρ T w = 0 := by
  unfold delta
  rw [sum_comm]
  refine sum_eq_zero fun i hi => ?_
  rw [sum_comm]
  refine sum_eq_zero fun j hj => ?_
  rw [sum_cond]
  split_ifs
  · rw [sum_sub_distrib]; simp [sum_ite_eq', hi, hj]
  · rfl

theorem score_final_eq (N : ℕ) (hr : 2 ≤ r) (hNbig : LL r * (JeffriesHypertournaments.CC r * blockLen r K) ≤ N)
    (ρ : Finset (Fin n) → Fin n → ℕ) (T : Finset (Fin n)) (hT : T ∈ games n r) (w : Fin n)
    (hw : w ∈ T) :
    ∑ h ∈ range (N * (LL r + 1)), (contrib (finalKey P N ρ h) h T w : ℤ)
      = ∑ h ∈ range (N * (LL r + 1)), (contrib (baseKey P N h) h T w : ℤ) + delta ρ T w := by
  rw [← sub_eq_iff_eq_add', ← sum_sub_distrib]
  rw [← sum_subset (s₁ := (insts n r ρ).image (hOfT P N))]
  · rw [sum_image (hOfT_inj P N hr hNbig ρ)]
    rw [sum_congr rfl (fun x hx => delta_inst P N hr hNbig ρ x hx T w hw)]
    exact sum_Eterm P N hr ρ T hT w
  · intro h hh
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hh
    exact mem_range.2 (hOfT_spec P N hr hNbig hx).2.2.2
  · intro h _ hnot
    rw [finalKey_of_not P N ρ h (fun ⟨x, hx, hxh⟩ => hnot (mem_image.2 ⟨x, hx, hxh⟩)), sub_self]

/-- Expansion of the baseline score: it depends on `w ∈ T` only through `|T|`. -/
theorem base_expand (N : ℕ) (hr : 2 ≤ r) (hDN : blockLen r K ∣ N)
    (hNbig : LL r * (JeffriesHypertournaments.CC r * blockLen r K) ≤ N) (T : Finset (Fin n)) (hT : T ∈ games n r)
    (w : Fin n) (hw : w ∈ T) :
    ∑ h ∈ range (N * (LL r + 1)), (contrib (baseKey P N h) h T w : ℤ)
      = ∑ t ∈ (T.erase w).powerset,
          (∑ h ∈ range (N * (LL r + 1)), (h : ℤ) ^ ((T.erase w).card - t.card)) / (t.card + 1) := by
  have hTc := (mem_filter.1 hT).2
  have e1 : ∀ h, (contrib (baseKey P N h) h T w : ℤ)
      = ∑ t ∈ (T.erase w).powerset,
          (if isLast (baseKey P N h) (insert w t) w then (h : ℤ) ^ ((T.erase w).card - t.card)
            else 0) := by
    intro h
    unfold contrib
    push_cast
    rw [show (∏ v ∈ T.erase w, ((h : ℤ) + if baseKey P N h v < baseKey P N h w then 1 else 0))
        = ∏ v ∈ T.erase w, ((if baseKey P N h v < baseKey P N h w then (1 : ℤ) else 0) + (h : ℤ))
        from prod_congr rfl (fun v _ => add_comm _ _), prod_add]
    refine sum_congr rfl fun t ht => ?_
    have htw := mem_powerset.1 ht
    rw [prod_boole, prod_const, card_sdiff_of_subset htw]
    have hiff : (∀ v ∈ t, baseKey P N h v < baseKey P N h w) ↔
        isLast (baseKey P N h) (insert w t) w := by
      unfold isLast
      constructor
      · intro hh v hv hvw
        rcases mem_insert.1 hv with rfl | hv'
        · exact absurd rfl hvw
        · exact hh v hv'
      · intro hh v hv
        exact hh v (mem_insert_of_mem hv) (ne_of_mem_erase (htw hv))
    by_cases hl : isLast (baseKey P N h) (insert w t) w
    · rw [if_pos (hiff.2 hl), if_pos hl, one_mul]
    · rw [if_neg (fun h' => hl (hiff.1 h')), if_neg hl, zero_mul]
  rw [sum_congr rfl (fun h _ => e1 h), sum_comm]
  refine sum_congr rfl fun t ht => ?_
  have htw := mem_powerset.1 ht
  have hwt : w ∉ t := fun h => (mem_erase.1 (htw h)).1 rfl
  have hcardA : (insert w t).card = t.card + 1 := card_insert_of_notMem hwt
  have hct : t.card ≤ (T.erase w).card := card_le_card htw
  have hTe : (T.erase w).card = T.card - 1 := card_erase_of_mem hw
  apply Int.eq_ediv_of_mul_eq_right (by positivity)
  rcases Nat.eq_zero_or_pos t.card with h0 | hpos
  · rw [card_eq_zero.1 h0]
    simp only [card_empty, Nat.cast_zero, zero_add, one_mul, Nat.sub_zero]
    refine sum_congr rfl fun h _ => ?_
    have : isLast (baseKey P N h) (insert w ∅) w := by
      intro v hv hvw; simp at hv; exact absurd hv hvw
    rw [if_pos this]
  · have hb := baseline_balance P N hr hDN hNbig (insert w t) (by omega) (by omega) w
      (mem_insert_self w t) ((T.erase w).card - t.card) (by omega)
    rw [hcardA] at hb
    push_cast at hb
    exact hb

theorem base_sym (N : ℕ) (hr : 2 ≤ r) (hDN : blockLen r K ∣ N)
    (hNbig : LL r * (JeffriesHypertournaments.CC r * blockLen r K) ≤ N) (T : Finset (Fin n)) (hT : T ∈ games n r)
    (w w' : Fin n) (hw : w ∈ T) (hw' : w' ∈ T) :
    ∑ h ∈ range (N * (LL r + 1)), (contrib (baseKey P N h) h T w : ℤ)
      = ∑ h ∈ range (N * (LL r + 1)), (contrib (baseKey P N h) h T w' : ℤ) := by
  rw [base_expand P N hr hDN hNbig T hT w hw, base_expand P N hr hDN hNbig T hT w' hw']
  have hc : (T.erase w).card = (T.erase w').card := by
    rw [card_erase_of_mem hw, card_erase_of_mem hw']
  set W : ℕ → ℤ := fun u => (∑ h ∈ range (N * (LL r + 1)), (h : ℤ) ^ ((T.erase w).card - u)) /
    (u + 1) with hW
  have e1 : ∀ t ∈ (T.erase w).powerset,
      (∑ h ∈ range (N * (LL r + 1)), (h : ℤ) ^ ((T.erase w).card - t.card)) / (t.card + 1)
        = W t.card := fun t _ => rfl
  have e2 : ∀ t ∈ (T.erase w').powerset,
      (∑ h ∈ range (N * (LL r + 1)), (h : ℤ) ^ ((T.erase w').card - t.card)) / (t.card + 1)
        = W t.card := fun t _ => by rw [hW, hc]
  rw [sum_congr rfl e1, sum_congr rfl e2, sum_powerset_apply_card, sum_powerset_apply_card, hc]

/-- **Core theorem** for a fixed field: the exact win counts of the constructed dice. -/
theorem core_exact (N : ℕ) (hr : 2 ≤ r) (hDN : blockLen r K ∣ N)
    (hNbig : LL r * (JeffriesHypertournaments.CC r * blockLen r K) ≤ N) (ρ : Finset (Fin n) → Fin n → ℕ)
    (T : Finset (Fin n)) (hT : T ∈ games n r) (w : Fin n) (hw : w ∈ T) :
    (wins (fun v (a : Fin (N * (LL r + 1))) => labN (finalKey P N ρ) v a) T w : ℤ) * T.card
      = ((N * (LL r + 1) : ℕ) : ℤ) ^ T.card
        + T.card * (((T.filter (fun j => ρ T j < ρ T w)).card : ℤ)
          - (T.filter (fun i => ρ T w < ρ T i)).card) := by
  set F := N * (LL r + 1)
  set lab : Fin n → Fin F → ℕ := fun v a => labN (finalKey P N ρ) v a
  set B := ∑ h ∈ range F, (contrib (baseKey P N h) h T w : ℤ)
  have hwin : ∀ w' ∈ T, (wins lab T w' : ℤ) = B + delta ρ T w' := by
    intro w' hw'
    rw [wins_eq_sum (finalKey P N ρ) T w' hw']
    push_cast
    rw [score_final_eq P N hr hNbig ρ T hT w' hw', base_sym P N hr hDN hNbig T hT w' w hw' hw]
  have hsum := sum_wins lab (fun v a w b h => (labN_inj _ (finalKey_inj P N ρ) v w a b h).1) T
    ⟨w, hw⟩
  have hsumZ : ∑ w' ∈ T, (wins lab T w' : ℤ) = (F : ℤ) ^ T.card := by exact_mod_cast hsum
  rw [sum_congr rfl hwin, sum_add_distrib, sum_delta, add_zero, sum_const, nsmul_eq_mul] at hsumZ
  rw [hwin w hw, ← delta_eq ρ T w hw, ← hsumZ]
  ring

end Final

/-! ## The face count `g(r) n!` -/

theorem two_pow_mul_factorial_dvd (m : ℕ) : 2 ^ m * m.factorial ∣ (2 * m).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
      pow_succ, Nat.factorial_succ]
    have : 2 ^ m * 2 * ((m + 1) * m.factorial)
        = (2 ^ m * m.factorial) * (2 * (m + 1)) := by ring
    rw [this, show (2 * m + 1 + 1) * ((2 * m + 1) * (2 * m).factorial)
        = (2 * m).factorial * (2 * (m + 1) * (2 * m + 1)) by ring]
    exact Nat.mul_dvd_mul ih (Dvd.intro _ rfl)

theorem two_pow_half_dvd_factorial (n : ℕ) : 2 ^ (n / 2) ∣ n.factorial :=
  (Dvd.intro _ rfl).trans ((two_pow_mul_factorial_dvd (n / 2)).trans
    (Nat.factorial_dvd_factorial (by omega)))

theorem sq_le_two_pow (a : ℕ) (ha : 4 ≤ a) : a ^ 2 ≤ 2 ^ a := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ a ha ih =>
    have : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; ring
    rw [this]
    nlinarith

/-- The exponent of two in the factorial beats `a(n) * E` up to a constant `8E^2`. -/
theorem two_pow_dvd (E n : ℕ) (hn : n ≠ 0) :
    2 ^ ((Nat.log 2 n + 1) * E) ∣ 2 ^ (8 * E ^ 2) * n.factorial := by
  obtain ⟨a, ha_def⟩ : ∃ a, a = Nat.log 2 n + 1 := ⟨_, rfl⟩
  rw [← ha_def]
  have h1 : 2 ^ (a - 1) ≤ n := by
    rw [ha_def, Nat.add_sub_cancel]; exact Nat.pow_log_le_self 2 hn
  by_cases ha : a ≤ 4 * E + 4
  · refine Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 ?_) _
    rcases Nat.eq_zero_or_pos E with hE | hE
    · subst hE; simp
    · nlinarith
  · push Not at ha
    refine Dvd.dvd.mul_left ((Nat.pow_dvd_pow 2 ?_).trans (two_pow_half_dvd_factorial n)) _
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
    have h2 : (b + 2) ^ 2 ≤ 2 ^ (b + 2) := sq_le_two_pow (b + 2) (by omega)
    have h3 : 2 ^ (b + 2) = 4 * 2 ^ b := by rw [pow_add]; ring
    have h4 : 2 ^ (b + 2 - 1) = 2 * 2 ^ b := by
      rw [show b + 2 - 1 = b + 1 by omega, pow_succ]; ring
    rw [h4] at h1
    have h5 : 4 * ((b + 2) * E) ≤ (b + 2) ^ 2 := by nlinarith
    have : (b + 2) * E ≤ 2 ^ b := by omega
    omega

section Main

/-- A (noncomputable) enumeration of the Galois field `GF(2^a)`. -/
noncomputable scoped instance gfFintype (a : ℕ) : Fintype (GaloisField 2 a) := Fintype.ofFinite _

/-- Classical decidable equality on `GF(2^a)`. -/
noncomputable scoped instance gfDecEq (a : ℕ) : DecidableEq (GaloisField 2 a) := Classical.decEq _

theorem card_gf (a : ℕ) (ha : a ≠ 0) : Fintype.card (GaloisField 2 a) = 2 ^ a := by
  rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 a ha

/-- The field `GF(2^a)` with `2^a > n`, the players embedded as the nonzero elements numbered
`1, …, n`, and a numbering of the field starting with `0`. -/
noncomputable def fieldSetup (n r : ℕ) (hr : 1 ≤ r) : Setup n r (GaloisField 2 (Nat.log 2 n + 1)) :=
  have hnq : n < Fintype.card (GaloisField 2 (Nat.log 2 n + 1)) := by
    rw [card_gf _ (by omega)]; exact Nat.lt_pow_succ_log_self (by norm_num) n
  let e := Fintype.equivFin (GaloisField 2 (Nat.log 2 n + 1))
  let num : GaloisField 2 (Nat.log 2 n + 1) ≃ Fin (Fintype.card (GaloisField 2 (Nat.log 2 n + 1))) :=
    e.trans (Equiv.swap (e 0) ⟨0, by omega⟩)
  have hnum0 : (num 0 : ℕ) = 0 := by simp [num]
  { ι := fun v => num.symm ⟨v + 1, by omega⟩
    ι_inj := by
      intro v w h
      have := congrArg Fin.val (num.symm.injective h)
      exact Fin.ext (by simpa using this)
    ι_ne := by
      intro v h
      have := congrArg (fun x => (num x : ℕ)) h
      simp only [Equiv.apply_symm_apply] at this
      rw [hnum0] at this
      omega
    num := num
    num_zero := hnum0
    hr := hr }

/-- The face-count function `g(r)`. -/
def g (r : ℕ) : ℕ :=
  (LL r + 1) * (LL r * JeffriesHypertournaments.CC r * (r.factorial ^ (r - 1) * 2 ^ (8 * (r * (r - 1)) ^ 2)))

theorem blockLen_dvd (n r : ℕ) (hn : n ≠ 0) :
    blockLen r (GaloisField 2 (Nat.log 2 n + 1))
      ∣ r.factorial ^ (r - 1) * 2 ^ (8 * (r * (r - 1)) ^ 2) * n.factorial := by
  have e1 : blockLen r (GaloisField 2 (Nat.log 2 n + 1))
      = 2 ^ ((Nat.log 2 n + 1) * (r * (r - 1))) * r.factorial ^ (r - 1) := by
    unfold blockLen
    rw [famSize_eq, card_gf _ (by omega), mul_pow, ← pow_mul, ← pow_mul]
  rw [e1, mul_assoc, mul_comm (2 ^ _)]
  exact Nat.mul_dvd_mul_left _ (two_pow_dvd (r * (r - 1)) n hn)

/-- **Exact form of the main theorem.** For `r ≥ 2` and every family of rank functions
`ρ S` (one for every set `S` of `2` to `r` players; equal ranks mean a tie), there are dice
with `g(r) * n!` faces each, labelled by `1, …, n * g(r) * n!`, each label used once and
face `a` of every die labelled from the block `n*a+1, …, n*a+n`, such that in every game `S`
the number of winning tuples of `i ∈ S` is exactly
`F^s/s + #{j ∈ S : j ranked below i} - #{j ∈ S : j ranked above i}`. -/
theorem exists_dice_exact :
    ∃ g : ℕ → ℕ, ∀ n r : ℕ, 2 ≤ r → ∀ ρ : Finset (Fin n) → Fin n → ℕ,
      ∃ lab : Fin n → Fin (g r * n.factorial) → ℕ,
        (∀ v (a : Fin (g r * n.factorial)), n * (a : ℕ) + 1 ≤ lab v a ∧ lab v a ≤ n * (a : ℕ) + n) ∧
        (∀ v (a : Fin (g r * n.factorial)) w b, lab v a = lab w b → v = w ∧ a = b) ∧
        ∀ S : Finset (Fin n), 2 ≤ S.card → S.card ≤ r → ∀ i ∈ S,
          (wins lab S i : ℤ) * S.card
            = ((g r * n.factorial : ℕ) : ℤ) ^ S.card
              + S.card * (((S.filter (fun j => ρ S j < ρ S i)).card : ℤ)
                - (S.filter (fun j => ρ S i < ρ S j)).card) := by
  refine ⟨g, fun n r hr ρ => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- no players: there is no game
    refine ⟨fun v => v.elim0, fun v => v.elim0, fun v => v.elim0, fun S h2 _ => ?_⟩
    have : S = ∅ := Subsingleton.elim _ _
    subst this; simp at h2
  set P := fieldSetup n r (by omega)
  set M := r.factorial ^ (r - 1) * 2 ^ (8 * (r * (r - 1)) ^ 2) * n.factorial
  set N := LL r * JeffriesHypertournaments.CC r * M
  have hdvd := blockLen_dvd n r (by omega)
  have hMpos : 0 < M := by positivity
  have hDN : blockLen r (GaloisField 2 (Nat.log 2 n + 1)) ∣ N := Dvd.dvd.mul_left hdvd _
  have hNbig : LL r * (JeffriesHypertournaments.CC r * blockLen r (GaloisField 2 (Nat.log 2 n + 1))) ≤ N := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_of_dvd hMpos hdvd)
  have hF : g r * n.factorial = N * (LL r + 1) := by
    simp only [g, N, M]; ring
  rw [hF]
  refine ⟨fun v a => labN (finalKey P N ρ) v a, ?_, ?_, ?_⟩
  · intro v a
    have := pos_lt (finalKey P N ρ a) v
    simp only [labN]
    omega
  · intro v a w b h
    have := labN_inj _ (finalKey_inj P N ρ) v w a b h
    exact ⟨this.1, Fin.ext this.2⟩
  · intro S h2 hr' i hi
    exact core_exact P N hr hDN hNbig ρ S (mem_filter.2 ⟨mem_univ _, h2, hr'⟩) i hi

end Main

/-! ## The conjecture: strict monotonicity of the score in the prescribed rank -/

/-- The score shift `#below - #above` is monotone in the rank. -/
theorem shift_le {n : ℕ} (S : Finset (Fin n)) (ρ : Fin n → ℕ) (i j : Fin n) (h : ρ i ≤ ρ j) :
    ((S.filter (fun k => ρ k < ρ i)).card : ℤ) - (S.filter (fun k => ρ i < ρ k)).card
      ≤ ((S.filter (fun k => ρ k < ρ j)).card : ℤ) - (S.filter (fun k => ρ j < ρ k)).card := by
  have h1 : (S.filter (fun k => ρ k < ρ i)).card ≤ (S.filter (fun k => ρ k < ρ j)).card :=
    card_le_card fun k hk => by
      simp only [mem_filter] at hk ⊢; exact ⟨hk.1, by omega⟩
  have h2 : (S.filter (fun k => ρ j < ρ k)).card ≤ (S.filter (fun k => ρ i < ρ k)).card :=
    card_le_card fun k hk => by
      simp only [mem_filter] at hk ⊢; exact ⟨hk.1, by omega⟩
  omega

/-- The score shift is strictly monotone in the rank on members of `S`. -/
theorem shift_lt {n : ℕ} (S : Finset (Fin n)) (ρ : Fin n → ℕ) (i j : Fin n) (hi : i ∈ S)
    (h : ρ i < ρ j) :
    ((S.filter (fun k => ρ k < ρ i)).card : ℤ) - (S.filter (fun k => ρ i < ρ k)).card
      < ((S.filter (fun k => ρ k < ρ j)).card : ℤ) - (S.filter (fun k => ρ j < ρ k)).card := by
  have h1 : (S.filter (fun k => ρ k < ρ i)).card < (S.filter (fun k => ρ k < ρ j)).card := by
    refine card_lt_card ((ssubset_iff_of_subset fun k hk => ?_).2 ⟨i, ?_, ?_⟩)
    · simp only [mem_filter] at hk ⊢; exact ⟨hk.1, by omega⟩
    · simp only [mem_filter]; exact ⟨hi, h⟩
    · simp
  have h2 : (S.filter (fun k => ρ j < ρ k)).card ≤ (S.filter (fun k => ρ i < ρ k)).card :=
    card_le_card fun k hk => by
      simp only [mem_filter] at hk ⊢; exact ⟨hk.1, by omega⟩
  omega

theorem shift_lt_iff {n : ℕ} (S : Finset (Fin n)) (ρ : Fin n → ℕ) (i j : Fin n) (hi : i ∈ S) :
    ((S.filter (fun k => ρ k < ρ i)).card : ℤ) - (S.filter (fun k => ρ i < ρ k)).card
      < ((S.filter (fun k => ρ k < ρ j)).card : ℤ) - (S.filter (fun k => ρ j < ρ k)).card
      ↔ ρ i < ρ j := by
  refine ⟨fun h => ?_, shift_lt S ρ i j hi⟩
  by_contra h'
  exact absurd (shift_le S ρ j i (by omega)) (not_le.2 h)

/-- **Dice realizing rank prescriptions on all games of size `2..r`.** For every `r ≥ 2` there is
`g r` such that, for every `n` and every prescription of ranks `ρ S` on each set `S` of players,
there are `n` dice with `g r * n!` faces, distinct positive integer labels, and win counts on each
game `S` with `2 ≤ |S| ≤ r` ordered exactly as the prescribed ranks (equal rank means equal win
count). -/
theorem exists_dice_rank :
    ∃ g : ℕ → ℕ, ∀ n r : ℕ, 2 ≤ r → ∀ ρ : Finset (Fin n) → Fin n → ℕ,
      ∃ lab : Fin n → Fin (g r * n.factorial) → ℕ,
        (∀ v a, 0 < lab v a) ∧
        (∀ v a w b, lab v a = lab w b → v = w ∧ a = b) ∧
        ∀ S : Finset (Fin n), 2 ≤ S.card → S.card ≤ r → ∀ i ∈ S, ∀ j ∈ S,
          (wins lab S i < wins lab S j ↔ ρ S i < ρ S j) := by
  obtain ⟨g, hg⟩ := exists_dice_exact
  refine ⟨g, fun n r hr ρ => ?_⟩
  obtain ⟨lab, hbd, hinj, hform⟩ := hg n r hr ρ
  refine ⟨lab, fun v a => by have := (hbd v a).1; omega, hinj, fun S h2 hr' i hi j hj => ?_⟩
  have hs : (0 : ℤ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
  rw [← shift_lt_iff S (ρ S) i j hi]
  have ei := hform S h2 hr' i hi
  have ej := hform S h2 hr' j hj
  constructor
  · intro h
    have h' : (wins lab S i : ℤ) * S.card < (wins lab S j : ℤ) * S.card :=
      mul_lt_mul_of_pos_right (by exact_mod_cast h) hs
    rw [ei, ej] at h'
    have := lt_of_add_lt_add_left h'
    exact lt_of_mul_lt_mul_left this hs.le
  · intro h
    have h' : (wins lab S i : ℤ) * S.card < (wins lab S j : ℤ) * S.card := by
      rw [ei, ej]; exact add_lt_add_right (mul_lt_mul_of_pos_left h hs) _
    exact_mod_cast lt_of_mul_lt_mul_right h' hs.le

/-- **Jeffries's Conjecture 6.27, in the strengthened all-sizes form.** For every `r ≥ 2` there
is a function value `g r` such that for all `n` and every prescription of a weak order
(a total preorder `R S`, where `R S i j` says that `i` ranks at most as high as `j`) on each
set `S` of `2..r` players, there are `n` fair dice with `g r * n!` faces each and pairwise
distinct positive integer labels whose win counts realize every prescription:
`wins S i ≤ wins S j ↔ R S i j` for all `i j ∈ S`. -/
theorem jeffries_conjecture_6_27 :
    ∃ g : ℕ → ℕ, ∀ n r : ℕ, 2 ≤ r → ∀ R : Finset (Fin n) → Fin n → Fin n → Prop,
      (∀ S : Finset (Fin n), 2 ≤ S.card → S.card ≤ r →
        (∀ i ∈ S, ∀ j ∈ S, R S i j ∨ R S j i) ∧
        (∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, R S i j → R S j k → R S i k)) →
      ∃ lab : Fin n → Fin (g r * n.factorial) → ℕ,
        (∀ v a, 0 < lab v a) ∧
        (∀ v a w b, lab v a = lab w b → v = w ∧ a = b) ∧
        ∀ S : Finset (Fin n), 2 ≤ S.card → S.card ≤ r → ∀ i ∈ S, ∀ j ∈ S,
          (wins lab S i ≤ wins lab S j ↔ R S i j) := by
  classical
  obtain ⟨g, hg⟩ := exists_dice_rank
  refine ⟨g, fun n r hr R hR => ?_⟩
  obtain ⟨lab, hpos, hinj, hord⟩ := hg n r hr (fun S i => (S.filter (fun k => R S k i)).card)
  refine ⟨lab, hpos, hinj, fun S h2 hr' i hi j hj => ?_⟩
  obtain ⟨htot, htr⟩ := hR S h2 hr'
  have key : ∀ a ∈ S, ∀ b ∈ S, ¬ R S a b →
      (S.filter (fun k => R S k b)).card < (S.filter (fun k => R S k a)).card := by
    intro a ha b hb hab
    refine card_lt_card ((ssubset_iff_of_subset fun k hk => ?_).2 ⟨a, ?_, ?_⟩)
    · simp only [mem_filter] at hk ⊢
      have hba : R S b a := (htot a ha b hb).resolve_left hab
      exact ⟨hk.1, htr k hk.1 b hb a ha hk.2 hba⟩
    · simp only [mem_filter]; exact ⟨ha, (htot a ha a ha).elim id id⟩
    · simp only [mem_filter, not_and]; exact fun _ => hab
  have mono : ∀ a ∈ S, ∀ b ∈ S, R S a b →
      (S.filter (fun k => R S k a)).card ≤ (S.filter (fun k => R S k b)).card := by
    intro a ha b hb hab
    exact card_le_card fun k hk => by
      simp only [mem_filter] at hk ⊢; exact ⟨hk.1, htr k hk.1 a ha b hb hk.2 hab⟩
  rw [← not_lt, hord S h2 hr' j hj i hi]
  constructor
  · intro h
    by_contra h'
    exact h (key i hi j hj h')
  · intro h h'
    exact absurd (mono i hi j hj h) (not_le.2 h')


#print axioms core_exact
#print axioms exists_dice_exact
#print axioms exists_dice_rank
#print axioms jeffries_conjecture_6_27

end JeffriesHypertournaments
-- ==== END JeffriesHypertournaments ====

-- ==== BEGIN JeffriesHypertournamentsPolynomial ====

/-!
# Jeffries's hypertournament conjecture with polynomially many faces

Formalizes the bound `F = O_r(n^r)` of the written result in `results/jeffries-hypertournaments/`.
The dice games `wins`, the polynomial family, the switch polynomials and slot orders, and the
general score lemmas come from `Conjectures.JeffriesHypertournaments`. That module uses balanced
blocks of length `(q^r r!)^(r-1)`; here the blocks have length `q^r (r!)^(r-1)`, as in
Section 2 of `proof.md`.

Main statements:

* `exists_dice_exact_polynomial`: there is `C : ℕ → ℕ` such that for all `n ≥ 1` and `r ≥ 2` some
  positive `F ≤ C r * n^r` has the following property. For every family of rank functions there are
  `n` dice with `F` faces, distinct labels with one label per die in each block of `n`
  consecutive integers, and the exact score formula. `F` does not depend on the rank functions.
* `jeffries_conjecture_6_27_polynomial`: with such an `F`, every family of weak orders on the sets of
  `2` to `r` players is realized by the order of the win counts.
* `core_exact`: the exact score formula for the dice built from any `Block`.
* `short_balance`: the short block is balanced on every arithmetic progression of layers.

The sections on the layout, the transfers, the switches and the scores restate those of
`Conjectures.JeffriesHypertournaments` for an abstract balanced block (`Block`).

See `results/jeffries-hypertournaments/FORMALIZATION.md`.
-/

namespace JeffriesHypertournamentsPolynomial

open Finset Polynomial JeffriesHypertournaments

/-! ## Abstract balanced blocks -/

/-- A balanced block for the setup `P`: `len` consecutive local indices, each carrying a member of
the family, such that every family member `x` occurs at the index `idx x`, and such that the
block is balanced on every arithmetic progression `s0 + c0 * z`. -/
structure Block {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n r : ℕ} (P : Setup n r K) where
  len : ℕ
  len_pos : 0 < len
  fam : ℕ → Fam r K
  idx : Fam r K → ℕ
  idx_lt : ∀ x, idx x < len
  fam_idx : ∀ x, fam (idx x) = x
  balance : ∀ (σ : Equiv.Perm (Fin r)) (A : Finset (Fin n)), A.card ≤ r → ∀ i ∈ A, ∀ k : ℕ,
    k ≤ r - A.card → k ≤ r - 2 → ∀ s0 c0 : ℕ,
    (A.card : ℤ) * ∑ z ∈ range len,
        (if isLast (famKey P σ (fam z)) A i then ((s0 + c0 * z : ℕ) : ℤ) ^ k else 0)
      = ∑ z ∈ range len, ((s0 + c0 * z : ℕ) : ℤ) ^ k

/-- Order key at local index `z` of a block with slot permutation `σ`. -/
def Block.key {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n r : ℕ} {P : Setup n r K}
    (B : Block P) (σ : Equiv.Perm (Fin r)) (z : ℕ) : Fin n → ℕ :=
  famKey P σ (B.fam z)

theorem Block.key_inj {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n r : ℕ}
    {P : Setup n r K} (B : Block P) (σ : Equiv.Perm (Fin r)) (z : ℕ) :
    Function.Injective (B.key σ z) :=
  famKey_inj P σ _

/-! ## The layout of all layers and the balanced baseline -/

section Layout

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n r : ℕ} {P : Setup n r K} (B : Block P)

/-- The baseline order key of layer `h` (regions of length `N`, one per scale). -/
noncomputable def baseKey (N h : ℕ) : Fin n → ℕ :=
  if 1 ≤ h / N ∧ h % N < h / N * (JeffriesHypertournaments.CC r * B.len) then
    (if (h % N) % (h / N) = 0 then
      B.key (sigmaOf P (h / N) ((h % N) / (h / N) / B.len))
        ((h % N) / (h / N) % B.len)
    else B.key 1 ((h % N) / (h / N) % B.len))
  else B.key 1 ((h % N) % B.len)

theorem baseKey_inj (N h : ℕ) : Function.Injective (baseKey B N h) := by
  unfold baseKey
  split_ifs <;> exact B.key_inj _ _

/-- Decoding a designated layer. -/
theorem baseKey_desig (N l p z : ℕ) (hl : 1 ≤ l) (hz : z < B.len) (hp : p < JeffriesHypertournaments.CC r)
    (hN : l * (JeffriesHypertournaments.CC r * B.len) ≤ N) :
    baseKey B N (l * (z + B.len * p) + N * l)
      = B.key (sigmaOf P l p) z := by
  have hD := B.len_pos
  have hx : z + B.len * p < JeffriesHypertournaments.CC r * B.len := by
    have : B.len * (p + 1) ≤ B.len * JeffriesHypertournaments.CC r := Nat.mul_le_mul_left _ hp
    rw [Nat.mul_succ] at this
    rw [mul_comm (JeffriesHypertournaments.CC r)]; omega
  have hy : l * (z + B.len * p) < l * (JeffriesHypertournaments.CC r * B.len) :=
    Nat.mul_lt_mul_of_pos_left hx (by omega)
  have hNpos : 0 < N := by
    have : 0 < l * (JeffriesHypertournaments.CC r * B.len) := by
      apply Nat.mul_pos (by omega); apply Nat.mul_pos _ hD
      unfold JeffriesHypertournaments.CC; have := P.hr; positivity
    omega
  have h1 : (l * (z + B.len * p) + N * l) / N = l := by
    rw [Nat.add_mul_div_left _ _ hNpos, Nat.div_eq_of_lt (by omega), zero_add]
  have h2 : (l * (z + B.len * p) + N * l) % N = l * (z + B.len * p) := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have h3 : l * (z + B.len * p) % l = 0 := Nat.mul_mod_right _ _
  have h4 : l * (z + B.len * p) / l = z + B.len * p := by
    rw [Nat.mul_div_cancel_left _ (by omega)]
  have h5 : (z + B.len * p) / B.len = p := by
    rw [Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hz, zero_add]
  have h6 : (z + B.len * p) % B.len = z := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz]
  unfold baseKey
  rw [h1, h2, if_pos ⟨hl, hy⟩, if_pos h3, h4, h5, h6]

/-- Decoding a non-designated layer of the designated region. -/
theorem baseKey_off (N l ρ x : ℕ) (hl : 1 ≤ l) (hρ : ρ < l) (hρ0 : ρ ≠ 0)
    (hx : x < JeffriesHypertournaments.CC r * B.len) (hN : l * (JeffriesHypertournaments.CC r * B.len) ≤ N) :
    baseKey B N (ρ + l * x + N * l) = B.key 1 (x % B.len) := by
  have hy : ρ + l * x < l * (JeffriesHypertournaments.CC r * B.len) := by
    have : l * (x + 1) ≤ l * (JeffriesHypertournaments.CC r * B.len) := Nat.mul_le_mul_left _ hx
    rw [Nat.mul_succ] at this; omega
  have hNpos : 0 < N := by omega
  have h1 : (ρ + l * x + N * l) / N = l := by
    rw [Nat.add_mul_div_left _ _ hNpos, Nat.div_eq_of_lt (by omega), zero_add]
  have h2 : (ρ + l * x + N * l) % N = ρ + l * x := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have h3 : (ρ + l * x) % l = ρ := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hρ]
  have h4 : (ρ + l * x) / l = x := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hρ, zero_add]
  unfold baseKey
  rw [h1, h2, if_pos ⟨hl, hy⟩, if_neg (by rw [h3]; exact hρ0), h4]

/-- Decoding a plain layer. -/
theorem baseKey_plain (N l y : ℕ) (hy : y < N)
    (hcond : ¬ (1 ≤ l ∧ y < l * (JeffriesHypertournaments.CC r * B.len))) :
    baseKey B N (y + N * l) = B.key 1 (y % B.len) := by
  have hNpos : 0 < N := by omega
  have h1 : (y + N * l) / N = l := by
    rw [Nat.add_mul_div_left _ _ hNpos, Nat.div_eq_of_lt hy, zero_add]
  have h2 : (y + N * l) % N = y := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
  unfold baseKey
  rw [h1, h2, if_neg hcond]

/-- **The baseline is balanced**: for every `A` of size `2 ≤ t ≤ r`, `i ∈ A` and
`k ≤ r - t`, the weighted number of layers in which `i` is last among `A` is
`1/t` of the total weight. -/
theorem baseline_balance (N : ℕ) (hr : 2 ≤ r) (hDN : B.len ∣ N)
    (hNbig : LL r * (JeffriesHypertournaments.CC r * B.len) ≤ N)
    (A : Finset (Fin n)) (hA2 : 2 ≤ A.card) (hA : A.card ≤ r) (i : Fin n) (hi : i ∈ A)
    (k : ℕ) (hk : k ≤ r - A.card) :
    (A.card : ℤ) * ∑ h ∈ range (N * (LL r + 1)),
        (if isLast (baseKey B N h) A i then (h : ℤ) ^ k else 0)
      = ∑ h ∈ range (N * (LL r + 1)), (h : ℤ) ^ k := by
  have hD : 0 < B.len := B.len_pos
  set Φ : ℕ → ℤ := fun h =>
    (A.card : ℤ) * (if isLast (baseKey B N h) A i then (h : ℤ) ^ k else 0) - (h : ℤ) ^ k
    with hΦ
  have hblock : ∀ (σ : Equiv.Perm (Fin r)) (s0 c0 : ℕ),
      (∀ z < B.len, baseKey B N (s0 + c0 * z) = B.key σ z) →
      ∑ z ∈ range (B.len), Φ (s0 + c0 * z) = 0 := by
    intro σ s0 c0 hkey
    have hb := B.balance σ A hA i hi k hk (by omega) s0 c0
    simp only [hΦ, sum_sub_distrib, ← mul_sum]
    rw [sub_eq_zero]
    rw [← hb]
    congr 1
    refine sum_congr rfl fun z hz => ?_
    rw [hkey z (mem_range.1 hz), Block.key]
  have hplainblocks : ∀ (s0 M : ℕ), (∀ u < M, ∀ z < B.len,
      baseKey B N (s0 + B.len * u + 1 * z) = B.key 1 z) →
      ∑ y ∈ range (B.len * M), Φ (s0 + y) = 0 := by
    intro s0 M hk
    rw [sum_range_mul_split]
    refine sum_eq_zero fun u hu => ?_
    have := hblock 1 (s0 + B.len * u) 1 (hk u (mem_range.1 hu))
    rw [← this]
    refine sum_congr rfl fun z _ => ?_
    congr 1; ring
  suffices hsum : ∑ h ∈ range (N * (LL r + 1)), Φ h = 0 by
    simp only [hΦ, sum_sub_distrib, ← mul_sum] at hsum
    linarith
  rw [sum_range_mul_split]
  refine sum_eq_zero fun l hl => ?_
  have hlL : l ≤ LL r := Nat.lt_succ_iff.1 (mem_range.1 hl)
  obtain ⟨Q, hQ⟩ := hDN
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · -- the initial region: plain blocks only
    have := hplainblocks 0 Q (by
      intro u hu z hz
      have hy : B.len * u + 1 * z < N := by
        rw [hQ]; have : B.len * (u + 1) ≤ B.len * Q := Nat.mul_le_mul_left _ hu
        rw [Nat.mul_succ] at this; omega
      have := baseKey_plain B N 0 (B.len * u + 1 * z) hy (by omega)
      rw [mul_zero, add_zero] at this
      rw [zero_add, this, one_mul, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz])
    rw [← hQ] at this
    simpa using this
  · -- region of scale `l`
    have hlCD : l * (JeffriesHypertournaments.CC r * B.len) ≤ N :=
      le_trans (Nat.mul_le_mul_right _ hlL) hNbig
    have hdivrest : B.len ∣ N - l * (JeffriesHypertournaments.CC r * B.len) := by
      refine Nat.dvd_sub (⟨Q, hQ⟩) ?_
      exact Dvd.intro (l * JeffriesHypertournaments.CC r) (by ring)
    obtain ⟨Q', hQ'⟩ := hdivrest
    have hsplit : N = l * (JeffriesHypertournaments.CC r * B.len) + B.len * Q' := by omega
    rw [show range N = range (l * (JeffriesHypertournaments.CC r * B.len) + B.len * Q') by rw [← hsplit],
      sum_range_add]
    have hrest : ∑ y ∈ range (B.len * Q'), Φ (l * (JeffriesHypertournaments.CC r * B.len) + y + N * l) = 0 := by
      have := hplainblocks (l * (JeffriesHypertournaments.CC r * B.len) + N * l) Q' (by
        intro u hu z hz
        have hy : l * (JeffriesHypertournaments.CC r * B.len) + B.len * u + 1 * z < N := by
          have : B.len * (u + 1) ≤ B.len * Q' := Nat.mul_le_mul_left _ hu
          rw [Nat.mul_succ] at this; omega
        have := baseKey_plain B N l (l * (JeffriesHypertournaments.CC r * B.len) + B.len * u + 1 * z) hy (by omega)
        rw [show l * (JeffriesHypertournaments.CC r * B.len) + N * l + B.len * u + 1 * z
            = l * (JeffriesHypertournaments.CC r * B.len) + B.len * u + 1 * z + N * l by ring, this]
        congr 1
        rw [show l * (JeffriesHypertournaments.CC r * B.len) + B.len * u + 1 * z = z + B.len * (l * JeffriesHypertournaments.CC r + u) by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz])
      rw [← this]
      refine sum_congr rfl fun y _ => ?_
      congr 1; ring
    rw [hrest, add_zero]
    -- designated region: residues `ρ` modulo `l`, then pair intervals
    rw [sum_range_mul_split (fun y => Φ (y + N * l)) l (JeffriesHypertournaments.CC r * B.len), sum_comm]
    refine sum_eq_zero fun ρ hρ => ?_
    have hρl : ρ < l := mem_range.1 hρ
    rw [mul_comm (JeffriesHypertournaments.CC r) (B.len), sum_range_mul_split]
    refine sum_eq_zero fun p hp => ?_
    have hpC : p < JeffriesHypertournaments.CC r := mem_range.1 hp
    by_cases hρ0 : ρ = 0
    · subst hρ0
      have := hblock (sigmaOf P l p) (l * (B.len * p) + N * l) l (by
        intro z hz
        rw [show l * (B.len * p) + N * l + l * z = l * (z + B.len * p) + N * l by ring]
        exact baseKey_desig B N l p z hl1 hz hpC hlCD)
      rw [← this]
      refine sum_congr rfl fun z _ => ?_
      congr 1; ring
    · have := hblock 1 (ρ + l * (B.len * p) + N * l) l (by
        intro z hz
        have hx : z + B.len * p < JeffriesHypertournaments.CC r * B.len := by
          have : B.len * (p + 1) ≤ B.len * JeffriesHypertournaments.CC r := Nat.mul_le_mul_left _ hpC
          rw [Nat.mul_succ] at this; rw [mul_comm (JeffriesHypertournaments.CC r)]; omega
        rw [show ρ + l * (B.len * p) + N * l + l * z = ρ + l * (z + B.len * p) + N * l by ring,
          baseKey_off B N l ρ (z + B.len * p) hl1 hρl hρ0 hx hlCD, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hz])
      rw [← this]
      refine sum_congr rfl fun z _ => ?_
      congr 1; ring

end Layout

/-! ## Transfers -/

section Transfer

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n r : ℕ} {P : Setup n r K} (B : Block P)

/-- Local index (inside the pair interval) of the switching layer for `U`. -/
noncomputable def zU (S : Finset (Fin n)) (i j : Fin n) (U : Finset (Fin n)) : ℕ :=
  B.idx (cS P S, piU S i j U)

theorem zU_lt (S : Finset (Fin n)) (i j : Fin n) (U : Finset (Fin n)) :
    zU B S i j U < B.len :=
  B.idx_lt _

/-- The layer of the switch for `(S, i, j, U)` at scale `l + 1`. -/
noncomputable def hOf (N : ℕ) (S : Finset (Fin n)) (i j : Fin n) (U : Finset (Fin n)) (l : ℕ) :
    ℕ :=
  (l + 1) * (zU B S i j U + B.len * pIdx r S i j) + N * (l + 1)

/-- **Local configuration at a switching layer.** -/
theorem switch_config (N : ℕ) (hNbig : LL r * (JeffriesHypertournaments.CC r * B.len) ≤ N)
    (S : Finset (Fin n)) (hS : S.card ≤ r) (i j : Fin n) (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
    (U : Finset (Fin n)) (hU : U ⊆ (S.erase i).erase j) (l : ℕ) (hl : l < LL r) :
    let κ := baseKey B N (hOf B N S i j U l)
    (∀ v, v ≠ i → v ≠ j → (κ v < κ i ↔ κ v < κ j)) ∧
    (∀ v, v ≠ i → v ≠ j → (κ v < κ i ↔ v ∈ U)) ∧
    ((if κ i < κ j then (1 : ℤ) else -1) =
      lam r (l + 1) * (if epsE S i j U then 1 else -1)) := by
  intro κ
  have hU' : ∀ u ∈ U, u ∈ S ∧ u ≠ i ∧ u ≠ j := by
    intro u hu
    have := hU hu
    simp only [mem_erase] at this
    exact ⟨this.2.2, this.2.1, this.1⟩
  -- the key is the family key of `(cS S, piU)` with the scale's slot permutation
  have hkey : κ = famKey P (sigmaOf P (l + 1) (pIdx r S i j)) (cS P S, piU S i j U) := by
    have h1 := baseKey_desig B N (l + 1) (pIdx r S i j) (zU B S i j U) (by omega)
      (zU_lt B S i j U) (pIdx_lt hS hi hj)
      (le_trans (Nat.mul_le_mul_right _ (by omega)) hNbig)
    simp only [κ, hOf]
    rw [h1, Block.key, zU, B.fam_idx]
  set σ := sigmaOf P (l + 1) (pIdx r S i j) with hσ
  set π := piU (r := r) S i j U
  -- values on `S` are zero and the key there is `π (slot)`
  have hval0 : ∀ v ∈ S, (P.num (val r (cS P S) (P.ι v)) : ℕ) = 0 := by
    intro v hv; rw [(val_cS_eq_zero_iff P S hS v).2 hv, P.num_zero]
  have hvalpos : ∀ v ∉ S, 1 ≤ (P.num (val r (cS P S) (P.ι v)) : ℕ) := by
    intro v hv
    by_contra h0
    have h0' : (P.num (val r (cS P S) (P.ι v)) : ℕ) = (P.num 0 : ℕ) := by rw [P.num_zero]; omega
    exact hv ((val_cS_eq_zero_iff P S hS v).1 (P.num.injective (Fin.ext h0')))
  have hkS : ∀ v ∈ S, κ v = (π (slot P σ (cS P S) v) : ℕ) := by
    intro v hv; rw [hkey, famKey, hval0 v hv, zero_mul, zero_add]
  have hkout : ∀ v ∉ S, r ≤ κ v := by
    intro v hv
    rw [hkey, famKey]
    have := hvalpos v hv
    have : 1 * r ≤ (P.num (val r (cS P S) (P.ι v)) : ℕ) * r := Nat.mul_le_mul_right _ this
    simp only at this ⊢
    omega
  have hkSlt : ∀ v ∈ S, κ v < r := by
    intro v hv; rw [hkS v hv]; exact Fin.isLt _
  -- slots
  have hrki : rk S i < r := lt_of_lt_of_le (rk_lt hi) hS
  have hrkj : rk S j < r := lt_of_lt_of_le (rk_lt hj) hS
  have hrk : ∀ v ∈ S, rk S v < r := fun v hv => lt_of_lt_of_le (rk_lt hv) hS
  have hslot : ∀ v (hv : v ∈ S), slot P σ (cS P S) v = σ ⟨rk S v, hrk v hv⟩ := by
    intro v hv
    unfold slot
    rw [if_pos ((val_cS_eq_zero_iff P S hS v).2 hv)]
    congr 1
    exact Fin.ext (baseSlot_cS P S hS v hv)
  have hpd := pIdx_div hS hi hj
  have hσfix : ∀ v (hv : v ∈ S), v ≠ i → v ≠ j → σ ⟨rk S v, hrk v hv⟩ = ⟨rk S v, hrk v hv⟩ := by
    intro v hv hvi hvj
    rw [hσ, sigmaOf]
    split_ifs
    · apply Equiv.swap_apply_of_ne_of_ne
      · intro h; apply hvi; apply rk_inj hv hi
        have := congrArg Fin.val h; simp only at this; rw [this, hpd.1]
      · intro h; apply hvj; apply rk_inj hv hj
        have := congrArg Fin.val h; simp only at this; rw [this, hpd.2]
    · rfl
  have hlam : lam r (l + 1) = 1 ∨ lam r (l + 1) = -1 := by
    unfold lam; rcases sg_cases (r - 1) (l + 1) with h | h <;> rw [h] <;> simp
  have hσi : σ ⟨rk S i, hrki⟩ = (if lam r (l + 1) = -1 then ⟨rk S j, hrkj⟩ else ⟨rk S i, hrki⟩) := by
    rw [hσ, sigmaOf]
    split_ifs
    · have e1 : (⟨pIdx r S i j / r % r, Nat.mod_lt _ (by have := P.hr; omega)⟩ : Fin r)
          = ⟨rk S i, hrki⟩ := Fin.ext hpd.1
      have e2 : (⟨pIdx r S i j % r, Nat.mod_lt _ (by have := P.hr; omega)⟩ : Fin r)
          = ⟨rk S j, hrkj⟩ := Fin.ext hpd.2
      rw [e1, e2, Equiv.swap_apply_left]
    · rfl
  have hσj : σ ⟨rk S j, hrkj⟩ = (if lam r (l + 1) = -1 then ⟨rk S i, hrki⟩ else ⟨rk S j, hrkj⟩) := by
    rw [hσ, sigmaOf]
    split_ifs
    · have e1 : (⟨pIdx r S i j / r % r, Nat.mod_lt _ (by have := P.hr; omega)⟩ : Fin r)
          = ⟨rk S i, hrki⟩ := Fin.ext hpd.1
      have e2 : (⟨pIdx r S i j % r, Nat.mod_lt _ (by have := P.hr; omega)⟩ : Fin r)
          = ⟨rk S j, hrkj⟩ := Fin.ext hpd.2
      rw [e1, e2, Equiv.swap_apply_right]
    · rfl
  -- categories
  have hrkij : rk S i ≠ rk S j := fun h => hij (rk_inj hi hj h)
  have hnotU : ∀ v ∈ S, v ∉ U → ¬ ∃ u ∈ U, rk S u = rk S v := by
    rintro v hv hvU ⟨u, hu, h⟩
    exact hvU (rk_inj (hU' u hu).1 hv h ▸ hu)
  have hiU : i ∉ U := fun h => (hU' i h).2.1 rfl
  have hjU : j ∉ U := fun h => (hU' j h).2.2 rfl
  have catU : ∀ u (hu : u ∈ U), cat S i j U ⟨rk S u, hrk u (hU' u hu).1⟩ = 0 := by
    intro u hu; unfold cat; rw [if_pos ⟨u, hu, rfl⟩]
  have cati : cat S i j U ⟨rk S i, hrki⟩ = if epsE S i j U then 1 else 2 := by
    unfold cat; rw [if_neg (hnotU i hi hiU), if_pos rfl]
  have catj : cat S i j U ⟨rk S j, hrkj⟩ = if epsE S i j U then 2 else 1 := by
    unfold cat; rw [if_neg (hnotU j hj hjU), if_neg (Ne.symm hrkij), if_pos rfl]
  have catR : ∀ v (hv : v ∈ S), v ≠ i → v ≠ j → v ∉ U → cat S i j U ⟨rk S v, hrk v hv⟩ = 3 := by
    intro v hv hvi hvj hvU
    unfold cat
    rw [if_neg (hnotU v hv hvU), if_neg (fun h => hvi (rk_inj hv hi h)),
      if_neg (fun h => hvj (rk_inj hv hj h))]
  have hπlt : ∀ a b : Fin r, cat S i j U a < cat S i j U b → (π a : ℕ) < π b := by
    intro a b h
    have := (rankPerm_lt_iff (catKey S i j U) (catKey_inj S i j U) a b).2
      (by unfold catKey; exact (lex_lt_iff a.isLt b.isLt).2 (Or.inl h))
    exact this
  have hcati12 : 1 ≤ cat S i j U ⟨rk S i, hrki⟩ ∧ cat S i j U ⟨rk S i, hrki⟩ ≤ 2 := by
    rw [cati]; split_ifs <;> omega
  have hcatj12 : 1 ≤ cat S i j U ⟨rk S j, hrkj⟩ ∧ cat S i j U ⟨rk S j, hrkj⟩ ≤ 2 := by
    rw [catj]; split_ifs <;> omega
  -- keys of `i` and `j` are `π` of the two pair slots, in some order
  have hki : κ i = (π (σ ⟨rk S i, hrki⟩) : ℕ) := by rw [hkS i hi, hslot i hi]
  have hkj : κ j = (π (σ ⟨rk S j, hrkj⟩) : ℕ) := by rw [hkS j hj, hslot j hj]
  have hki' : κ i = (π (if lam r (l + 1) = -1 then ⟨rk S j, hrkj⟩ else ⟨rk S i, hrki⟩) : ℕ) := by
    rw [hki, hσi]
  have hkj' : κ j = (π (if lam r (l + 1) = -1 then ⟨rk S i, hrki⟩ else ⟨rk S j, hrkj⟩) : ℕ) := by
    rw [hkj, hσj]
  have hpair : ∀ (v : Fin n), v ∈ S → v ≠ i → v ≠ j →
      ((κ v < κ i ↔ v ∈ U) ∧ (κ v < κ j ↔ v ∈ U)) := by
    intro v hv hvi hvj
    have hkv : κ v = (π ⟨rk S v, hrk v hv⟩ : ℕ) := by rw [hkS v hv, hslot v hv, hσfix v hv hvi hvj]
    have hci : ∀ c : Fin r, 1 ≤ cat S i j U c → cat S i j U c ≤ 2 →
        ((π ⟨rk S v, hrk v hv⟩ : ℕ) < π c ↔ v ∈ U) := by
      intro c hc1 hc2
      by_cases hvU : v ∈ U
      · simp only [hvU, iff_true]
        apply hπlt; rw [catU v hvU]; omega
      · simp only [hvU, iff_false, not_lt]
        apply le_of_lt; apply hπlt; rw [catR v hv hvi hvj hvU]; omega
    rw [hkv, hki', hkj']
    split_ifs
    · exact ⟨hci _ hcatj12.1 hcatj12.2, hci _ hcati12.1 hcati12.2⟩
    · exact ⟨hci _ hcati12.1 hcati12.2, hci _ hcatj12.1 hcatj12.2⟩
  have hout : ∀ v, v ∉ S → (¬ κ v < κ i) ∧ (¬ κ v < κ j) := by
    intro v hv
    have := hkout v hv
    have := hkSlt i hi
    have := hkSlt j hj
    constructor <;> omega
  refine ⟨?_, ?_, ?_⟩
  · intro v hvi hvj
    by_cases hv : v ∈ S
    · rw [(hpair v hv hvi hvj).1, (hpair v hv hvi hvj).2]
    · simp [(hout v hv).1, (hout v hv).2]
  · intro v hvi hvj
    by_cases hv : v ∈ S
    · exact (hpair v hv hvi hvj).1
    · simp only [(hout v hv).1, false_iff]
      exact fun h => hv (hU' v h).1
  · -- orientation
    have hpi : (π ⟨rk S i, hrki⟩ : ℕ) < π ⟨rk S j, hrkj⟩ ↔ epsE S i j U := by
      constructor
      · intro h
        by_contra he
        have : (π ⟨rk S j, hrkj⟩ : ℕ) < π ⟨rk S i, hrki⟩ := by
          apply hπlt; rw [cati, catj]; simp [he]
        omega
      · intro he; apply hπlt; rw [cati, catj]; simp [he]
    have hπne : (π ⟨rk S i, hrki⟩ : ℕ) ≠ π ⟨rk S j, hrkj⟩ := by
      intro h
      exact hrkij (congrArg Fin.val (π.injective (Fin.ext h)))
    rw [hki', hkj']
    rcases hlam with hl1 | hl1
    · have c1 : ¬ ((1 : ℤ) = -1) := by norm_num
      rw [hl1]
      simp only [c1, ↓reduceIte]
      by_cases he : epsE S i j U
      · simp [hpi.2 he, he]
      · have : ¬ (π ⟨rk S i, hrki⟩ : ℕ) < π ⟨rk S j, hrkj⟩ := fun h => he (hpi.1 h)
        simp [this, he]
    · rw [hl1]
      simp only [↓reduceIte]
      by_cases he : epsE S i j U
      · have : ¬ (π ⟨rk S j, hrkj⟩ : ℕ) < π ⟨rk S i, hrki⟩ := by
          have := hpi.2 he; omega
        simp [this, he]
      · have : (π ⟨rk S j, hrkj⟩ : ℕ) < π ⟨rk S i, hrki⟩ := by
          have h' : ¬ ((π ⟨rk S i, hrki⟩ : ℕ) < π ⟨rk S j, hrkj⟩) := fun h => he (hpi.1 h)
          omega
        simp [this, he]

end Transfer

/-! ## All switches together -/

section Switches

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n r : ℕ} {P : Setup n r K} (B : Block P)

noncomputable def hOfT (N : ℕ) (x : Tup n) : ℕ := hOf B N x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

theorem hOfT_spec (N : ℕ) (hNbig : LL r * (JeffriesHypertournaments.CC r * B.len) ≤ N)
    {ρ : Finset (Fin n) → Fin n → ℕ} {x : Tup n} (hx : x ∈ insts n r ρ) :
    hOfT B N x / N = x.2.2.2.2 + 1 ∧
      hOfT B N x % N / (x.2.2.2.2 + 1) / B.len = pIdx r x.1 x.2.1 x.2.2.1 ∧
      hOfT B N x % N / (x.2.2.2.2 + 1) % B.len = zU B x.1 x.2.1 x.2.2.1 x.2.2.2.1 ∧
      hOfT B N x < N * (LL r + 1) := by
  rw [mem_insts] at hx
  obtain ⟨⟨_, hS⟩, hl, hi, hj, _, _⟩ := hx
  have := desig_decode (B.len) (JeffriesHypertournaments.CC r) N (x.2.2.2.2 + 1) (pIdx r x.1 x.2.1 x.2.2.1)
    (zU B x.1 x.2.1 x.2.2.1 x.2.2.2.1) B.len_pos (by omega) (zU_lt B _ _ _ _)
    (pIdx_lt hS hi hj) (le_trans (Nat.mul_le_mul_right _ (by omega)) hNbig)
  refine ⟨this.1, this.2.1, this.2.2.1, lt_of_lt_of_le this.2.2.2 ?_⟩
  exact Nat.mul_le_mul_left _ (by omega)

theorem hOfT_inj (N : ℕ) (hNbig : LL r * (JeffriesHypertournaments.CC r * B.len) ≤ N)
    (ρ : Finset (Fin n) → Fin n → ℕ) : Set.InjOn (hOfT B N) ↑(insts n r ρ) := by
  intro x hx y hy hxy
  have hx' := mem_insts.1 hx
  have hy' := mem_insts.1 hy
  have sx := hOfT_spec B N hNbig hx
  have sy := hOfT_spec B N hNbig hy
  rw [hxy] at sx
  have hl : x.2.2.2.2 = y.2.2.2.2 := by have := sx.1.symm.trans sy.1; omega
  rw [hl] at sx
  have hp : pIdx r x.1 x.2.1 x.2.2.1 = pIdx r y.1 y.2.1 y.2.2.1 := sx.2.1.symm.trans sy.2.1
  have hz : zU B x.1 x.2.1 x.2.2.1 x.2.2.2.1 = zU B y.1 y.2.1 y.2.2.1 y.2.2.2.1 :=
    sx.2.2.1.symm.trans sy.2.2.1
  have hz' := congrArg B.fam hz
  rw [zU, zU, B.fam_idx, B.fam_idx] at hz'
  simp only [Prod.mk.injEq] at hz'
  have hS : x.1 = y.1 := cS_inj P hx'.1.2 hy'.1.2 hz'.1
  obtain ⟨S, i, j, U, l⟩ := x
  obtain ⟨S', i', j', U', l'⟩ := y
  simp only at hS hl hp hz' hx' hy'
  subst hS hl
  have hd := pIdx_div hx'.1.2 hx'.2.2.1 hx'.2.2.2.1
  have hd' := pIdx_div hy'.1.2 hy'.2.2.1 hy'.2.2.2.1
  rw [hp] at hd
  have hii : i = i' := rk_inj hx'.2.2.1 hy'.2.2.1 (hd.1.symm.trans hd'.1)
  have hjj : j = j' := rk_inj hx'.2.2.2.1 hy'.2.2.2.1 (hd.2.symm.trans hd'.2)
  subst hii hjj
  have hUU : U = U' := by
    ext v
    by_cases hv : v ∈ (S.erase i).erase j
    · rw [memU_iff S hx'.1.2 i j hx'.2.2.1 hx'.2.2.2.1 U hx'.2.2.2.2.2 v hv,
        memU_iff S hx'.1.2 i j hx'.2.2.1 hx'.2.2.2.1 U' hy'.2.2.2.2.2 v hv, hz'.2]
    · exact ⟨fun h => absurd (hx'.2.2.2.2.2 h) hv, fun h => absurd (hy'.2.2.2.2.2 h) hv⟩
  rw [hUU]

/-- The final order key of layer `h`: the baseline, with the two players of a switch
interchanged at every switching layer. -/
noncomputable def finalKey (N : ℕ) (ρ : Finset (Fin n) → Fin n → ℕ) (h : ℕ) : Fin n → ℕ := by
  classical
  exact if hh : ∃ x ∈ insts n r ρ, hOfT B N x = h then
    (fun v => baseKey B N h (Equiv.swap hh.choose.2.1 hh.choose.2.2.1 v))
  else baseKey B N h

theorem finalKey_inj (N : ℕ) (ρ : Finset (Fin n) → Fin n → ℕ) (h : ℕ) :
    Function.Injective (finalKey B N ρ h) := by
  unfold finalKey
  split_ifs
  · exact (baseKey_inj B N h).comp (Equiv.injective _)
  · exact baseKey_inj B N h

theorem finalKey_of_mem (N : ℕ) (hNbig : LL r * (JeffriesHypertournaments.CC r * B.len) ≤ N)
    (ρ : Finset (Fin n) → Fin n → ℕ) (x : Tup n) (hx : x ∈ insts n r ρ) :
    finalKey B N ρ (hOfT B N x) = fun v => baseKey B N (hOfT B N x) (Equiv.swap x.2.1 x.2.2.1 v) := by
  classical
  have hh : ∃ y ∈ insts n r ρ, hOfT B N y = hOfT B N x := ⟨x, hx, rfl⟩
  have hc := hh.choose_spec
  have heq : hh.choose = x := hOfT_inj B N hNbig ρ hc.1 hx hc.2
  unfold finalKey
  rw [dif_pos hh]
  simp only [heq]

theorem finalKey_of_not (N : ℕ) (ρ : Finset (Fin n) → Fin n → ℕ) (h : ℕ)
    (hh : ¬ ∃ x ∈ insts n r ρ, hOfT B N x = h) : finalKey B N ρ h = baseKey B N h := by
  classical
  unfold finalKey
  rw [dif_neg hh]

end Switches

/-! ## The effect of all switches, and the final scores -/

section Scores

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n r : ℕ} {P : Setup n r K} (B : Block P)

/-- The contribution of one switch to the score of `w` in the game `T`. -/
noncomputable def Eterm (N : ℕ) (T : Finset (Fin n)) (w : Fin n) (S : Finset (Fin n)) (i j : Fin n)
    (U : Finset (Fin n)) (l : ℕ) : ℤ :=
  (if i ∈ T ∧ j ∈ T then ((if w = i then 1 else 0) - (if w = j then 1 else 0)) else 0) *
    epsZ S i j U *
    (lam r (l + 1) * ∏ v ∈ (T.erase i).erase j,
      (((l + 1 : ℕ) : ℤ) * ((zU B S i j U + B.len * pIdx r S i j + N : ℕ) : ℤ) +
        if v ∈ U then 1 else 0))

theorem delta_inst (N : ℕ) (hNbig : LL r * (JeffriesHypertournaments.CC r * B.len) ≤ N)
    (ρ : Finset (Fin n) → Fin n → ℕ) (x : Tup n) (hx : x ∈ insts n r ρ)
    (T : Finset (Fin n)) (w : Fin n) (hw : w ∈ T) :
    (contrib (finalKey B N ρ (hOfT B N x)) (hOfT B N x) T w : ℤ)
        - contrib (baseKey B N (hOfT B N x)) (hOfT B N x) T w
      = Eterm B N T w x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have hx' := mem_insts.1 hx
  obtain ⟨S, i, j, U, l⟩ := x
  simp only at hx' ⊢
  obtain ⟨⟨_, hS⟩, hl, hi, hj, hρ, hU⟩ := hx'
  have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ hρ
  rw [finalKey_of_mem B N hNbig ρ _ hx]
  obtain ⟨hadj, hpre, hori⟩ := switch_config B N hNbig S hS i j hi hj hij U hU l hl
  set κ := baseKey B N (hOfT B N (S, i, j, U, l))
  have hκ : κ = baseKey B N (hOf B N S i j U l) := rfl
  rw [contrib_swap_diff κ (baseKey_inj B N _) i j hij (by rw [hκ]; exact hadj) _ T w hw]
  have hprod : ∏ v ∈ (T.erase i).erase j, (((hOfT B N (S, i, j, U, l) : ℕ) : ℤ) +
        if κ v < κ i then 1 else 0)
      = ∏ v ∈ (T.erase i).erase j,
        (((l + 1 : ℕ) : ℤ) * ((zU B S i j U + B.len * pIdx r S i j + N : ℕ) : ℤ) +
          if v ∈ U then 1 else 0) := by
    refine prod_congr rfl fun v hv => ?_
    have hvj := ne_of_mem_erase hv
    have hvi := ne_of_mem_erase (mem_of_mem_erase hv)
    congr 1
    · simp only [hOfT, hOf]; push_cast; ring
    · rw [hκ]; simp only [hpre v hvi hvj]
  rw [hprod, show (if κ i < κ j then (1 : ℤ) else -1) = lam r (l + 1) * epsZ S i j U from by
    rw [hκ]; exact hori]
  unfold Eterm
  by_cases hT : i ∈ T ∧ j ∈ T
  · rw [if_pos hT, if_pos hT]
    by_cases hwi : w = i
    · subst hwi; rw [if_pos rfl, if_pos rfl, if_neg hij]; ring
    · rw [if_neg hwi, if_neg hwi]
      by_cases hwj : w = j
      · rw [if_pos hwj, if_pos hwj]; ring
      · rw [if_neg hwj, if_neg hwj]; ring
  · rw [if_neg hT, if_neg hT]; ring

/-- Summing the switches of one ordered pair over the scales and the prefix sets. -/
theorem sum_U_l (N : ℕ) (hr : 2 ≤ r) (T : Finset (Fin n)) (hT : T ∈ games n r) (w : Fin n)
    (S : Finset (Fin n)) (i j : Fin n) (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
    ∑ U : Finset (Fin n), ∑ l ∈ range (LL r),
        (if U ⊆ (S.erase i).erase j then Eterm B N T w S i j U l else 0)
      = if T = S then
          (if i ∈ T ∧ j ∈ T then ((if w = i then 1 else 0) - (if w = j then 1 else 0)) else 0)
        else 0 := by
  have hTc := (mem_filter.1 hT).2
  set g : ℤ := if i ∈ T ∧ j ∈ T then ((if w = i then 1 else 0) - (if w = j then 1 else 0)) else 0
  have hl : ∀ U : Finset (Fin n), ∑ l ∈ range (LL r), Eterm B N T w S i j U l
      = g * epsZ S i j U * ∏ v ∈ (T.erase i).erase j, (if v ∈ U then (1 : ℤ) else 0) := by
    intro U
    unfold Eterm
    rw [← mul_sum]
    by_cases hT' : i ∈ T ∧ j ∈ T
    · congr 1
      have hB : ((T.erase i).erase j).card < r - 1 := by
        rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hij, hT'.2⟩), card_erase_of_mem hT'.1]
        omega
      exact sum_lam_prod (r - 1) _ hB _ _
    · simp only [g, if_neg hT', zero_mul]
  simp_rw [sum_cond, hl]
  rw [← sum_filter, show (univ.filter fun U : Finset (Fin n) => U ⊆ (S.erase i).erase j)
      = ((S.erase i).erase j).powerset by ext U; simp]
  simp_rw [mul_assoc]
  rw [← mul_sum]
  simp_rw [epsZ_eq]
  rw [incl_excl]
  by_cases hT' : i ∈ T ∧ j ∈ T
  · have : ((T.erase i).erase j = (S.erase i).erase j) ↔ T = S := by
      constructor
      · intro h
        ext v
        by_cases hvi : v = i
        · subst hvi; simp [hi, hT'.1]
        · by_cases hvj : v = j
          · subst hvj; simp [hj, hT'.2]
          · have := congrArg (v ∈ ·) h
            simpa [hvi, hvj] using this
      · rintro rfl; rfl
    by_cases hTS : T = S
    · rw [if_pos (this.2 hTS), if_pos hTS, mul_one]
    · rw [if_neg (fun h => hTS (this.1 h)), if_neg hTS, mul_zero]
  · simp only [g, if_neg hT', zero_mul, ite_self]

/-- **Net effect of all switches** on the score of `w` in the game `T`. -/
theorem sum_Eterm (N : ℕ) (hr : 2 ≤ r) (ρ : Finset (Fin n) → Fin n → ℕ) (T : Finset (Fin n))
    (hT : T ∈ games n r) (w : Fin n) :
    ∑ x ∈ insts n r ρ, Eterm B N T w x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
      = ∑ i ∈ T, ∑ j ∈ T, (if ρ T j < ρ T i then
          ((if w = i then 1 else 0) - (if w = j then 1 else 0) : ℤ) else 0) := by
  unfold insts
  rw [sum_filter]
  simp only [sum_product]
  have hstep : ∀ S ∈ games n r, ∀ i j : Fin n,
      (∑ U : Finset (Fin n), ∑ l ∈ range (LL r),
        if (i ∈ S ∧ j ∈ S ∧ ρ S j < ρ S i ∧ U ⊆ (S.erase i).erase j) then
          Eterm B N T w S i j U l else 0)
      = if i ∈ S ∧ j ∈ S ∧ ρ S j < ρ S i then
          (if T = S then
            (if i ∈ T ∧ j ∈ T then ((if w = i then 1 else 0) - (if w = j then 1 else 0)) else 0)
          else 0) else 0 := by
    intro S hS i j
    by_cases hc : i ∈ S ∧ j ∈ S ∧ ρ S j < ρ S i
    · rw [if_pos hc]
      have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ hc.2.2
      rw [← sum_U_l B N hr T hT w S i j hc.1 hc.2.1 hij]
      refine sum_congr rfl fun U _ => sum_congr rfl fun l _ => ?_
      by_cases hU : U ⊆ (S.erase i).erase j
      · rw [if_pos ⟨hc.1, hc.2.1, hc.2.2, hU⟩, if_pos hU]
      · rw [if_neg (fun h => hU h.2.2.2), if_neg hU]
    · rw [if_neg hc]
      refine sum_eq_zero fun U _ => sum_eq_zero fun l _ => ?_
      rw [if_neg (fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩)]
  rw [sum_congr rfl (fun S hS => sum_congr rfl (fun i _ => sum_congr rfl
    (fun j _ => hstep S hS i j)))]
  rw [sum_eq_single T]
  · simp only [ite_true]
    have e1 : ∀ i j : Fin n, (if i ∈ T ∧ j ∈ T ∧ ρ T j < ρ T i then
        (if i ∈ T ∧ j ∈ T then ((if w = i then 1 else 0) - (if w = j then 1 else 0) : ℤ) else 0)
        else 0) = if i ∈ T then (if j ∈ T then (if ρ T j < ρ T i then
          ((if w = i then 1 else 0) - (if w = j then 1 else 0) : ℤ) else 0) else 0) else 0 := by
      intro i j
      by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp [hi, hj]
    simp_rw [e1, sum_cond]
    rw [sum_ite_mem, univ_inter]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_ite_mem, univ_inter]
  · intro S _ hST
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    simp [Ne.symm hST]
  · intro h; exact absurd hT h

theorem score_final_eq (N : ℕ) (hr : 2 ≤ r) (hNbig : LL r * (JeffriesHypertournaments.CC r * B.len) ≤ N)
    (ρ : Finset (Fin n) → Fin n → ℕ) (T : Finset (Fin n)) (hT : T ∈ games n r) (w : Fin n)
    (hw : w ∈ T) :
    ∑ h ∈ range (N * (LL r + 1)), (contrib (finalKey B N ρ h) h T w : ℤ)
      = ∑ h ∈ range (N * (LL r + 1)), (contrib (baseKey B N h) h T w : ℤ) + delta ρ T w := by
  rw [← sub_eq_iff_eq_add', ← sum_sub_distrib]
  rw [← sum_subset (s₁ := (insts n r ρ).image (hOfT B N))]
  · rw [sum_image (hOfT_inj B N hNbig ρ)]
    rw [sum_congr rfl (fun x hx => delta_inst B N hNbig ρ x hx T w hw)]
    exact sum_Eterm B N hr ρ T hT w
  · intro h hh
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hh
    exact mem_range.2 (hOfT_spec B N hNbig hx).2.2.2
  · intro h _ hnot
    rw [finalKey_of_not B N ρ h (fun ⟨x, hx, hxh⟩ => hnot (mem_image.2 ⟨x, hx, hxh⟩)), sub_self]

/-- Expansion of the baseline score: it depends on `w ∈ T` only through `|T|`. -/
theorem base_expand (N : ℕ) (hr : 2 ≤ r) (hDN : B.len ∣ N)
    (hNbig : LL r * (JeffriesHypertournaments.CC r * B.len) ≤ N) (T : Finset (Fin n)) (hT : T ∈ games n r)
    (w : Fin n) (hw : w ∈ T) :
    ∑ h ∈ range (N * (LL r + 1)), (contrib (baseKey B N h) h T w : ℤ)
      = ∑ t ∈ (T.erase w).powerset,
          (∑ h ∈ range (N * (LL r + 1)), (h : ℤ) ^ ((T.erase w).card - t.card)) / (t.card + 1) := by
  have hTc := (mem_filter.1 hT).2
  have e1 : ∀ h, (contrib (baseKey B N h) h T w : ℤ)
      = ∑ t ∈ (T.erase w).powerset,
          (if isLast (baseKey B N h) (insert w t) w then (h : ℤ) ^ ((T.erase w).card - t.card)
            else 0) := by
    intro h
    unfold contrib
    push_cast
    rw [show (∏ v ∈ T.erase w, ((h : ℤ) + if baseKey B N h v < baseKey B N h w then 1 else 0))
        = ∏ v ∈ T.erase w, ((if baseKey B N h v < baseKey B N h w then (1 : ℤ) else 0) + (h : ℤ))
        from prod_congr rfl (fun v _ => add_comm _ _), prod_add]
    refine sum_congr rfl fun t ht => ?_
    have htw := mem_powerset.1 ht
    rw [prod_boole, prod_const, card_sdiff_of_subset htw]
    have hiff : (∀ v ∈ t, baseKey B N h v < baseKey B N h w) ↔
        isLast (baseKey B N h) (insert w t) w := by
      unfold isLast
      constructor
      · intro hh v hv hvw
        rcases mem_insert.1 hv with rfl | hv'
        · exact absurd rfl hvw
        · exact hh v hv'
      · intro hh v hv
        exact hh v (mem_insert_of_mem hv) (ne_of_mem_erase (htw hv))
    by_cases hl : isLast (baseKey B N h) (insert w t) w
    · rw [if_pos (hiff.2 hl), if_pos hl, one_mul]
    · rw [if_neg (fun h' => hl (hiff.1 h')), if_neg hl, zero_mul]
  rw [sum_congr rfl (fun h _ => e1 h), sum_comm]
  refine sum_congr rfl fun t ht => ?_
  have htw := mem_powerset.1 ht
  have hwt : w ∉ t := fun h => (mem_erase.1 (htw h)).1 rfl
  have hcardA : (insert w t).card = t.card + 1 := card_insert_of_notMem hwt
  have hct : t.card ≤ (T.erase w).card := card_le_card htw
  have hTe : (T.erase w).card = T.card - 1 := card_erase_of_mem hw
  apply Int.eq_ediv_of_mul_eq_right (by positivity)
  rcases Nat.eq_zero_or_pos t.card with h0 | hpos
  · rw [card_eq_zero.1 h0]
    simp only [card_empty, Nat.cast_zero, zero_add, one_mul, Nat.sub_zero]
    refine sum_congr rfl fun h _ => ?_
    have : isLast (baseKey B N h) (insert w ∅) w := by
      intro v hv hvw; simp at hv; exact absurd hv hvw
    rw [if_pos this]
  · have hb := baseline_balance B N hr hDN hNbig (insert w t) (by omega) (by omega) w
      (mem_insert_self w t) ((T.erase w).card - t.card) (by omega)
    rw [hcardA] at hb
    push_cast at hb
    exact hb

theorem base_sym (N : ℕ) (hr : 2 ≤ r) (hDN : B.len ∣ N)
    (hNbig : LL r * (JeffriesHypertournaments.CC r * B.len) ≤ N) (T : Finset (Fin n)) (hT : T ∈ games n r)
    (w w' : Fin n) (hw : w ∈ T) (hw' : w' ∈ T) :
    ∑ h ∈ range (N * (LL r + 1)), (contrib (baseKey B N h) h T w : ℤ)
      = ∑ h ∈ range (N * (LL r + 1)), (contrib (baseKey B N h) h T w' : ℤ) := by
  rw [base_expand B N hr hDN hNbig T hT w hw, base_expand B N hr hDN hNbig T hT w' hw']
  have hc : (T.erase w).card = (T.erase w').card := by
    rw [card_erase_of_mem hw, card_erase_of_mem hw']
  set W : ℕ → ℤ := fun u => (∑ h ∈ range (N * (LL r + 1)), (h : ℤ) ^ ((T.erase w).card - u)) /
    (u + 1) with hW
  have e1 : ∀ t ∈ (T.erase w).powerset,
      (∑ h ∈ range (N * (LL r + 1)), (h : ℤ) ^ ((T.erase w).card - t.card)) / (t.card + 1)
        = W t.card := fun t _ => rfl
  have e2 : ∀ t ∈ (T.erase w').powerset,
      (∑ h ∈ range (N * (LL r + 1)), (h : ℤ) ^ ((T.erase w').card - t.card)) / (t.card + 1)
        = W t.card := fun t _ => by rw [hW, hc]
  rw [sum_congr rfl e1, sum_congr rfl e2, sum_powerset_apply_card, sum_powerset_apply_card, hc]

/-- **Core theorem** for a fixed field: the exact win counts of the constructed dice. -/
theorem core_exact (N : ℕ) (hr : 2 ≤ r) (hDN : B.len ∣ N)
    (hNbig : LL r * (JeffriesHypertournaments.CC r * B.len) ≤ N) (ρ : Finset (Fin n) → Fin n → ℕ)
    (T : Finset (Fin n)) (hT : T ∈ games n r) (w : Fin n) (hw : w ∈ T) :
    (wins (fun v (a : Fin (N * (LL r + 1))) => labN (finalKey B N ρ) v a) T w : ℤ) * T.card
      = ((N * (LL r + 1) : ℕ) : ℤ) ^ T.card
        + T.card * (((T.filter (fun j => ρ T j < ρ T w)).card : ℤ)
          - (T.filter (fun i => ρ T w < ρ T i)).card) := by
  set F := N * (LL r + 1)
  set lab : Fin n → Fin F → ℕ := fun v a => labN (finalKey B N ρ) v a
  set b := ∑ h ∈ range F, (contrib (baseKey B N h) h T w : ℤ)
  have hwin : ∀ w' ∈ T, (wins lab T w' : ℤ) = b + delta ρ T w' := by
    intro w' hw'
    rw [wins_eq_sum (finalKey B N ρ) T w' hw']
    push_cast
    rw [score_final_eq B N hr hNbig ρ T hT w' hw', base_sym B N hr hDN hNbig T hT w' w hw' hw]
  have hsum := sum_wins lab (fun v a w b h => (labN_inj _ (finalKey_inj B N ρ) v w a b h).1) T
    ⟨w, hw⟩
  have hsumZ : ∑ w' ∈ T, (wins lab T w' : ℤ) = (F : ℤ) ^ T.card := by exact_mod_cast hsum
  rw [sum_congr rfl hwin, sum_add_distrib, sum_delta, add_zero, sum_const, nsmul_eq_mul] at hsumZ
  rw [hwin w hw, ← delta_eq ρ T w hw, ← hsumZ]
  ring

end Scores
/-! ## The short block -/

section Short

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n r : ℕ}

/-- The players of a setup with `n + r` points: the last `r` points are auxiliary. -/
def players (Q : Setup (n + r) r K) : Setup n r K where
  ι v := Q.ι (Fin.castAdd r v)
  ι_inj := Q.ι_inj.comp (Fin.castAdd_injective n r)
  ι_ne _ := Q.ι_ne _
  num := Q.num
  num_zero := Q.num_zero
  hr := Q.hr

/-- The values of the polynomial with coefficient vector `c` at the `r` auxiliary points. -/
def auxVal (Q : Setup (n + r) r K) (c : Fin r → K) : Fin r → K :=
  fun j => val r c (Q.ι (Fin.natAdd n j))

theorem auxVal_bijective (Q : Setup (n + r) r K) : Function.Bijective (auxVal Q) := by
  classical
  refine Finite.surjective_iff_bijective.1 fun w => ?_
  let A : Finset (Fin (n + r)) := univ.map (Fin.natAddEmb n)
  have hA : A.card ≤ r := by simp [A]
  obtain ⟨c, hc⟩ := Φ_surj Q A hA
    (fun v => Fin.addCases (fun _ => 0) (fun j => w j) v.1)
  refine ⟨c, funext fun j => ?_⟩
  have h := congrFun hc ⟨Fin.natAdd n j, by simp [A]⟩
  simpa [Φ, auxVal] using h

/-- Coefficient vectors are numbered by the base-`q` integer whose digits are the numbers of the
values at the auxiliary points. -/
noncomputable def coeffIdx (Q : Setup (n + r) r K) : (Fin r → K) ≃ Fin (Fintype.card K ^ r) :=
  ((Equiv.ofBijective _ (auxVal_bijective Q)).trans (Equiv.arrowCongr (Equiv.refl _) Q.num)).trans
    finFunctionFinEquiv

theorem coeffIdx_val (Q : Setup (n + r) r K) (c : Fin r → K) :
    (coeffIdx Q c : ℕ)
      = ∑ j : Fin r, (Q.num (val r c (Q.ι (Fin.natAdd n j))) : ℕ) * Fintype.card K ^ (j : ℕ) := by
  simp [coeffIdx, auxVal]

theorem card_perm_fin (r : ℕ) : Fintype.card (Equiv.Perm (Fin r)) = r.factorial := by
  simp [Fintype.card_perm]

/-- A numbering of the permutations of the `r` slots. -/
noncomputable def permIdx (r : ℕ) : Equiv.Perm (Fin r) ≃ Fin r.factorial :=
  Fintype.equivFinOfCardEq (card_perm_fin r)

/-- The permutation at index `e`: its number is the digit-sum class of `e`. -/
noncomputable def permAt (r e : ℕ) : Equiv.Perm (Fin r) :=
  (permIdx r).symm ⟨cls r.factorial (r - 1) e, cls_lt r.factorial_pos _ _⟩

/-- Fixed polynomial: Prouhet's classes replace the indicator that `i` is last by the share of
`i` in the maximum. -/
theorem sum_perm (P : Setup n r K) (σ : Equiv.Perm (Fin r)) (c : Fin r → K) (A : Finset (Fin n))
    (i : Fin n) (hi : i ∈ A) (k : ℕ) (hk : k < r - 1) (s d : ℕ) :
    ∑ e ∈ range (r.factorial ^ (r - 1)),
        (if isLast (famKey P σ (c, permAt r e)) A i then ((s + d * e : ℕ) : ℚ) ^ k else 0)
      = G P A ⟨i, hi⟩ (Φ P A c) *
          ∑ e ∈ range (r.factorial ^ (r - 1)), ((s + d * e : ℕ) : ℚ) ^ k := by
  set m := r.factorial with hm
  have hm0 : 0 < m := r.factorial_pos
  set R := range (m ^ (r - 1))
  set T := ∑ e ∈ R, ((s + d * e : ℕ) : ℚ) ^ k
  let clsF : ℕ → Fin m := fun z => ⟨cls m (r - 1) z, cls_lt hm0 _ _⟩
  -- the weights of every class have vanishing sums against the power
  have hwt : ∀ a : Fin m, ∑ e ∈ R, (wt m (r - 1) a e : ℚ) * ((s + d * e : ℕ) : ℚ) ^ k = 0 := by
    intro a
    have hexp : ∀ e : ℕ, (wt m (r - 1) a e : ℚ) * ((s + d * e : ℕ) : ℚ) ^ k
        = ∑ j ∈ range (k + 1), ((d : ℚ) ^ j * (s : ℚ) ^ (k - j) * (k.choose j : ℚ)) *
            ((wt m (r - 1) a e * (e : ℤ) ^ j : ℤ) : ℚ) := by
      intro e
      push_cast
      rw [add_comm (s : ℚ), add_pow, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      ring
    simp_rw [hexp]
    rw [sum_comm]
    refine sum_eq_zero fun j hj => ?_
    rw [← mul_sum, ← Int.cast_sum,
      prouhet hm0 (r - 1) j a (by have := mem_range.1 hj; omega) a.isLt]
    simp
  have hclass : ∀ a : Fin m, (m : ℚ) * ∑ e ∈ R with clsF e = a, ((s + d * e : ℕ) : ℚ) ^ k = T := by
    intro a
    have h := hwt a
    simp only [wt, Int.cast_sub, Int.cast_one, sub_mul, one_mul, sum_sub_distrib] at h
    rw [sub_eq_zero] at h
    rw [mul_sum, sum_filter]
    refine Eq.trans (sum_congr rfl fun e _ => ?_) h
    by_cases hz : cls m (r - 1) e = a
    · have : clsF e = a := Fin.ext hz
      simp [this, hz]
    · have : ¬ clsF e = a := fun h' => hz (congrArg Fin.val h')
      simp [this, hz]
  have hfib : ∑ e ∈ R,
        (if isLast (famKey P σ (c, permAt r e)) A i then ((s + d * e : ℕ) : ℚ) ^ k else 0)
      = ∑ a : Fin m, if isLast (famKey P σ (c, (permIdx r).symm a)) A i then
          ∑ e ∈ R with clsF e = a, ((s + d * e : ℕ) : ℚ) ^ k else 0 := by
    rw [← sum_fiberwise R clsF]
    refine sum_congr rfl fun a _ => ?_
    have hk' : ∀ e ∈ R.filter (fun e => clsF e = a), permAt r e = (permIdx r).symm a := by
      intro e he
      rw [← (mem_filter.1 he).2]; rfl
    by_cases hl : isLast (famKey P σ (c, (permIdx r).symm a)) A i
    · rw [if_pos hl]
      exact sum_congr rfl fun e he => by rw [hk' e he, if_pos hl]
    · rw [if_neg hl]
      exact sum_eq_zero fun e he => by rw [hk' e he, if_neg hl]
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm0.ne'
  apply mul_left_cancel₀ hmQ
  have hcount : (m : ℚ) * G P A ⟨i, hi⟩ (Φ P A c) = _ := (count_perm P σ c A i hi).symm
  rw [hfib, mul_sum, ← mul_assoc, hcount]
  have : ∀ a : Fin m, (m : ℚ) * (if isLast (famKey P σ (c, (permIdx r).symm a)) A i then
        ∑ e ∈ R with clsF e = a, ((s + d * e : ℕ) : ℚ) ^ k else 0)
      = (if isLast (famKey P σ (c, (permIdx r).symm a)) A i then 1 else 0) * T := by
    intro a
    split_ifs
    · rw [hclass a, one_mul]
    · simp
  rw [sum_congr rfl (fun a _ => this a), ← sum_mul,
    Equiv.sum_comp (permIdx r).symm
      (fun π => if isLast (famKey P σ (c, π)) A i then (1 : ℚ) else 0), sum_boole]

/-- The share of the maximum is equivariant under exchanging two players. -/
theorem G_swap (P : Setup n r K) (A : Finset (Fin n)) (i i' : A) (w : A → K) :
    G P A i (fun v => w (Equiv.swap i i' v)) = G P A i' w := by
  unfold G
  simp only [Equiv.swap_apply_left]
  have hc : (∀ v : A, (P.num (w (Equiv.swap i i' v)) : ℕ) ≤ P.num (w i')) ↔
      ∀ v : A, (P.num (w v) : ℕ) ≤ P.num (w i') :=
    (Equiv.swap i i').forall_congr_right (q := fun v => (P.num (w v) : ℕ) ≤ P.num (w i'))
  have hcard : (univ.filter (fun v : A => w (Equiv.swap i i' v) = w i')).card
      = (univ.filter (fun v : A => w v = w i')).card := by
    refine card_nbij' (Equiv.swap i i') (Equiv.swap i i') ?_ ?_ ?_ ?_
    · intro v hv; simpa using hv
    · intro v hv; simpa using hv
    · intro v _; simp
    · intro v _; simp
  simp only [hc, hcard]

/-- The factor belonging to one choice in the expansion of a power of
`a + ∑ j, u j * (digit j)`: the constant `a`, or the term of one digit. -/
def factor (Q : Setup (n + r) r K) (a : ℚ) (u : Fin r → ℚ) (y : Fin (n + r) → K) :
    Option (Fin r) → ℚ
  | none => a
  | some j => u j * ((Q.num (y (Fin.natAdd n j)) : ℕ) : ℚ)

/-- For one monomial in at most `r - |A|` digits, all members of `A` have the same weighted share
of the maximum: the values on `A` and at the auxiliary points of the monomial are independent
and uniform. -/
theorem monomial_symm (Q : Setup (n + r) r K) (A : Finset (Fin n)) (i i' : A) (k : ℕ)
    (hk : A.card + k ≤ r) (a : ℚ) (u : Fin r → ℚ) (p : Fin k → Option (Fin r)) :
    ∑ c : Fin r → K, G (players Q) A i (Φ (players Q) A c) *
        ∏ t, factor Q a u (fun x => val r c (Q.ι x)) (p t)
      = ∑ c : Fin r → K, G (players Q) A i' (Φ (players Q) A c) *
        ∏ t, factor Q a u (fun x => val r c (Q.ι x)) (p t) := by
  classical
  let pt : Option (Fin r) → Fin (n + r) := fun o => o.elim (Fin.castAdd r i.1) (Fin.natAdd n)
  let D : Finset (Fin (n + r)) := A.map (Fin.castAddEmb r) ∪ univ.image (fun t => pt (p t))
  have hD : D.card ≤ r := by
    refine (card_union_le _ _).trans ?_
    rw [card_map]
    have : (univ.image (fun t => pt (p t))).card ≤ k := card_image_le.trans (by simp)
    omega
  have hAD : ∀ v ∈ A, Fin.castAdd r v ∈ D := fun v hv =>
    mem_union_left _ (mem_map.2 ⟨v, hv, rfl⟩)
  have hpD : ∀ t, pt (p t) ∈ D := fun t => mem_union_right _ (mem_image.2 ⟨t, mem_univ _, rfl⟩)
  -- extension of a function on `D` by zero
  let W : (D → K) → Fin (n + r) → K := fun w x => if h : x ∈ D then w ⟨x, h⟩ else 0
  have hW : ∀ c, ∀ x ∈ D, W (Φ Q D c) x = val r c (Q.ι x) := by
    intro c x hx; simp [W, hx, Φ]
  let H : A → (D → K) → ℚ := fun a' w =>
    G (players Q) A a' (fun v => W w (Fin.castAdd r v)) * ∏ t, factor Q a u (W w) (p t)
  have hH : ∀ a' : A, ∀ c, G (players Q) A a' (Φ (players Q) A c) *
        ∏ t, factor Q a u (fun x => val r c (Q.ι x)) (p t) = H a' (Φ Q D c) := by
    intro a' c
    simp only [H]
    congr 1
    · congr 1
      funext v
      rw [hW c _ (hAD v v.2)]; rfl
    · refine prod_congr rfl fun t _ => ?_
      have := hpD t
      rcases hpt : p t with _ | j
      · rfl
      · rw [hpt] at this
        have hj : Fin.natAdd n j ∈ D := this
        simp only [factor]
        rw [hW c _ hj]
  simp_rw [hH]
  rw [sum_uniform Q D hD (H i), sum_uniform Q D hD (H i')]
  congr 1
  let e : D := ⟨Fin.castAdd r i.1, hAD _ i.2⟩
  let e' : D := ⟨Fin.castAdd r i'.1, hAD _ i'.2⟩
  rw [← Equiv.sum_comp (Equiv.arrowCongr (Equiv.swap e e') (Equiv.refl K)) (H i)]
  refine sum_congr rfl fun w _ => ?_
  have hWs : ∀ x : D, W ((Equiv.arrowCongr (Equiv.swap e e') (Equiv.refl K)) w) x
      = W w (Equiv.swap e e' x) := by
    intro x; simp [W, Equiv.arrowCongr]
  simp only [H]
  congr 1
  · rw [← G_swap (players Q) A i i']
    congr 1
    funext v
    rw [hWs ⟨Fin.castAdd r v, hAD v v.2⟩]
    congr 1
    by_cases h1 : v = i
    · subst h1
      rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
    · by_cases h2 : v = i'
      · subst h2
        rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne]
        · intro h
          exact h1 (Subtype.ext (Fin.castAdd_injective n r (congrArg Subtype.val h)))
        · intro h
          exact h2 (Subtype.ext (Fin.castAdd_injective n r (congrArg Subtype.val h)))
  · refine prod_congr rfl fun t _ => ?_
    have := hpD t
    rcases hpt : p t with _ | j
    · rfl
    · rw [hpt] at this
      have hj : Fin.natAdd n j ∈ D := this
      simp only [factor]
      have hne : ∀ v : Fin n, Fin.natAdd n j ≠ Fin.castAdd r v := by
        intro v h
        have := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
      rw [hWs ⟨Fin.natAdd n j, hj⟩, Equiv.swap_apply_of_ne_of_ne]
      · exact fun h => hne _ (congrArg Subtype.val h)
      · exact fun h => hne _ (congrArg Subtype.val h)

/-- Fixed digit part `e`: averaged over all polynomials, every member of `A` has the share
`1/|A|` of the maximum, also against the `k`-th powers of the layer indices, `|A| + k ≤ r`. -/
theorem sum_coeff (Q : Setup (n + r) r K) (A : Finset (Fin n)) (i : A) (k : ℕ)
    (hk : A.card + k ≤ r) (s d : ℕ) :
    (A.card : ℚ) * ∑ c : Fin r → K, G (players Q) A i (Φ (players Q) A c) *
        ((s + d * (coeffIdx Q c : ℕ) : ℕ) : ℚ) ^ k
      = ∑ c : Fin r → K, ((s + d * (coeffIdx Q c : ℕ) : ℕ) : ℚ) ^ k := by
  classical
  let u : Fin r → ℚ := fun j => (d : ℚ) * (Fintype.card K : ℚ) ^ (j : ℕ)
  have hpow : ∀ c : Fin r → K, ((s + d * (coeffIdx Q c : ℕ) : ℕ) : ℚ) ^ k
      = ∑ p : Fin k → Option (Fin r),
          ∏ t, factor Q s u (fun x => val r c (Q.ι x)) (p t) := by
    intro c
    have h1 : ((s + d * (coeffIdx Q c : ℕ) : ℕ) : ℚ)
        = ∑ o : Option (Fin r), factor Q s u (fun x => val r c (Q.ι x)) o := by
      rw [Fintype.sum_option, coeffIdx_val]
      push_cast
      rw [mul_sum]
      simp only [factor, u]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      ring
    rw [h1, sum_pow', Fintype.piFinset_univ]
  have hsym : ∀ i' : A, ∑ c : Fin r → K, G (players Q) A i' (Φ (players Q) A c) *
        ((s + d * (coeffIdx Q c : ℕ) : ℕ) : ℚ) ^ k
      = ∑ c : Fin r → K, G (players Q) A i (Φ (players Q) A c) *
        ((s + d * (coeffIdx Q c : ℕ) : ℕ) : ℚ) ^ k := by
    intro i'
    simp_rw [hpow, mul_sum]
    rw [sum_comm, sum_comm (s := (univ : Finset (Fin r → K)))]
    exact sum_congr rfl fun p _ => monomial_symm Q A i' i k hk s u p
  have hall : (A.card : ℚ) * ∑ c : Fin r → K, G (players Q) A i (Φ (players Q) A c) *
        ((s + d * (coeffIdx Q c : ℕ) : ℕ) : ℚ) ^ k
      = ∑ i' : A, ∑ c : Fin r → K, G (players Q) A i' (Φ (players Q) A c) *
        ((s + d * (coeffIdx Q c : ℕ) : ℕ) : ℚ) ^ k := by
    rw [sum_congr rfl (fun i' _ => hsym i'), sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  rw [hall, sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_mul, sum_G_over_i (players Q) A ⟨i.1, i.2⟩, one_mul]

/-- Length of the short block. -/
def shortLen (r : ℕ) (K : Type*) [Fintype K] : ℕ :=
  Fintype.card K ^ r * r.factorial ^ (r - 1)

/-- The family member at local index `z = b + q^r e`. -/
noncomputable def shortFam (Q : Setup (n + r) r K) (z : ℕ) : Fam r K :=
  ((coeffIdx Q).symm ⟨z % Fintype.card K ^ r, Nat.mod_lt _ (pow_pos Fintype.card_pos _)⟩,
    permAt r (z / Fintype.card K ^ r))

theorem shortFam_add (Q : Setup (n + r) r K) (c : Fin r → K) (e : ℕ) :
    shortFam Q ((coeffIdx Q c : ℕ) + Fintype.card K ^ r * e) = (c, permAt r e) := by
  have hb := (coeffIdx Q c).isLt
  unfold shortFam
  refine Prod.ext ?_ ?_
  · simp only
    rw [Equiv.symm_apply_eq]
    exact Fin.ext (by simp only [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hb)
  · simp only
    rw [Nat.add_mul_div_left _ _ (pow_pos Fintype.card_pos _), Nat.div_eq_of_lt hb, zero_add]

theorem permAt_permIdx (hr : 2 ≤ r) (π : Equiv.Perm (Fin r)) : permAt r (permIdx r π) = π := by
  unfold permAt
  rw [Equiv.symm_apply_eq]
  exact Fin.ext (cls_of_lt _ _ (by omega) (Fin.isLt _))

/-- A sum over the short block as a double sum over the digit part and the polynomials. -/
theorem sum_short {M : Type*} [AddCommMonoid M] (Q : Setup (n + r) r K) (f : ℕ → M) :
    ∑ z ∈ range (shortLen r K), f z
      = ∑ e ∈ range (r.factorial ^ (r - 1)), ∑ c : Fin r → K,
          f ((coeffIdx Q c : ℕ) + Fintype.card K ^ r * e) := by
  rw [shortLen, sum_range_mul_split]
  refine sum_congr rfl fun e _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun b => f (b + Fintype.card K ^ r * e)),
    ← Equiv.sum_comp (coeffIdx Q)]

/-- **Balance of the short block.** -/
theorem short_balance (Q : Setup (n + r) r K) (hr : 2 ≤ r) (σ : Equiv.Perm (Fin r))
    (A : Finset (Fin n)) (hA : A.card ≤ r) (i : Fin n) (hi : i ∈ A) (k : ℕ)
    (hk : k ≤ r - A.card) (hk2 : k ≤ r - 2) (s0 c0 : ℕ) :
    (A.card : ℤ) * ∑ z ∈ range (shortLen r K),
        (if isLast (famKey (players Q) σ (shortFam Q z)) A i then
          ((s0 + c0 * z : ℕ) : ℤ) ^ k else 0)
      = ∑ z ∈ range (shortLen r K), ((s0 + c0 * z : ℕ) : ℤ) ^ k := by
  have hQ : (A.card : ℚ) * ∑ z ∈ range (shortLen r K),
        (if isLast (famKey (players Q) σ (shortFam Q z)) A i then
          ((s0 + c0 * z : ℕ) : ℚ) ^ k else 0)
      = ∑ z ∈ range (shortLen r K), ((s0 + c0 * z : ℕ) : ℚ) ^ k := by
    rw [sum_short Q, sum_short Q]
    simp_rw [shortFam_add]
    have e1 : ∀ b e : ℕ, s0 + c0 * (b + Fintype.card K ^ r * e)
        = (s0 + c0 * b) + (c0 * Fintype.card K ^ r) * e := fun b e => by ring
    have e2 : ∀ b e : ℕ, s0 + c0 * (b + Fintype.card K ^ r * e)
        = (s0 + c0 * Fintype.card K ^ r * e) + c0 * b := fun b e => by ring
    rw [sum_comm]
    have h1 : ∀ c : Fin r → K, ∑ e ∈ range (r.factorial ^ (r - 1)),
          (if isLast (famKey (players Q) σ (c, permAt r e)) A i then
            ((s0 + c0 * ((coeffIdx Q c : ℕ) + Fintype.card K ^ r * e) : ℕ) : ℚ) ^ k else 0)
        = ∑ e ∈ range (r.factorial ^ (r - 1)),
            G (players Q) A ⟨i, hi⟩ (Φ (players Q) A c) *
              ((s0 + c0 * ((coeffIdx Q c : ℕ) + Fintype.card K ^ r * e) : ℕ) : ℚ) ^ k := by
      intro c
      simp_rw [e1]
      rw [sum_perm (players Q) σ c A i hi k (by omega), mul_sum]
    rw [sum_congr rfl (fun c _ => h1 c), sum_comm, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    simp_rw [e2]
    exact sum_coeff Q A ⟨i, hi⟩ k (by omega) _ _
  exact_mod_cast hQ

/-- The short block: `q^r (r!)^(r-1)` layers for a field with `q` elements. -/
noncomputable def shortBlock (Q : Setup (n + r) r K) (hr : 2 ≤ r) : Block (players Q) where
  len := shortLen r K
  len_pos := Nat.mul_pos (pow_pos Fintype.card_pos _) (pow_pos r.factorial_pos _)
  fam := shortFam Q
  idx x := (coeffIdx Q x.1 : ℕ) + Fintype.card K ^ r * (permIdx r x.2 : ℕ)
  idx_lt x := by
    have h1 := (coeffIdx Q x.1).isLt
    have h2 : (permIdx r x.2 : ℕ) + 1 ≤ r.factorial ^ (r - 1) :=
      le_trans (permIdx r x.2).isLt (Nat.le_self_pow (by omega) _)
    have h3 := Nat.mul_le_mul_left (Fintype.card K ^ r) h2
    rw [Nat.mul_succ] at h3
    unfold shortLen
    omega
  fam_idx x := by rw [shortFam_add, permAt_permIdx hr]
  balance := short_balance Q hr

end Short

/-! ## The face count -/

section Main

/-- The constant `C(r)` in the bound `F ≤ C(r) n^r`. -/
def constC (r : ℕ) : ℕ :=
  LL r * JeffriesHypertournaments.CC r * ((2 * (r + 1)) ^ r * r.factorial ^ (r - 1)) * (LL r + 1)

/-- The number of faces: `(L + 1) L r^2` short blocks over the field with
`2^(⌊log₂ (n + r)⌋ + 1)` elements. -/
def faces (n r : ℕ) : ℕ :=
  LL r * JeffriesHypertournaments.CC r * ((2 ^ (Nat.log 2 (n + r) + 1)) ^ r * r.factorial ^ (r - 1)) * (LL r + 1)

theorem faces_pos (n r : ℕ) (hr : 2 ≤ r) : 0 < faces n r := by
  have h1 : 0 < LL r := by
    have : 2 ^ 1 ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    unfold LL; omega
  have h2 : 0 < JeffriesHypertournaments.CC r := by unfold JeffriesHypertournaments.CC; positivity
  unfold faces
  positivity

theorem faces_le (n r : ℕ) (hn : 1 ≤ n) : faces n r ≤ constC r * n ^ r := by
  have hq : 2 ^ (Nat.log 2 (n + r) + 1) ≤ 2 * (r + 1) * n := by
    have := Nat.pow_log_le_self 2 (x := n + r) (by omega)
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_left r hn]
  have h := Nat.pow_le_pow_left hq r
  calc faces n r ≤ LL r * JeffriesHypertournaments.CC r * ((2 * (r + 1) * n) ^ r * r.factorial ^ (r - 1)) * (LL r + 1) := by
        unfold faces; gcongr
    _ = constC r * n ^ r := by unfold constC; rw [mul_pow]; ring

/-- **Exact scores with polynomially many faces.** There is a function `C` such that for all
`n ≥ 1` and `r ≥ 2` some positive `F ≤ C(r) n^r` works for every family of rank functions `ρ S`:
there are `n` dice with `F` faces each, face `a` of every die labelled from the block
`n*a+1, …, n*a+n`, all labels distinct, such that in every game `S` of `2` to `r` players the
number of winning tuples of `i ∈ S` is
`F^s/s + #{j ∈ S : j ranked below i} - #{j ∈ S : j ranked above i}`, `s = |S|`. -/
theorem exists_dice_exact_polynomial :
    ∃ C : ℕ → ℕ, ∀ n r : ℕ, 1 ≤ n → 2 ≤ r → ∃ F : ℕ, 0 < F ∧ F ≤ C r * n ^ r ∧
      ∀ ρ : Finset (Fin n) → Fin n → ℕ, ∃ lab : Fin n → Fin F → ℕ,
        (∀ v (a : Fin F), n * (a : ℕ) + 1 ≤ lab v a ∧ lab v a ≤ n * (a : ℕ) + n) ∧
        (∀ v (a : Fin F) w b, lab v a = lab w b → v = w ∧ a = b) ∧
        ∀ S : Finset (Fin n), 2 ≤ S.card → S.card ≤ r → ∀ i ∈ S,
          (wins lab S i : ℤ) * S.card
            = (F : ℤ) ^ S.card
              + S.card * (((S.filter (fun j => ρ S j < ρ S i)).card : ℤ)
                - (S.filter (fun j => ρ S i < ρ S j)).card) := by
  refine ⟨constC, fun n r hn hr => ⟨faces n r, faces_pos n r hr, faces_le n r hn, fun ρ => ?_⟩⟩
  set B := shortBlock (fieldSetup (n + r) r (by omega)) hr
  set N := LL r * JeffriesHypertournaments.CC r * B.len
  have hF : faces n r = N * (LL r + 1) := by
    simp only [faces, N, B, shortBlock, shortLen]
    rw [card_gf _ (by omega)]
  have hDN : B.len ∣ N := Dvd.intro_left _ rfl
  have hNbig : LL r * (JeffriesHypertournaments.CC r * B.len) ≤ N := by rw [← mul_assoc]
  rw [hF]
  refine ⟨fun v a => labN (finalKey B N ρ) v a, ?_, ?_, ?_⟩
  · intro v a
    have := pos_lt (finalKey B N ρ a) v
    simp only [labN]
    omega
  · intro v a w b h
    have := labN_inj _ (finalKey_inj B N ρ) v w a b h
    exact ⟨this.1, Fin.ext this.2⟩
  · intro S h2 hr' i hi
    exact core_exact B N hr hDN hNbig ρ S (mem_filter.2 ⟨mem_univ _, h2, hr'⟩) i hi

/-- **Jeffries's Conjecture 6.27 for all sizes `2..r`, with polynomially many faces.** There is a
function `C` such that for all `n ≥ 1` and `r ≥ 2` some positive `F ≤ C(r) n^r` works for every
prescription of a weak order (`R S i j` says that `i` ranks at most as high as `j`) on each set
`S` of `2..r` players: there are `n` dice with `F` faces each and pairwise distinct positive
integer labels such that `wins S i ≤ wins S j ↔ R S i j` for all `i j ∈ S`. -/
theorem jeffries_conjecture_6_27_polynomial :
    ∃ C : ℕ → ℕ, ∀ n r : ℕ, 1 ≤ n → 2 ≤ r → ∃ F : ℕ, 0 < F ∧ F ≤ C r * n ^ r ∧
      ∀ R : Finset (Fin n) → Fin n → Fin n → Prop,
        (∀ S : Finset (Fin n), 2 ≤ S.card → S.card ≤ r →
          (∀ i ∈ S, ∀ j ∈ S, R S i j ∨ R S j i) ∧
          (∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, R S i j → R S j k → R S i k)) →
        ∃ lab : Fin n → Fin F → ℕ,
          (∀ v a, 0 < lab v a) ∧
          (∀ v a w b, lab v a = lab w b → v = w ∧ a = b) ∧
          ∀ S : Finset (Fin n), 2 ≤ S.card → S.card ≤ r → ∀ i ∈ S, ∀ j ∈ S,
            (wins lab S i ≤ wins lab S j ↔ R S i j) := by
  classical
  obtain ⟨C, hC⟩ := exists_dice_exact_polynomial
  refine ⟨C, fun n r hn hr => ?_⟩
  obtain ⟨F, hF, hFC, hdice⟩ := hC n r hn hr
  refine ⟨F, hF, hFC, fun R hR => ?_⟩
  -- the rank of `i` in `S` is the number of members ranked at most as high
  set ρ : Finset (Fin n) → Fin n → ℕ := fun S i => (S.filter (fun k => R S k i)).card with hρ
  obtain ⟨lab, hbd, hinj, hform⟩ := hdice ρ
  refine ⟨lab, fun v a => by have := (hbd v a).1; omega, hinj, fun S h2 hr' i hi j hj => ?_⟩
  have hs : (0 : ℤ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
  have hord : wins lab S j < wins lab S i ↔ ρ S j < ρ S i := by
    rw [← shift_lt_iff S (ρ S) j i hj, ← Int.ofNat_lt, ← mul_lt_mul_iff_left₀ hs,
      hform S h2 hr' i hi, hform S h2 hr' j hj, add_lt_add_iff_left, mul_lt_mul_iff_right₀ hs]
  obtain ⟨htot, htr⟩ := hR S h2 hr'
  rw [← not_lt, hord]
  constructor
  · intro h
    by_contra hab
    refine h (card_lt_card ((ssubset_iff_of_subset fun k hk => ?_).2 ⟨i, ?_, ?_⟩))
    · simp only [mem_filter] at hk ⊢
      exact ⟨hk.1, htr k hk.1 j hj i hi hk.2 ((htot i hi j hj).resolve_left hab)⟩
    · simp only [mem_filter]; exact ⟨hi, (htot i hi i hi).elim id id⟩
    · simp only [mem_filter, not_and]; exact fun _ => hab
  · intro hab
    refine not_lt.2 (card_le_card fun k hk => ?_)
    simp only [mem_filter] at hk ⊢
    exact ⟨hk.1, htr k hk.1 i hi j hj hk.2 hab⟩

end Main

end JeffriesHypertournamentsPolynomial
-- ==== END JeffriesHypertournamentsPolynomial ====


lemma wins_eq {n F : ℕ} (L : Fin n → Fin F → ℕ) (S : Finset (Fin n)) (i : ↥S) :
    Prove2MePolynomialHypertournaments.wins L S i =
      JeffriesHypertournaments.wins L S i.val := by
  classical
  unfold Prove2MePolynomialHypertournaments.wins JeffriesHypertournaments.wins
  let A : Set (↥S → Fin F) := {a | ∀ j : ↥S, j ≠ i → L j (a j) < L i (a i)}
  let B : Finset (S → Fin F) := Finset.univ.filter (fun f : S → Fin F =>
    ∃ k : S, (k : Fin n) = i.val ∧ ∀ j : S, j ≠ k → L j (f j) < L k (f k))
  have hset : A = (↑B : Set (↥S → Fin F)) := by
    ext f
    simp only [A, B, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro h
      refine ⟨i, rfl, ?_⟩
      intro j hj
      exact h j hj
    · rintro ⟨k, hk, h⟩ j hj
      have hki : k = i := Subtype.ext hk
      subst hki
      exact h j hj
  change A.ncard = B.card
  rw [hset]
  exact Set.ncard_coe_finset B

theorem solution (r : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℕ, ∀ n : ℕ, r ≤ n → ∀ ρ : Ranks n,
      ∃ (F : ℕ) (L : Fin n → Fin F → ℕ), 0 < F ∧ F ≤ C * n ^ r ∧ layered L ∧
        ∀ S : Finset (Fin n), 2 ≤ S.card → S.card ≤ r → ∀ i : ↥S,
          (S.card : ℤ) * wins L S i = (F : ℤ) ^ S.card + S.card * score ρ S i := by
  obtain ⟨Cfun, hC⟩ := JeffriesHypertournamentsPolynomial.exists_dice_exact_polynomial
  refine ⟨Cfun r, ?_⟩
  intro n hrn ρ
  obtain ⟨F, hFpos, hFle, hdice⟩ := hC n r (by omega) hr
  obtain ⟨L, hLbd, hLinj, hcore⟩ := hdice ρ
  refine ⟨F, L, hFpos, hFle, ?_, ?_⟩
  · constructor
    · intro i k
      have h1 := hLbd i k
      refine ⟨?_, ?_⟩
      · have := h1.1
        rw [Nat.mul_comm n (k : ℕ)] at this
        omega
      · have := h1.2
        rw [Nat.mul_comm n (k : ℕ)] at this
        rw [Nat.add_mul, one_mul]
        exact this
    · intro k i j hij
      exact (hLinj i k j k hij).1
  · intro S h2 hS i
    have hw := wins_eq L S i
    have hform := hcore S h2 hS i.val i.2
    rw [hw]
    simpa [Prove2MePolynomialHypertournaments.score, mul_comm] using hform

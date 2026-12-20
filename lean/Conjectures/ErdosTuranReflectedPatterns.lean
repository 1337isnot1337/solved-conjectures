module

public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Equiv.Finset
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Erdős–Turán: a bounded representation set that lies in no bounded representation basis

Formalization of `results/erdos-turan-additive-basis/REFLECTED-PATTERNS.md`, Sections 1–3.

* `rep D U s` is `r_{D,U}(s)`, the number of ordered pairs `(a, u) ∈ D × U` with `a + u = s`.
* `pair_count_le_two` (reflection) and `extraction` (Pascal-sum interval bound) are Section 1.
* `reflected_patterns_self_cap_four`: Section 3 (self cap four, factor `8 (d+1)^3`).
* `reflected_patterns_self_cap_six`: Section 2 (self cap six, exact `∑_{i<k} C(d,i)`).

Section 3 uses radices `8 v_i`, `v_i = 2^(2^i)`, and the Sidon labels `b_m = 2^m`, so the tag
`T(b_m)` is the single digit `2 v_m` at position `m`. Sections 4–5 of the note, the grammar
theorem and the branching-program counting theorem are not formalized here.
-/

@[expose] public section

namespace ErdosTuranReflectedPatterns

open Finset

/-! ## Definitions -/

/-- `rep D U s` is `r_{D,U}(s)`: the number of ordered pairs `(a, u) ∈ D × U` with `a + u = s`. -/
noncomputable def rep (D U : Set ℕ) (s : ℕ) : ℕ :=
  Set.ncard {p : ℕ × ℕ | p.1 ∈ D ∧ p.2 ∈ U ∧ p.1 + p.2 = s}

/-- The Pascal sum `F(d,k) = ∑_{i<k} C(d,i)`. -/
def F (d k : ℕ) : ℕ := ∑ i ∈ range k, d.choose i

/-- Increasing in gaps: every triple `a < b < c` satisfies `b - a < c - b`. -/
def IncGaps (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → b - a < c - b

/-- Decreasing in gaps: every triple `a < b < c` satisfies `c - b < b - a`. -/
def DecGaps (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → c - b < b - a

lemma rep_set_finite (D U : Set ℕ) (s : ℕ) :
    {p : ℕ × ℕ | p.1 ∈ D ∧ p.2 ∈ U ∧ p.1 + p.2 = s}.Finite := by
  apply (Finset.finite_toSet (range (s + 1) ×ˢ range (s + 1))).subset
  rintro ⟨a, b⟩ ⟨-, -, h⟩
  simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
  omega

/-! ## Reflection -/

lemma card_le_two_of_no_chain (T : Finset ℕ)
    (h : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a < b → b < c → False) : T.card ≤ 2 := by
  by_contra hc
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := (Finset.two_lt_card_iff (s := T)).mp (by omega)
  rcases Nat.lt_or_gt_of_ne hab with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne hbc with h3 | h3 <;>
    first
    | exact h _ ha _ hb _ hc (by omega) (by omega)
    | exact h _ ha _ hc _ hb (by omega) (by omega)
    | exact h _ hb _ ha _ hc (by omega) (by omega)
    | exact h _ hb _ hc _ ha (by omega) (by omega)
    | exact h _ hc _ ha _ hb (by omega) (by omega)
    | exact h _ hc _ hb _ ha (by omega) (by omega)

/-- Reflection lemma: two increasing-in-gaps sets have mixed count at most two. -/
lemma pair_count_le_two {A B : Finset ℕ} (hA : IncGaps A) (hB : IncGaps B) (s : ℕ) :
    ((A ×ˢ B).filter (fun p => p.1 + p.2 = s)).card ≤ 2 := by
  classical
  calc ((A ×ˢ B).filter (fun p => p.1 + p.2 = s)).card
      ≤ (A.filter (fun a => a ≤ s ∧ s - a ∈ B)).card := by
        apply Finset.card_le_card_of_injOn Prod.fst
        · rintro ⟨a, b⟩ hp
          simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hp ⊢
          obtain ⟨⟨ha, hb⟩, h⟩ := hp
          refine ⟨ha, by omega, ?_⟩
          have : s - a = b := by omega
          rw [this]; exact hb
        · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' (h : a = a')
          simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hp hp'
          ext <;> simp <;> omega
    _ ≤ 2 := by
        apply card_le_two_of_no_chain
        intro a ha b hb c hc hab hbc
        simp only [mem_filter] at ha hb hc
        have h1 := hA a ha.1 b hb.1 c hc.1 hab hbc
        have h2 := hB (s - c) hc.2.2 (s - b) hb.2.2 (s - a) ha.2.2 (by omega) (by omega)
        omega

lemma IncGaps.mono {S T : Finset ℕ} (h : IncGaps T) (hST : S ⊆ T) : IncGaps S :=
  fun a ha b hb c hc => h a (hST ha) b (hST hb) c (hST hc)

lemma DecGaps.mono {S T : Finset ℕ} (h : DecGaps T) (hST : S ⊆ T) : DecGaps S :=
  fun a ha b hb c hc => h a (hST ha) b (hST hb) c (hST hc)

lemma incGaps_translate {S : Finset ℕ} (h : IncGaps S) (t : ℕ) :
    IncGaps (S.image (fun x => t + x)) := by
  intro a ha b hb c hc hab hbc
  simp only [mem_image] at ha hb hc
  obtain ⟨a, ha, rfl⟩ := ha
  obtain ⟨b, hb, rfl⟩ := hb
  obtain ⟨c, hc, rfl⟩ := hc
  have := h a ha b hb c hc (by omega) (by omega)
  omega

/-- Reflecting a decreasing-in-gaps set about `K` gives an increasing-in-gaps set. -/
lemma incGaps_reflect {Y : Finset ℕ} (h : DecGaps Y) (K : ℕ) (hK : ∀ y ∈ Y, y ≤ K) :
    IncGaps (Y.image (fun y => K - y)) := by
  intro a ha b hb c hc hab hbc
  simp only [mem_image] at ha hb hc
  obtain ⟨a, ha, rfl⟩ := ha
  obtain ⟨b, hb, rfl⟩ := hb
  obtain ⟨c, hc, rfl⟩ := hc
  have := hK a ha; have := hK b hb; have := hK c hc
  have := h c hc b hb a ha (by omega) (by omega)
  omega

/-! ## The Pascal-sum interval bound -/

lemma F_zero_right (d : ℕ) : F d 0 = 0 := by simp [F]

lemma F_succ_succ (d k : ℕ) : F (d + 1) (k + 1) = F d (k + 1) + F d k := by
  unfold F
  rw [sum_range_succ', sum_range_succ' (fun i => d.choose i)]
  simp only [Nat.choose_succ_succ, Nat.choose_zero_right, sum_add_distrib]
  ring

lemma F_pascal_sum (k d : ℕ) : F d (k + 1) = 1 + ∑ i ∈ range d, F i k := by
  induction d with
  | zero => simp [F, sum_range_succ']
  | succ d ih => rw [F_succ_succ, ih, sum_range_succ]; ring

/-- Extraction: a finite set in an interval of length `2^d` with no decreasing-in-gaps subset
of size `k+1` has at most `F(d,k)` elements. -/
theorem extraction (k : ℕ) : ∀ (d x : ℕ) (W : Finset ℕ),
    (∀ u ∈ W, x ≤ u ∧ u < x + 2 ^ d) →
    (∀ Y ⊆ W, DecGaps Y → Y.card ≤ k) → W.card ≤ F d k := by
  induction k with
  | zero =>
    intro d x W _ hY
    rw [F_zero_right]
    by_contra hne
    obtain ⟨u, hu⟩ := (Finset.card_pos (s := W)).mp (by omega)
    have := hY {u} (by simpa using hu) (by
      intro a ha b hb c hc hab hbc
      simp at ha hb; omega)
    simp at this
  | succ k ih =>
    intro d x W hW hY
    classical
    rcases W.eq_empty_or_nonempty with hWe | hWne
    · simp [hWe]
    set m := W.min' hWne with hm
    have hmW : m ∈ W := W.min'_mem hWne
    have hmle : ∀ u ∈ W, m ≤ u := fun u hu => W.min'_le u hu
    have hxm : x ≤ m := (hW m hmW).1
    have hcard : W.card = (W.erase m).card + 1 := (Finset.card_erase_add_one hmW).symm
    let f : ℕ → ℕ := fun u => Nat.log 2 (u - m)
    have hmaps : Set.MapsTo f ↑(W.erase m) ↑(range d) := by
      intro u hu
      simp only [coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at hu
      simp only [coe_range, Set.mem_Iio, f]
      have h1 := hmle u hu.1
      have h2 := (hW u hu.1).2
      have hlt : u - m < 2 ^ d := by omega
      have : u - m ≠ 0 := by omega
      exact (Nat.log_lt_iff_lt_pow (by norm_num) this).mpr hlt
    rw [hcard, Finset.card_eq_sum_card_fiberwise hmaps, F_pascal_sum, add_comm]
    gcongr with i hi
    -- the fiber over `i`
    set V := (W.erase m).filter (fun u => f u = i) with hV
    have hVint : ∀ u ∈ V, m + 2 ^ i ≤ u ∧ u < m + 2 ^ i + 2 ^ i := by
      intro u hu
      simp only [hV, mem_filter, mem_erase, f] at hu
      obtain ⟨⟨hne, huW⟩, hlog⟩ := hu
      have h1 := hmle u huW
      have hpos : u - m ≠ 0 := by omega
      have a1 := Nat.pow_log_le_self 2 hpos
      have a2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (u - m)
      rw [hlog] at a1 a2
      rw [pow_succ] at a2
      omega
    apply ih i (m + 2 ^ i) V hVint
    intro Y hYV hYdec
    have hYW : insert m Y ⊆ W := by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact hmW
      · have := hYV hu
        simp only [hV, mem_filter, mem_erase] at this
        exact this.1.2
    have hmY : m ∉ Y := by
      intro hm'
      have := hVint m (hYV hm'); omega
    have hdec : DecGaps (insert m Y) := by
      intro a ha b hb c hc hab hbc
      have hbY : b ∈ Y := by
        rcases mem_insert.mp hb with rfl | hb
        · rcases mem_insert.mp ha with rfl | ha
          · omega
          · have := hVint a (hYV ha); omega
        · exact hb
      have hcY : c ∈ Y := by
        rcases mem_insert.mp hc with rfl | hc
        · have := hVint b (hYV hbY); omega
        · exact hc
      rcases mem_insert.mp ha with rfl | haY
      · have := hVint b (hYV hbY); have := hVint c (hYV hcY); omega
      · exact hYdec a haY b hbY c hcY hab hbc
    have := hY _ hYW hdec
    rw [card_insert_of_notMem hmY] at this
    omega

/-! ## Carry-free mixed radix: radices `8 v_i` with `v_i = 2^(2^i)` -/

/-- The payload range of digit `i`: `v i = 2^(2^i)`. -/
def v (i : ℕ) : ℕ := 2 ^ (2 ^ i)

/-- The radix of digit `i`. -/
def R (i : ℕ) : ℕ := 8 * v i

/-- Place value of digit `i`. -/
def P (i : ℕ) : ℕ := ∏ j ∈ range i, R j

/-- The number with digits `c 0, …, c (n-1)`. -/
def val (n : ℕ) (c : ℕ → ℕ) : ℕ := ∑ i ∈ range n, c i * P i

/-- Digit `i` of `s` in the mixed radix. -/
def digit (s i : ℕ) : ℕ := s / P i % R i

lemma v_pos (i : ℕ) : 0 < v i := by unfold v; positivity

lemma two_le_v (i : ℕ) : 2 ≤ v i := by
  unfold v
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ (2 ^ i) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow

lemma R_pos (i : ℕ) : 0 < R i := by unfold R; have := v_pos i; omega

lemma P_succ (i : ℕ) : P (i + 1) = P i * R i := prod_range_succ _ _

lemma P_zero : P 0 = 1 := by simp [P]

lemma P_pos (i : ℕ) : 0 < P i := prod_pos (fun j _ => R_pos j)

lemma P_dvd {i j : ℕ} (h : i ≤ j) : P i ∣ P j :=
  prod_dvd_prod_of_subset _ _ _ (range_subset_range.mpr h)

lemma P_mono {i j : ℕ} (h : i ≤ j) : P i ≤ P j := Nat.le_of_dvd (P_pos j) (P_dvd h)

lemma lt_P (n : ℕ) : n < P n := by
  induction n with
  | zero => simp [P_zero]
  | succ n ih =>
    rw [P_succ]
    have : 2 ≤ R n := by unfold R; have := v_pos n; omega
    nlinarith

lemma val_succ (n : ℕ) (c : ℕ → ℕ) : val (n + 1) c = val n c + c n * P n := sum_range_succ _ _

lemma val_lt {n : ℕ} {c : ℕ → ℕ} (h : ∀ i < n, c i < R i) : val n c < P n := by
  induction n with
  | zero => simp [val, P_zero]
  | succ n ih =>
    rw [val_succ, P_succ]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    nlinarith

lemma digit_eq_zero {s i : ℕ} (h : s < P i) : digit s i = 0 := by
  simp [digit, Nat.div_eq_of_lt h]

lemma digit_val {n : ℕ} {c : ℕ → ℕ} (h : ∀ i < n, c i < R i) {i : ℕ} (hi : i < n) :
    digit (val n c) i = c i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [val_succ]
    have hlt := val_lt (fun j (hj : j < n) => h j (by omega))
    rcases Nat.lt_or_ge i n with hin | hin
    · obtain ⟨Q, hQ⟩ := P_dvd (show i + 1 ≤ n by omega)
      rw [P_succ] at hQ
      have : c n * P n = R i * (Q * c n) * P i := by rw [hQ]; ring
      rw [digit, this, Nat.add_mul_div_right _ _ (P_pos i), Nat.add_mul_mod_self_left]
      exact ih (fun j hj => h j (by omega)) hin
    · have hin : i = n := by omega
      subst hin
      rw [digit, Nat.add_mul_div_right _ _ (P_pos i), Nat.div_eq_of_lt hlt, zero_add]
      exact Nat.mod_eq_of_lt (h i (by omega))

lemma val_digit (n s : ℕ) : val n (digit s) = s % P n := by
  induction n with
  | zero => simp [val, P_zero, Nat.mod_one]
  | succ n ih =>
    rw [val_succ, ih, P_succ, Nat.mod_mul, digit]
    ring

lemma val_digit_of_lt {n s : ℕ} (h : s < P n) : val n (digit s) = s := by
  rw [val_digit, Nat.mod_eq_of_lt h]

lemma val_add (n : ℕ) (c c' : ℕ → ℕ) : val n (fun i => c i + c' i) = val n c + val n c' := by
  simp only [val, add_mul, sum_add_distrib]

lemma digit_lt (s i : ℕ) : digit s i < R i := Nat.mod_lt _ (R_pos i)

/-- Carry-free addition: if no digit position overflows, digits add. -/
lemma digit_add {a b : ℕ} (h : ∀ i, digit a i + digit b i < R i) (i : ℕ) :
    digit (a + b) i = digit a i + digit b i := by
  set n := a + b + 1
  have hn : a + b < P n := lt_of_lt_of_le (by omega) (le_of_lt (lt_P n))
  have ha : val n (digit a) = a := val_digit_of_lt (by omega)
  have hb : val n (digit b) = b := val_digit_of_lt (by omega)
  have hab : a + b = val n (fun i => digit a i + digit b i) := by rw [val_add, ha, hb]
  rcases Nat.lt_or_ge i n with hi | hi
  · rw [hab, digit_val (fun j _ => h j) hi]
  · have := P_mono hi
    rw [digit_eq_zero (by omega), digit_eq_zero (show a < P i by omega),
      digit_eq_zero (show b < P i by omega)]

/-! ## Tags, payloads and the set `D` -/

/-- The tag of index `m`: the single digit `2 v_m` at position `m`
(this is `T(b_m)` for the Sidon labels `b_m = 2^m`). -/
def tag (m : ℕ) : ℕ := 2 * v m * P m

lemma digit_tag (m i : ℕ) : digit (tag m) i = if i = m then 2 * v i else 0 := by
  classical
  have htag : tag m = val (m + 1) (fun j => if j = m then 2 * v j else 0) := by
    simp only [val, ite_mul, zero_mul]
    rw [sum_ite_eq']
    simp [tag]
  have hc : ∀ j < m + 1, (if j = m then 2 * v j else 0) < R j := by
    intro j _
    have := v_pos j
    split_ifs <;> (unfold R; omega)
  rcases Nat.lt_or_ge i (m + 1) with hi | hi
  · rw [htag, digit_val hc hi]
  · rw [digit_eq_zero]
    · simp only [right_eq_ite_iff]; omega
    · calc tag m < P (m + 1) := htag ▸ val_lt hc
        _ ≤ P i := P_mono hi

/-- A payload has every digit `i` below `v i`. -/
def IsPayload (π : ℕ) : Prop := ∀ i, digit π i < v i

lemma digit_tag_add {m π : ℕ} (hπ : IsPayload π) (i : ℕ) :
    digit (tag m + π) i = (if i = m then 2 * v i else 0) + digit π i := by
  rw [digit_add, digit_tag]
  intro j
  rw [digit_tag]
  have := hπ j
  split_ifs <;> (unfold R; omega)

lemma digit_pair {m m' π π' : ℕ} (hπ : IsPayload π) (hπ' : IsPayload π') (i : ℕ) :
    digit ((tag m + π) + (tag m' + π')) i =
      ((if i = m then 2 * v i else 0) + digit π i) +
        ((if i = m' then 2 * v i else 0) + digit π' i) := by
  rw [digit_add, digit_tag_add hπ, digit_tag_add hπ']
  intro j
  rw [digit_tag_add hπ, digit_tag_add hπ']
  have := hπ j
  have := hπ' j
  split_ifs <;> (unfold R; omega)

/-- Decoding: the quotients of the digits of a sum by `2 v_i` recover the two tags. -/
lemma key_pair {m m' π π' : ℕ} (hπ : IsPayload π) (hπ' : IsPayload π') (i : ℕ) :
    digit ((tag m + π) + (tag m' + π')) i / (2 * v i) =
      (if i = m then 1 else 0) + (if i = m' then 1 else 0) := by
  rw [digit_pair hπ hπ']
  have := hπ i
  have := hπ' i
  apply Nat.div_eq_of_lt_le <;> split_ifs <;> omega

lemma pair_recover {m m' n n' : ℕ}
    (h : ∀ i, ((if i = m then 1 else 0) + (if i = m' then 1 else 0) : ℕ) =
      (if i = n then 1 else 0) + (if i = n' then 1 else 0)) :
    (m = n ∧ m' = n') ∨ (m = n' ∧ m' = n) := by
  have h1 := h m
  have h2 := h m'
  have h3 := h n
  by_cases e1 : m = n
  · subst e1
    left; refine ⟨rfl, ?_⟩
    by_contra e
    have h4 := h n'
    by_cases e5 : m = m' <;> by_cases e6 : m = n' <;> simp_all
  · right
    by_cases e2 : m = n'
    · subst e2
      refine ⟨rfl, ?_⟩
      by_contra e
      by_cases e5 : m = m' <;> simp_all
    · simp [e1, e2] at h1

/-- A pattern used in the construction: a finite increasing-in-gaps set of payloads. -/
def Good (S : Finset ℕ) : Prop := IncGaps S ∧ ∀ π ∈ S, IsPayload π

/-- The fixed set `D`: one tagged translate `tag (encode S) + S` of every finite
increasing-in-gaps set `S` of payloads. -/
def D : Set ℕ := {a | ∃ S : Finset ℕ, Good S ∧ ∃ π ∈ S, a = tag (Encodable.encode S) + π}

/-- The block of `D` coming from the pattern `S`. -/
def block (S : Finset ℕ) : Finset ℕ := S.image (fun π => tag (Encodable.encode S) + π)

/-- The ordered self count of `D` is at most four. -/
theorem rep_D_D_le_four (s : ℕ) : rep D D s ≤ 4 := by
  classical
  unfold rep
  by_cases hne : {p : ℕ × ℕ | p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 + p.2 = s}.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp
  obtain ⟨⟨a0, a0'⟩, ⟨S0, hS0, π0, hπ0, rfl⟩, ⟨S0', hS0', π0', hπ0', rfl⟩, hs⟩ := hne
  simp only at hs
  set X := ((block S0 ×ˢ block S0').filter (fun p => p.1 + p.2 = s)) ∪
    ((block S0' ×ˢ block S0).filter (fun p => p.1 + p.2 = s)) with hX
  have hsub : {p : ℕ × ℕ | p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 + p.2 = s} ⊆ ↑X := by
    rintro ⟨a, a'⟩ ⟨⟨S, hS, π, hπ, rfl⟩, ⟨S', hS', π', hπ', rfl⟩, hsum⟩
    simp only at hsum
    have hkey : ∀ i, ((if i = Encodable.encode S then 1 else 0) +
        (if i = Encodable.encode S' then 1 else 0) : ℕ) =
        (if i = Encodable.encode S0 then 1 else 0) +
          (if i = Encodable.encode S0' then 1 else 0) := by
      intro i
      rw [← key_pair (hS.2 π hπ) (hS'.2 π' hπ'), ← key_pair (hS0.2 π0 hπ0) (hS0'.2 π0' hπ0'),
        hsum, hs]
    have hmemS : tag (Encodable.encode S) + π ∈ block S := mem_image_of_mem _ hπ
    have hmemS' : tag (Encodable.encode S') + π' ∈ block S' := mem_image_of_mem _ hπ'
    rcases pair_recover hkey with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have := Encodable.encode_injective e1; subst this
      have := Encodable.encode_injective e2; subst this
      simp only [hX, coe_union, coe_filter, mem_product, Set.mem_union, Set.mem_ofPred_eq]
      exact Or.inl ⟨⟨hmemS, hmemS'⟩, hsum⟩
    · have := Encodable.encode_injective e1; subst this
      have := Encodable.encode_injective e2; subst this
      simp only [hX, coe_union, coe_filter, mem_product, Set.mem_union, Set.mem_ofPred_eq]
      exact Or.inr ⟨⟨hmemS, hmemS'⟩, hsum⟩
  calc Set.ncard {p : ℕ × ℕ | p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 + p.2 = s}
      ≤ Set.ncard (↑X : Set (ℕ × ℕ)) := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = X.card := Set.ncard_coe_finset _
    _ ≤ 2 + 2 := by
        refine (card_union_le _ _).trans (add_le_add ?_ ?_) <;>
        exact pair_count_le_two (incGaps_translate (by first | exact hS0.1 | exact hS0'.1) _)
          (incGaps_translate (by first | exact hS0'.1 | exact hS0.1) _) s

/-! ## The interval bound -/

lemma payload_val {n : ℕ} {c : ℕ → ℕ} (h : ∀ i < n, c i < v i) : IsPayload (val n c) := by
  have hR : ∀ i < n, c i < R i := fun i hi => by have := h i hi; unfold R; omega
  intro i
  rcases Nat.lt_or_ge i n with hi | hi
  · rw [digit_val hR hi]; exact h i hi
  · rw [digit_eq_zero (lt_of_lt_of_le (val_lt hR) (P_mono hi))]; exact v_pos i

lemma two_pow_two_pow_le (h : ℕ) : 2 ^ (2 ^ h) ≤ 2 * P h := by
  induction h with
  | zero => simp [P_zero]
  | succ h ih =>
    rw [P_succ, pow_succ, pow_mul, sq]
    have : R h = 8 * 2 ^ (2 ^ h) := rfl
    rw [this]
    have := Nat.one_le_two_pow (n := 2 ^ h)
    nlinarith

lemma eight_pow_eq (h : ℕ) (hpos : 1 ≤ h) : 8 ^ h = 8 * (2 ^ (h - 1)) ^ 3 := by
  obtain ⟨j, rfl⟩ : ∃ j, h = j + 1 := ⟨h - 1, by omega⟩
  rw [Nat.add_sub_cancel, show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_mul]
  ring

/-- The number of digit positions needed for an interval of length `2^d`. -/
lemma exists_digits (d : ℕ) : ∃ h, 2 ^ d ≤ P h ∧ 8 ^ h ≤ 8 * (d + 1) ^ 3 := by
  refine ⟨Nat.size d, ?_, ?_⟩
  · have h1 := Nat.lt_size_self d
    have h2 : 2 ^ (d + 1) ≤ 2 ^ (2 ^ Nat.size d) := Nat.pow_le_pow_right (by norm_num) h1
    have h3 := two_pow_two_pow_le (Nat.size d)
    rw [pow_succ] at h2
    omega
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · set h := Nat.size d with hh
      have h1 := Nat.lt_size_self d
      have hpos : 1 ≤ h := by
        by_contra hc
        have : h = 0 := by omega
        rw [← hh, this] at h1
        omega
      have h2 : 2 ^ (h - 1) ≤ d := by
        by_contra hc
        have := Nat.size_le.mpr (show d < 2 ^ (h - 1) by omega)
        omega
      rw [eight_pow_eq h hpos]
      have : (2 ^ (h - 1)) ^ 3 ≤ (d + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega

/-- One digit class: a decreasing-in-gaps subset of `U ∩ [x, x + 2^d)` whose points have the
same digit quotients has at most `k` elements. -/
lemma class_card_le (U : Set ℕ) (k : ℕ) (hk : ∀ s, rep D U s ≤ k) (x d h : ℕ)
    (hP : 2 ^ d ≤ P h) (Y : Finset ℕ) (hYU : ∀ u ∈ Y, u ∈ U ∧ x ≤ u ∧ u < x + 2 ^ d)
    (hkey : ∀ u ∈ Y, ∀ u' ∈ Y, ∀ i < h, digit (u - x) i / v i = digit (u' - x) i / v i)
    (hdec : DecGaps Y) : Y.card ≤ k := by
  classical
  rcases Y.eq_empty_or_nonempty with hYe | ⟨y0, hy0⟩
  · simp [hYe]
  set K := x + val h (fun i => digit (y0 - x) i / v i * v i + (v i - 1)) with hKdef
  set star : ℕ → ℕ := fun u => val h (fun i => v i - 1 - digit (u - x) i % v i) with hstar_def
  have hK : ∀ u ∈ Y, K = u + star u := by
    intro u hu
    obtain ⟨-, hxu, hux⟩ := hYU u hu
    have hlt : u - x < P h := by omega
    have e1 : val h (digit (u - x)) = u - x := val_digit_of_lt hlt
    have e2 : val h (fun i => digit (y0 - x) i / v i * v i + (v i - 1)) =
        val h (fun i => digit (u - x) i + (v i - 1 - digit (u - x) i % v i)) := by
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      congr 1
      dsimp only
      rw [hkey y0 hy0 u hu i hi]
      have := Nat.div_add_mod' (digit (u - x) i) (v i)
      have := Nat.mod_lt (digit (u - x) i) (v_pos i)
      omega
    rw [hKdef, e2, val_add, e1]
    simp only [hstar_def]
    omega
  have hstar : ∀ u, IsPayload (star u) := fun u =>
    payload_val (fun i _ => by have := v_pos i; omega)
  set Pat := Y.image (fun u => K - u) with hPat
  have hgood : Good Pat := by
    refine ⟨incGaps_reflect hdec K (fun u hu => by rw [hK u hu]; omega), ?_⟩
    intro π hπ
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hπ
    rw [hK u hu, Nat.add_sub_cancel_left]
    exact hstar u
  set s := tag (Encodable.encode Pat) + K
  have hinj : Function.Injective (fun u : ℕ => (tag (Encodable.encode Pat) + (K - u), u)) :=
    fun a b hab => (Prod.ext_iff.mp hab).2
  calc Y.card = (Y.image (fun u => (tag (Encodable.encode Pat) + (K - u), u))).card :=
        (card_image_of_injective _ hinj).symm
    _ = Set.ncard (↑(Y.image (fun u => (tag (Encodable.encode Pat) + (K - u), u))) :
          Set (ℕ × ℕ)) := (Set.ncard_coe_finset _).symm
    _ ≤ rep D U s := by
        apply Set.ncard_le_ncard _ (rep_set_finite _ _ _)
        intro p hp
        rw [coe_image] at hp
        obtain ⟨u, hu, rfl⟩ := hp
        have hu' : u ∈ Y := hu
        refine ⟨⟨Pat, hgood, K - u, mem_image_of_mem _ hu', rfl⟩, (hYU u hu').1, ?_⟩
        have := hK u hu'
        simp only [s]
        omega
    _ ≤ k := hk s

/-- **Interval bound.** If `r_{D,U}(s) ≤ k` for every `s`, then every interval of length `2^d`
contains at most `8 (d+1)^3 F(d,k)` points of `U`. -/
theorem interval_bound (U : Set ℕ) (k : ℕ) (hk : ∀ s, rep D U s ≤ k) (x d : ℕ) :
    (U ∩ Set.Ico x (x + 2 ^ d)).ncard ≤ 8 * (d + 1) ^ 3 * F d k := by
  classical
  obtain ⟨h, hP, h8⟩ := exists_digits d
  set W := (Finset.Ico x (x + 2 ^ d)).filter (· ∈ U) with hWdef
  have hW : U ∩ Set.Ico x (x + 2 ^ d) = ↑W := by
    ext u; simp [hWdef]; tauto
  rw [hW, Set.ncard_coe_finset]
  let κ : ℕ → (Fin h → Fin 8) := fun u i => ⟨digit (u - x) i / v i, by
    rw [Nat.div_lt_iff_lt_mul (v_pos i)]
    have := digit_lt (u - x) i
    unfold R at this
    omega⟩
  have hmaps : Set.MapsTo κ ↑W ↑(univ : Finset (Fin h → Fin 8)) := fun _ _ => mem_univ _
  rw [card_eq_sum_card_fiberwise hmaps]
  calc ∑ b ∈ (univ : Finset (Fin h → Fin 8)), (W.filter (fun a => κ a = b)).card
      ≤ (univ : Finset (Fin h → Fin 8)).card • F d k := by
        apply sum_le_card_nsmul
        intro b _
        apply extraction k d x
        · intro u hu
          simp only [hWdef, mem_filter, mem_Ico] at hu
          exact hu.1.1
        · intro Y hY hdec
          apply class_card_le U k hk x d h hP Y _ _ hdec
          · intro u hu
            have := hY hu
            simp only [hWdef, mem_filter, mem_Ico] at this
            exact ⟨this.1.2, this.1.1⟩
          · intro u hu u' hu' i hi
            have e1 := (mem_filter.mp (hY hu)).2
            have e2 := (mem_filter.mp (hY hu')).2
            have := congrArg (fun f => ((f ⟨i, hi⟩ : Fin 8) : ℕ)) (e1.trans e2.symm)
            simpa [κ] using this
    _ = 8 ^ h * F d k := by simp [Finset.card_univ]
    _ ≤ 8 * (d + 1) ^ 3 * F d k := Nat.mul_le_mul_right _ h8

/-! ## `D` is infinite -/

lemma val_full_succ (h : ℕ) :
    val h (fun i => v i - 1) + 1 ≤ val (h + 1) (fun i => v i - 1) := by
  rw [val_succ]
  have := two_le_v h
  have := P_pos h
  have : 1 ≤ (v h - 1) * P h := Nat.mul_pos (by omega) (P_pos h)
  omega

lemma le_val_full (h : ℕ) : h ≤ val h (fun i => v i - 1) := by
  induction h with
  | zero => simp
  | succ h ih => have := val_full_succ h; omega

theorem D_infinite : D.Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨N, hN⟩
  set c := val (N + 1) (fun i => v i - 1)
  have hc : IsPayload c := payload_val (fun i _ => by have := v_pos i; omega)
  have hgood : Good {c} := ⟨by intro a ha b hb; simp at ha hb; omega, by simpa using hc⟩
  have hmem : tag (Encodable.encode ({c} : Finset ℕ)) + c ∈ D :=
    ⟨{c}, hgood, c, mem_singleton_self c, rfl⟩
  have := hN hmem
  have := le_val_full (N + 1)
  omega

/-! ## No basis with bounded representation function contains a translate of `D` -/

/-- `A` is an asymptotic basis of order two: every sufficiently large integer is a sum of two
elements of `A` (repetition allowed). -/
def IsBasisOrderTwo (A : Set ℕ) : Prop := ∃ N, ∀ n, N ≤ n → ∃ a ∈ A, ∃ b ∈ A, a + b = n

/-- The ordered representation function `r_A = r_{A,A}` is bounded. -/
def BoundedRep (A : Set ℕ) : Prop := ∃ C, ∀ s, rep A A s ≤ C

lemma basis_lower {A : Set ℕ} (hA : IsBasisOrderTwo A) :
    ∃ N, ∀ M, M - N ≤ (A ∩ Set.Ico 0 M).ncard ^ 2 := by
  classical
  obtain ⟨N, hN⟩ := hA
  refine ⟨N, fun M => ?_⟩
  set W := (range M).filter (· ∈ A) with hWdef
  have hW : A ∩ Set.Ico 0 M = ↑W := by ext u; simp [hWdef]; tauto
  rw [hW, Set.ncard_coe_finset]
  have hsub : Finset.Ico N M ⊆ (W ×ˢ W).image (fun p => p.1 + p.2) := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    obtain ⟨a, ha, b, hb, rfl⟩ := hN n hn.1
    exact mem_image.mpr ⟨(a, b), by simp [hWdef, ha, hb]; omega, rfl⟩
  calc M - N = (Finset.Ico N M).card := (Nat.card_Ico N M).symm
    _ ≤ ((W ×ˢ W).image (fun p => p.1 + p.2)).card := card_le_card hsub
    _ ≤ (W ×ˢ W).card := card_image_le
    _ = W.card ^ 2 := by rw [card_product, sq]

lemma poly_lt_two_pow (K M : ℕ) : ∃ d, K * (d + 1) ^ M < 2 ^ d := by
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt M (by norm_num : (1 : ℝ) < 2)
  have hε : (0 : ℝ) < 1 / ((K : ℝ) * 2 ^ M + 1) := by positivity
  obtain ⟨d, hd, hd1⟩ :=
    ((hlim.eventually (gt_mem_nhds hε)).and (Filter.eventually_ge_atTop 1)).exists
  refine ⟨d, ?_⟩
  have hpos : (0 : ℝ) < 2 ^ d := by positivity
  have hQ : (0 : ℝ) < (K : ℝ) * 2 ^ M + 1 := by positivity
  rw [div_lt_div_iff₀ hpos hQ, one_mul] at hd
  have hreal : (K : ℝ) * 2 ^ M * (d : ℝ) ^ M < 2 ^ d := by nlinarith [pow_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d) M]
  have hnat : K * 2 ^ M * d ^ M < 2 ^ d := by exact_mod_cast hreal
  have : (d + 1) ^ M ≤ 2 ^ M * d ^ M := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) M
  calc K * (d + 1) ^ M ≤ K * (2 ^ M * d ^ M) := Nat.mul_le_mul_left _ this
    _ = K * 2 ^ M * d ^ M := by ring
    _ < 2 ^ d := hnat

lemma F_le (d C : ℕ) : F d C ≤ C * (d + 1) ^ C := by
  unfold F
  calc ∑ i ∈ range C, d.choose i ≤ (range C).card • (d + 1) ^ C := by
        apply sum_le_card_nsmul
        intro i hi
        rw [mem_range] at hi
        calc d.choose i ≤ d ^ i := Nat.choose_le_pow d i
          _ ≤ (d + 1) ^ i := Nat.pow_le_pow_left (by omega) i
          _ ≤ (d + 1) ^ C := Nat.pow_le_pow_right (by omega) hi.le
    _ = C * (d + 1) ^ C := by simp

/-- A basis cannot have only polynomially many elements below `2^d`. -/
lemma not_basis_of_poly {A : Set ℕ} (hA : IsBasisOrderTwo A) (K C : ℕ)
    (hb : ∀ d, (A ∩ Set.Ico 0 (2 ^ d)).ncard ≤ K + 8 * (d + 1) ^ 3 * F d C) : False := by
  obtain ⟨N, hN⟩ := basis_lower hA
  obtain ⟨d, hd⟩ := poly_lt_two_pow (N + (K + 8 * C) ^ 2) (2 * (C + 3))
  have h1 := hN (2 ^ d)
  have h2 := hb d
  have hF := F_le d C
  have hpow : 1 ≤ (d + 1) ^ (C + 3) := Nat.one_le_pow _ _ (by omega)
  have hB : K + 8 * (d + 1) ^ 3 * F d C ≤ (K + 8 * C) * (d + 1) ^ (C + 3) := by
    have : 8 * (d + 1) ^ 3 * F d C ≤ 8 * C * (d + 1) ^ (C + 3) := by
      calc 8 * (d + 1) ^ 3 * F d C ≤ 8 * (d + 1) ^ 3 * (C * (d + 1) ^ C) :=
            Nat.mul_le_mul_left _ hF
        _ = 8 * C * (d + 1) ^ (C + 3) := by ring
    nlinarith
  have hsq : (A ∩ Set.Ico 0 (2 ^ d)).ncard ^ 2 ≤ (K + 8 * C) ^ 2 * (d + 1) ^ (2 * (C + 3)) := by
    calc (A ∩ Set.Ico 0 (2 ^ d)).ncard ^ 2 ≤ ((K + 8 * C) * (d + 1) ^ (C + 3)) ^ 2 :=
          Nat.pow_le_pow_left (h2.trans hB) 2
      _ = (K + 8 * C) ^ 2 * (d + 1) ^ (2 * (C + 3)) := by ring
  have hN' : N ≤ N * (d + 1) ^ (2 * (C + 3)) := Nat.le_mul_of_pos_right _ (by positivity)
  have : (N + (K + 8 * C) ^ 2) * (d + 1) ^ (2 * (C + 3)) =
      N * (d + 1) ^ (2 * (C + 3)) + (K + 8 * C) ^ 2 * (d + 1) ^ (2 * (C + 3)) := by ring
  omega

/-- No asymptotic basis of order two with bounded representation function contains a translate
`D + t` (`t ∈ ℤ`, keeping the nonnegative elements), even after discarding the translates of
finitely many elements of `D`. Stated for any set `D'` with the interval bound. -/
theorem not_basis_of_contains_translate_of_bound {D' : Set ℕ}
    (hD' : ∀ U : Set ℕ, ∀ k : ℕ, (∀ s, rep D' U s ≤ k) → ∀ x d : ℕ,
      (U ∩ Set.Ico x (x + 2 ^ d)).ncard ≤ 8 * (d + 1) ^ 3 * F d k)
    {A : Set ℕ} (hA : IsBasisOrderTwo A)
    (hC : BoundedRep A) (t : ℤ) (E : Set ℕ) (hE : E.Finite) :
    ¬ ∀ a ∈ D', a ∉ E → ∀ b : ℕ, (b : ℤ) = a + t → b ∈ A := by
  intro hsub
  obtain ⟨C, hC⟩ := hC
  set τ := t.natAbs with hτ
  set U : Set ℕ := {u | ∃ b ∈ A, (b : ℤ) = u - t} with hUdef
  set G : Set ℕ := E ∪ Set.Iio τ with hGdef
  have hGfin : G.Finite := hE.union (Set.finite_Iio τ)
  have hrep : ∀ s, rep D' U s ≤ C + G.ncard := by
    intro s
    unfold rep
    have hsplit : {p : ℕ × ℕ | p.1 ∈ D' ∧ p.2 ∈ U ∧ p.1 + p.2 = s} ⊆
        {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = s}.image
          (fun q => ((((q.1 : ℤ) - t).toNat), (((q.2 : ℤ) + t).toNat))) ∪
        {p : ℕ × ℕ | p.1 ∈ G ∧ p.1 + p.2 = s} := by
      rintro ⟨a, u⟩ ⟨haD, ⟨b, hbA, hb⟩, hs⟩
      simp only at hs hb
      by_cases haG : a ∈ G
      · exact Or.inr ⟨haG, hs⟩
      · left
        have haE : a ∉ E := fun h => haG (Or.inl h)
        have hat : τ ≤ a := by
          by_contra h; exact haG (Or.inr (by simp only [Set.mem_Iio]; omega))
        have hpos : 0 ≤ (a : ℤ) + t := by omega
        refine ⟨(((a : ℤ) + t).toNat, b), ⟨hsub a haD haE _ (by omega), hbA, by omega⟩, ?_⟩
        simp only [Prod.mk.injEq]
        constructor <;> omega
    calc Set.ncard {p : ℕ × ℕ | p.1 ∈ D' ∧ p.2 ∈ U ∧ p.1 + p.2 = s}
        ≤ Set.ncard ({p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = s}.image
            (fun q => ((((q.1 : ℤ) - t).toNat), (((q.2 : ℤ) + t).toNat))) ∪
            {p : ℕ × ℕ | p.1 ∈ G ∧ p.1 + p.2 = s}) := by
          refine Set.ncard_le_ncard hsplit ?_
          apply Set.Finite.union ((rep_set_finite A A s).image _)
          apply (Finset.finite_toSet (range (s + 1) ×ˢ range (s + 1))).subset
          rintro ⟨a, b⟩ ⟨-, h⟩
          simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
          omega
      _ ≤ _ := Set.ncard_union_le _ _
      _ ≤ C + G.ncard := by
          apply add_le_add
          · exact (Set.ncard_image_le (rep_set_finite A A s)).trans (hC s)
          · refine Set.ncard_le_ncard_of_injOn Prod.fst ?_ ?_ hGfin
            · rintro p ⟨hp, -⟩; exact hp
            · rintro ⟨a, b⟩ ⟨-, h⟩ ⟨a', b'⟩ ⟨-, h'⟩ (e : a = a')
              simp only at h h'
              ext <;> simp <;> omega
  set x0 := t.toNat with hx0
  have hbound : ∀ d, (A ∩ Set.Ico 0 (2 ^ d)).ncard ≤ τ + 8 * (d + 1) ^ 3 * F d (C + G.ncard) := by
    intro d
    have hint := hD' U (C + G.ncard) hrep x0 d
    have hIio : (Set.Iio τ : Set ℕ).ncard = τ := by
      rw [show (Set.Iio τ : Set ℕ) = ↑(range τ) by ext; simp, Set.ncard_coe_finset, card_range]
    calc (A ∩ Set.Ico 0 (2 ^ d)).ncard
        ≤ (Set.Iio τ ∪ {b | b ∈ A ∩ Set.Ico 0 (2 ^ d) ∧ τ ≤ b}).ncard := by
          apply Set.ncard_le_ncard _ ((Set.finite_Iio τ).union ((Set.finite_Ico 0 (2 ^ d)).subset
            (fun b hb => hb.1.2)))
          intro b hb
          by_cases h : b < τ
          · exact Or.inl h
          · exact Or.inr ⟨hb, by omega⟩
      _ ≤ (Set.Iio τ : Set ℕ).ncard + {b | b ∈ A ∩ Set.Ico 0 (2 ^ d) ∧ τ ≤ b}.ncard :=
          Set.ncard_union_le _ _
      _ ≤ τ + 8 * (d + 1) ^ 3 * F d (C + G.ncard) := by
          rw [hIio]
          refine Nat.add_le_add_left ?_ τ
          refine le_trans ?_ hint
          refine Set.ncard_le_ncard_of_injOn (fun b => ((b : ℤ) + t).toNat) ?_ ?_
            ((Set.finite_Ico _ _).subset Set.inter_subset_right)
          · rintro b ⟨⟨hbA, hb0, hb1⟩, hτb⟩
            refine ⟨⟨b, hbA, by omega⟩, ?_, ?_⟩ <;> omega
          · rintro b ⟨-, hb⟩ b' ⟨-, hb'⟩ e
            simp only at e hb hb'
            omega
  exact not_basis_of_poly hA τ (C + G.ncard) hbound

theorem not_basis_of_contains_translate {A : Set ℕ} (hA : IsBasisOrderTwo A)
    (hC : BoundedRep A) (t : ℤ) (E : Set ℕ) (hE : E.Finite) :
    ¬ ∀ a ∈ D, a ∉ E → ∀ b : ℕ, (b : ℤ) = a + t → b ∈ A :=
  not_basis_of_contains_translate_of_bound interval_bound hA hC t E hE

/-- In particular no basis of order two with bounded representation function contains `D`. -/
theorem not_basis_of_D_subset {A : Set ℕ} (hA : IsBasisOrderTwo A) (hC : BoundedRep A) :
    ¬ D ⊆ A := by
  intro hDA
  apply not_basis_of_contains_translate hA hC 0 ∅ Set.finite_empty
  intro a ha _ b hb
  have : b = a := by omega
  rw [this]; exact hDA ha

/-! ## The exact binomial bound with self cap six (Section 2)

Every finite increasing-in-gaps set is enumerated (`pat m`) and its translate is placed as a
block to the right of all earlier blocks, with translating integer `t m = 2 E m + w m + 1`,
where `E m` bounds the earlier blocks and `w m` is the maximum of the pattern. -/

open Classical in
/-- The `m`-th pattern: the `m`-th finite set if it is increasing in gaps, otherwise empty. -/
noncomputable def pat (m : ℕ) : Finset ℕ :=
  if IncGaps ((Encodable.decode (α := Finset ℕ) m).getD ∅) then
    (Encodable.decode (α := Finset ℕ) m).getD ∅ else ∅

lemma pat_encode {S : Finset ℕ} (hS : IncGaps S) : pat (Encodable.encode S) = S := by
  simp [pat, Encodable.encodek, hS]

lemma pat_inc (m : ℕ) : IncGaps (pat m) := by
  unfold pat
  split_ifs with h
  · exact h
  · intro a ha; simp at ha

/-- The maximum of the `m`-th pattern. -/
noncomputable def w (m : ℕ) : ℕ := (pat m).sup id

lemma le_w {m π : ℕ} (h : π ∈ pat m) : π ≤ w m := Finset.le_sup (f := id) h

/-- `E m` bounds all elements of blocks `0, …, m-1`. -/
noncomputable def E : ℕ → ℕ
  | 0 => 0
  | m + 1 => 2 * E m + 2 * w m + 1

/-- The translating integer of block `m`: `t m > 2 E m + w m`. -/
noncomputable def tr (m : ℕ) : ℕ := 2 * E m + w m + 1

lemma E_succ (m : ℕ) : E (m + 1) = tr m + w m := by simp only [E, tr]; ring

lemma E_mono {i j : ℕ} (h : i ≤ j) : E i ≤ E j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by simp only [E]; omega)

/-- Block `m`: the translate `t m + pat m`. -/
noncomputable def block6 (m : ℕ) : Finset ℕ := (pat m).image (fun π => tr m + π)

/-- The set `D₆`: the union of all blocks. -/
def D6 : Set ℕ := {a | ∃ m, a ∈ block6 m}

lemma mem_block6_bounds {m a : ℕ} (h : a ∈ block6 m) : tr m ≤ a ∧ a ≤ E (m + 1) := by
  obtain ⟨π, hπ, rfl⟩ := mem_image.mp h
  have := le_w hπ
  rw [E_succ]
  omega

lemma block6_inc (m : ℕ) : IncGaps (block6 m) := incGaps_translate (pat_inc m) _

lemma block6_lt {i j a b : ℕ} (hij : i < j) (ha : a ∈ block6 i) (hb : b ∈ block6 j) :
    a ≤ E j ∧ 2 * E j + w j + 1 ≤ b := by
  have h1 := (mem_block6_bounds ha).2
  have h2 := (mem_block6_bounds hb).1
  have := E_mono (show i + 1 ≤ j by omega)
  exact ⟨by omega, by simpa [tr] using h2⟩

lemma block6_unique {i j a : ℕ} (hi : a ∈ block6 i) (hj : a ∈ block6 j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have := block6_lt h hi hj; omega
  · exact h
  · have := block6_lt h hj hi; omega

open Classical in
/-- The block index of an element of `D₆`. -/
noncomputable def idx (a : ℕ) : ℕ := if h : ∃ m, a ∈ block6 m then Nat.find h else 0

lemma mem_block6_idx {a : ℕ} (h : a ∈ D6) : a ∈ block6 (idx a) := by
  classical
  have h' : ∃ m, a ∈ block6 m := h
  simp only [idx, h', ↓reduceDIte]
  exact Nat.find_spec h'

/-- In a decreasing-in-gaps triple of `D₆`, the two largest points lie in the same block. -/
lemma dec_triple_idx {a b c : ℕ} (hb : b ∈ D6) (hc : c ∈ D6) (hab : a < b) (hbc : b < c)
    (hdec : c - b < b - a) : idx b = idx c := by
  have hb' := mem_block6_idx hb
  have hc' := mem_block6_idx hc
  rcases lt_trichotomy (idx b) (idx c) with h | h | h
  · have := block6_lt h hb' hc'; omega
  · exact h
  · have := block6_lt h hc' hb'; omega

/-- Every decreasing-in-gaps subset of `D₆` has at most three elements. -/
lemma dec_card_le_three (Y : Finset ℕ) (hY : ∀ y ∈ Y, y ∈ D6) (hdec : DecGaps Y) :
    Y.card ≤ 3 := by
  classical
  by_contra hcard
  have hne : Y.Nonempty := Finset.card_pos.mp (by omega)
  set m := Y.min' hne
  have hmY : m ∈ Y := Y.min'_mem hne
  set Y' := Y.erase m with hY'def
  have hY'card : 3 ≤ Y'.card := by
    have := Finset.card_erase_add_one hmY
    change Y'.card + 1 = Y.card at this
    omega
  have hlt : ∀ y ∈ Y', m < y := by
    intro y hy
    obtain ⟨hne, hy⟩ := mem_erase.mp hy
    exact lt_of_le_of_ne (Y.min'_le y hy) (Ne.symm hne)
  have hsame : ∀ b ∈ Y', ∀ c ∈ Y', idx b = idx c := by
    intro b hb c hc
    have hbY := (mem_erase.mp hb).2
    have hcY := (mem_erase.mp hc).2
    rcases lt_trichotomy b c with h | h | h
    · exact dec_triple_idx (hY b hbY) (hY c hcY) (hlt b hb) h
        (hdec m hmY b hbY c hcY (hlt b hb) h)
    · rw [h]
    · exact (dec_triple_idx (hY c hcY) (hY b hbY) (hlt c hc) h
        (hdec m hmY c hcY b hbY (hlt c hc) h)).symm
  obtain ⟨y0, hy0⟩ : Y'.Nonempty := Finset.card_pos.mp (by omega)
  have hsub : Y' ⊆ block6 (idx y0) := by
    intro y hy
    rw [hsame y0 hy0 y hy]
    exact mem_block6_idx (hY y (mem_erase.mp hy).2)
  have hinc := (block6_inc (idx y0)).mono hsub
  have hdec' := hdec.mono (erase_subset m Y)
  have := card_le_two_of_no_chain Y' (fun a ha b hb c hc hab hbc => by
    have := hinc a ha b hb c hc hab hbc
    have := hdec' a ha b hb c hc hab hbc
    omega)
  omega

lemma sum_window {a a' : ℕ} (ha : a ∈ D6) (ha' : a' ∈ D6) :
    tr (max (idx a) (idx a')) ≤ a + a' ∧ a + a' ≤ 2 * E (max (idx a) (idx a') + 1) := by
  have h1 := mem_block6_bounds (mem_block6_idx ha)
  have h2 := mem_block6_bounds (mem_block6_idx ha')
  have e1 := E_mono (show idx a + 1 ≤ max (idx a) (idx a') + 1 by omega)
  have e2 := E_mono (show idx a' + 1 ≤ max (idx a) (idx a') + 1 by omega)
  refine ⟨?_, by omega⟩
  rcases le_total (idx a) (idx a') with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

/-- The sum determines the largest block index of its representations. -/
lemma max_idx_eq {a a' b b' : ℕ} (ha : a ∈ D6) (ha' : a' ∈ D6) (hb : b ∈ D6) (hb' : b' ∈ D6)
    (hs : a + a' = b + b') : max (idx a) (idx a') = max (idx b) (idx b') := by
  have h1 := sum_window ha ha'
  have h2 := sum_window hb hb'
  rcases lt_trichotomy (max (idx a) (idx a')) (max (idx b) (idx b')) with h | h | h
  · have := E_mono (show max (idx a) (idx a') + 1 ≤ max (idx b) (idx b') by omega)
    simp only [tr] at h2
    omega
  · exact h
  · have := E_mono (show max (idx b) (idx b') + 1 ≤ max (idx a) (idx a') by omega)
    simp only [tr] at h1
    omega

/-- The ordered self count of `D₆` is at most six. -/
theorem rep_D6_D6_le_six (s : ℕ) : rep D6 D6 s ≤ 6 := by
  classical
  unfold rep
  by_cases hne : {p : ℕ × ℕ | p.1 ∈ D6 ∧ p.2 ∈ D6 ∧ p.1 + p.2 = s}.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp
  obtain ⟨⟨a0, a0'⟩, ha0, ha0', hs0⟩ := hne
  simp only at ha0 ha0' hs0
  set μ := max (idx a0) (idx a0')
  set Y := (range (s + 1)).filter (fun y => y ∈ D6 ∧ s - y ∈ block6 μ) with hYdef
  have hYdec : DecGaps Y := by
    intro a ha b hb c hc hab hbc
    simp only [hYdef, mem_filter, mem_range] at ha hb hc
    have := block6_inc μ (s - c) hc.2.2 (s - b) hb.2.2 (s - a) ha.2.2 (by omega) (by omega)
    omega
  have hY3 : Y.card ≤ 3 := dec_card_le_three Y (fun y hy => (mem_filter.mp hy).2.1) hYdec
  set Pr := {p : ℕ × ℕ | p.1 ∈ D6 ∧ p.2 ∈ D6 ∧ p.1 + p.2 = s}
  have hsplit : Pr ⊆ {p | p ∈ Pr ∧ p.2 ∈ Y} ∪ {p | p ∈ Pr ∧ p.1 ∈ Y} := by
    rintro ⟨a, a'⟩ hp
    obtain ⟨ha, ha', hs⟩ := hp
    simp only at ha ha' hs
    have hμ := max_idx_eq ha ha' ha0 ha0' (by omega)
    rcases le_total (idx a) (idx a') with h | h
    · rw [max_eq_right h] at hμ
      right
      refine ⟨⟨ha, ha', hs⟩, ?_⟩
      simp only [hYdef, mem_filter, mem_range]
      refine ⟨by omega, ha, ?_⟩
      rw [show s - a = a' by omega, show μ = idx a' from hμ.symm]
      exact mem_block6_idx ha'
    · rw [max_eq_left h] at hμ
      left
      refine ⟨⟨ha, ha', hs⟩, ?_⟩
      simp only [hYdef, mem_filter, mem_range]
      refine ⟨by omega, ha', ?_⟩
      rw [show s - a' = a by omega, show μ = idx a from hμ.symm]
      exact mem_block6_idx ha
  have hPrfin : Pr.Finite := rep_set_finite D6 D6 s
  calc Pr.ncard ≤ ({p | p ∈ Pr ∧ p.2 ∈ Y} ∪ {p | p ∈ Pr ∧ p.1 ∈ Y}).ncard :=
        Set.ncard_le_ncard hsplit (hPrfin.subset (by
          rintro p (⟨hp, -⟩ | ⟨hp, -⟩) <;> exact hp))
    _ ≤ {p | p ∈ Pr ∧ p.2 ∈ Y}.ncard + {p | p ∈ Pr ∧ p.1 ∈ Y}.ncard := Set.ncard_union_le _ _
    _ ≤ Y.card + Y.card := by
        apply add_le_add
        · rw [← Set.ncard_coe_finset Y]
          refine Set.ncard_le_ncard_of_injOn Prod.snd (fun p hp => hp.2) ?_ (Finset.finite_toSet _)
          rintro ⟨a, b⟩ ⟨⟨-, -, h⟩, -⟩ ⟨a', b'⟩ ⟨⟨-, -, h'⟩, -⟩ (e : b = b')
          simp only at h h'
          ext <;> simp <;> omega
        · rw [← Set.ncard_coe_finset Y]
          refine Set.ncard_le_ncard_of_injOn Prod.fst (fun p hp => hp.2) ?_ (Finset.finite_toSet _)
          rintro ⟨a, b⟩ ⟨⟨-, -, h⟩, -⟩ ⟨a', b'⟩ ⟨⟨-, -, h'⟩, -⟩ (e : a = a')
          simp only at h h'
          ext <;> simp <;> omega
    _ ≤ 6 := by omega

/-- **Exact binomial interval bound for `D₆`.** -/
theorem interval_bound_D6 (U : Set ℕ) (k : ℕ) (hk : ∀ s, rep D6 U s ≤ k) (x d : ℕ) :
    (U ∩ Set.Ico x (x + 2 ^ d)).ncard ≤ F d k := by
  classical
  set W := (Finset.Ico x (x + 2 ^ d)).filter (· ∈ U) with hWdef
  have hW : U ∩ Set.Ico x (x + 2 ^ d) = ↑W := by
    ext u; simp [hWdef]; tauto
  rw [hW, Set.ncard_coe_finset]
  apply extraction k d x W
  · intro u hu
    simp only [hWdef, mem_filter, mem_Ico] at hu
    exact hu.1
  · intro Y hYW hdec
    rcases Y.eq_empty_or_nonempty with hYe | hYne
    · simp [hYe]
    set K := Y.max' hYne
    have hK : ∀ y ∈ Y, y ≤ K := fun y hy => Y.le_max' y hy
    set S := Y.image (fun y => K - y)
    have hS : IncGaps S := incGaps_reflect hdec K hK
    set m := Encodable.encode S
    have hpat : pat m = S := pat_encode hS
    have hinj : Function.Injective (fun u : ℕ => (tr m + (K - u), u)) :=
      fun a b hab => (Prod.ext_iff.mp hab).2
    calc Y.card = (Y.image (fun u => (tr m + (K - u), u))).card :=
          (card_image_of_injective _ hinj).symm
      _ = Set.ncard (↑(Y.image (fun u => (tr m + (K - u), u))) : Set (ℕ × ℕ)) :=
          (Set.ncard_coe_finset _).symm
      _ ≤ rep D6 U (tr m + K) := by
          apply Set.ncard_le_ncard _ (rep_set_finite _ _ _)
          intro p hp
          rw [coe_image] at hp
          obtain ⟨u, hu, rfl⟩ := hp
          have hu' : u ∈ Y := hu
          have huW := hYW hu'
          simp only [hWdef, mem_filter] at huW
          refine ⟨⟨m, ?_⟩, huW.2, ?_⟩
          · simp only [block6, hpat]
            exact mem_image_of_mem _ (mem_image_of_mem _ hu')
          · have := hK u hu'
            simp only
            omega
      _ ≤ k := hk _

theorem D6_infinite : D6.Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨N, hN⟩
  have hS : IncGaps ({N + 1} : Finset ℕ) := by
    intro a ha b hb; simp at ha hb; omega
  have hmem : tr (Encodable.encode ({N + 1} : Finset ℕ)) + (N + 1) ∈ D6 := by
    refine ⟨Encodable.encode ({N + 1} : Finset ℕ), ?_⟩
    simp only [block6, pat_encode hS]
    simp
  have := hN hmem
  omega

theorem not_basis_of_contains_translate_D6 {A : Set ℕ} (hA : IsBasisOrderTwo A)
    (hC : BoundedRep A) (t : ℤ) (E : Set ℕ) (hE : E.Finite) :
    ¬ ∀ a ∈ D6, a ∉ E → ∀ b : ℕ, (b : ℤ) = a + t → b ∈ A := by
  refine not_basis_of_contains_translate_of_bound (fun U k hk x d => ?_) hA hC t E hE
  have := interval_bound_D6 U k hk x d
  have : 1 ≤ 8 * (d + 1) ^ 3 := by have := Nat.one_le_pow 3 (d + 1) (by omega); omega
  nlinarith

/-- No basis of order two with bounded representation function contains `D6`. -/
theorem not_basis_of_D6_subset {A : Set ℕ} (hA : IsBasisOrderTwo A) (hC : BoundedRep A) :
    ¬ D6 ⊆ A := by
  intro hDA
  apply not_basis_of_contains_translate_D6 hA hC 0 ∅ Set.finite_empty
  intro a ha _ b hb
  have : b = a := by omega
  rw [this]; exact hDA ha

/-! ## Main theorems -/

/-- **Reflected patterns, self cap four (Section 3).** There is one infinite set `D ⊆ ℕ` with
`sup_s r_D(s) ≤ 4` such that, for every `U ⊆ ℕ` and every `k`, `sup_s r_{D,U}(s) ≤ k` forces
`|U ∩ [x, x + 2^d)| ≤ 8 (d+1)^3 ∑_{i<k} C(d,i)` for all `x, d`. Consequently no asymptotic basis
of order two with bounded representation function contains `D`, or any integer translate of
`D` (its nonnegative part), even after discarding finitely many elements of `D`. -/
theorem reflected_patterns_self_cap_four :
    ∃ D : Set ℕ, D.Infinite ∧ (∀ s, rep D D s ≤ 4) ∧
      (∀ U : Set ℕ, ∀ k : ℕ, (∀ s, rep D U s ≤ k) → ∀ x d : ℕ,
        (U ∩ Set.Ico x (x + 2 ^ d)).ncard ≤ 8 * (d + 1) ^ 3 * ∑ i ∈ range k, d.choose i) ∧
      (∀ A : Set ℕ, IsBasisOrderTwo A → BoundedRep A → ¬ D ⊆ A) ∧
      (∀ A : Set ℕ, IsBasisOrderTwo A → BoundedRep A → ∀ t : ℤ, ∀ E : Set ℕ, E.Finite →
        ¬ ∀ a ∈ D, a ∉ E → ∀ b : ℕ, (b : ℤ) = a + t → b ∈ A) :=
  ⟨D, D_infinite, rep_D_D_le_four, interval_bound,
    fun _ hA hC => not_basis_of_D_subset hA hC,
    fun _ hA hC t E hE => not_basis_of_contains_translate hA hC t E hE⟩

/-- **Exact binomial bound, self cap six (Section 2).** There is one infinite set `D₆ ⊆ ℕ` with
`sup_s r_{D₆}(s) ≤ 6` such that `sup_s r_{D₆,U}(s) ≤ k` forces
`|U ∩ [x, x + 2^d)| ≤ ∑_{i<k} C(d,i)`; again no bounded-representation basis of order two
contains a translate of `D₆`, even after discarding finitely many elements. -/
theorem reflected_patterns_self_cap_six :
    ∃ D : Set ℕ, D.Infinite ∧ (∀ s, rep D D s ≤ 6) ∧
      (∀ U : Set ℕ, ∀ k : ℕ, (∀ s, rep D U s ≤ k) → ∀ x d : ℕ,
        (U ∩ Set.Ico x (x + 2 ^ d)).ncard ≤ ∑ i ∈ range k, d.choose i) ∧
      (∀ A : Set ℕ, IsBasisOrderTwo A → BoundedRep A → ¬ D ⊆ A) ∧
      (∀ A : Set ℕ, IsBasisOrderTwo A → BoundedRep A → ∀ t : ℤ, ∀ E : Set ℕ, E.Finite →
        ¬ ∀ a ∈ D, a ∉ E → ∀ b : ℕ, (b : ℤ) = a + t → b ∈ A) :=
  ⟨D6, D6_infinite, rep_D6_D6_le_six, interval_bound_D6,
    fun _ hA hC => not_basis_of_D6_subset hA hC,
    fun _ hA hC t E hE => not_basis_of_contains_translate_D6 hA hC t E hE⟩

end ErdosTuranReflectedPatterns


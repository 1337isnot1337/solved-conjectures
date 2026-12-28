import Conjectures.NearestNeighbourProducts.Construction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Distances between the points of the construction

The vertices of `G_L` get integer coordinates, and all comparisons of distances in the written proof
are stated as inequalities between integers:

* `link_value` and `linkValue_lt`: the neighbours of a corner or a midpoint are strictly closer to
  it than all other points (proof of Theorem 1);
* `gap_spec` and `gap_link`: the balls of nodes and corners touch exactly along edges (Lemma 3);
* `mid_hor` and `one_le_hor_of_level_one`: the distances of midpoints that are needed for Lemma 3.

The grid coordinates of the written proof are used after a translation by `2 ^ L`: the point
`(a, b)` of `N_j` has the coordinates `u = 2 ^ j * (2 * a + 1) - 2 ^ L` and
`v = 2 ^ j * (2 * b + 1) - 2 ^ L`.
The bounds for `a` and `b` are not needed for the inequalities.
-/

namespace NearestNeighbourProducts

open RawVertex

/-! ## Coordinates -/

/-- The level of a vertex. -/
def level : RawVertex → ℕ
  | node j _ _ => j
  | corner j _ _ => j + 1
  | midU _ _ => 0
  | midV _ _ => 0

/-- The grid coordinate `u + 2 ^ L` of a vertex. -/
def gu : RawVertex → ℤ
  | node j a _ => 2 ^ j * (2 * a + 1)
  | corner j a _ => 2 ^ j * (2 * a + 1)
  | midU a _ => 2 * a + 2
  | midV a _ => 2 * a + 1

/-- The grid coordinate `v + 2 ^ L` of a vertex. -/
def gv : RawVertex → ℤ
  | node j _ b => 2 ^ j * (2 * b + 1)
  | corner j _ b => 2 ^ j * (2 * b + 1)
  | midU _ b => 2 * b + 1
  | midV _ b => 2 * b + 2

/-- Twice the square of the horizontal distance of two vertices. -/
def hor (r r' : RawVertex) : ℤ := (gu r - gu r') ^ 2 + (gv r - gv r') ^ 2

/-- The difference of the numbers `2 ^ level`. -/
def ver (r r' : RawVertex) : ℤ := 2 ^ level r - 2 ^ level r'

lemma hor_comm (r r' : RawVertex) : hor r r' = hor r' r := by unfold hor; ring

lemma hor_nonneg (r r' : RawVertex) : 0 ≤ hor r r' := by unfold hor; positivity

/-! ## Integer inequalities -/

lemma one_le_sq {t : ℤ} (h : t ≠ 0) : 1 ≤ t ^ 2 := by
  have : 0 < t ^ 2 := by positivity
  omega

lemma nine_le_sq {t : ℤ} (h : t ≤ -3 ∨ 3 ≤ t) : 9 ≤ t ^ 2 := by
  rcases h with h | h <;> nlinarith

lemma one_le_sq_add_sq {s t : ℤ} (h : s ≠ 0 ∨ t ≠ 0) : 1 ≤ s ^ 2 + t ^ 2 := by
  rcases h with h | h
  · nlinarith [one_le_sq h, sq_nonneg t]
  · nlinarith [one_le_sq h, sq_nonneg s]

/-- Twice the square of the distance from a corner or a midpoint to its neighbours in `G_L`, when
the heights are the numbers `2 ^ level`. -/
def linkValue : RawVertex → ℤ
  | corner j _ _ => 2 * (2 ^ j) ^ 2
  | _ => 1

lemma link_value {s r : RawVertex} (h : Link s r) : hor s r + 2 * ver s r ^ 2 = linkValue s := by
  cases h with
  | below j a b => simp only [hor, ver, gu, gv, level, linkValue]; ring
  | parent j a b =>
    have h1 : (2 * (a : ℤ) + 1 - 2 * (2 * ((a / 2 : ℕ) : ℤ) + 1)) ^ 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one a with h | h
      · have : (a : ℤ) = 2 * ((a / 2 : ℕ) : ℤ) := by omega
        rw [this]; ring
      · have : (a : ℤ) = 2 * ((a / 2 : ℕ) : ℤ) + 1 := by omega
        generalize ((a / 2 : ℕ) : ℤ) = q at *
        rw [this]; ring
    have h2 : (2 * (b : ℤ) + 1 - 2 * (2 * ((b / 2 : ℕ) : ℤ) + 1)) ^ 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one b with h | h
      · have : (b : ℤ) = 2 * ((b / 2 : ℕ) : ℤ) := by omega
        rw [this]; ring
      · have : (b : ℤ) = 2 * ((b / 2 : ℕ) : ℤ) + 1 := by omega
        generalize ((b / 2 : ℕ) : ℤ) = q at *
        rw [this]; ring
    simp only [hor, ver, gu, gv, level, linkValue]
    linear_combination (2 ^ j) ^ 2 * h1 + (2 ^ j) ^ 2 * h2
  | midU₁ a b => simp only [hor, ver, gu, gv, level, linkValue]; push_cast; ring
  | midU₂ a b => simp only [hor, ver, gu, gv, level, linkValue]; push_cast; ring
  | midV₁ a b => simp only [hor, ver, gu, gv, level, linkValue]; push_cast; ring
  | midV₂ a b => simp only [hor, ver, gu, gv, level, linkValue]; push_cast; ring

/-- If two exponents differ by at least two, then the powers of two have a ratio of at least
four. -/
lemma exists_pow_eq {i j : ℕ} (h : i + 2 ≤ j) :
    ∃ q : ℤ, 4 ≤ q ∧ (2 : ℤ) ^ j = 2 ^ i * q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨4 * 2 ^ k, ?_, by rw [pow_add, pow_add]; ring⟩
  have : (0 : ℤ) < 2 ^ k := by positivity
  omega

/-- The other vertices are farther away from a corner than its two neighbours. -/
lemma corner_lt {j a b : ℕ} {r : RawVertex} (hr : r ≠ corner j a b) (h : ¬ Link (corner j a b) r) :
    linkValue (corner j a b) < hor (corner j a b) r + 2 * ver (corner j a b) r ^ 2 := by
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have hP2 : (0 : ℤ) < (2 ^ j) ^ 2 := by positivity
  have h0 := hor_nonneg (corner j a b) r
  -- higher levels than that of the corner, which is `j + 1`
  have far_up : ∀ l, level r = l → j + 2 ≤ l →
      linkValue (corner j a b) < hor (corner j a b) r + 2 * ver (corner j a b) r ^ 2 := by
    intro l hl hjl
    obtain ⟨q, hq, hq'⟩ := exists_pow_eq hjl
    have h1 : ver (corner j a b) r = 2 ^ j * (2 - q) := by
      simp only [ver, hl, hq']; simp only [level]; ring
    rw [h1, mul_pow]
    simp only [linkValue]
    have : 4 ≤ (2 - q) ^ 2 := by nlinarith
    nlinarith
  -- levels that are at least two lower
  have far_down : ∀ l, level r = l → l + 1 ≤ j →
      linkValue (corner j a b) < hor (corner j a b) r + 2 * ver (corner j a b) r ^ 2 := by
    intro l hl hjl
    obtain ⟨q, hq, hq'⟩ := exists_pow_eq (show l + 2 ≤ j + 1 by omega)
    have h1 : ver (corner j a b) r = 2 ^ l * (q - 1) := by
      simp only [ver, hl]; simp only [level, hq']; ring
    have h2 : 2 * (2 : ℤ) ^ j = 2 ^ l * q := by rw [← hq']; ring
    have hl2 : (0 : ℤ) < (2 ^ l) ^ 2 := by positivity
    have h3 : 4 * linkValue (corner j a b) = (2 ^ l) ^ 2 * (2 * q ^ 2) := by
      simp only [linkValue]
      linear_combination 2 * (2 * 2 ^ j + 2 ^ l * q) * h2
    rw [h1, mul_pow]
    have h4 : 2 * q ^ 2 < 8 * (q - 1) ^ 2 := by nlinarith
    nlinarith
  rcases r with ⟨i, a', b'⟩ | ⟨i, a', b'⟩ | ⟨a', b'⟩ | ⟨a', b'⟩
  · rcases (show i + 1 ≤ j ∨ i = j ∨ i = j + 1 ∨ j + 2 ≤ i by omega) with hi | rfl | rfl | hi
    · exact far_down i rfl hi
    · have hne : (2 * ((a : ℤ) - a') ≠ 0) ∨ (2 * ((b : ℤ) - b') ≠ 0) := by
        by_contra hc
        push Not at hc
        have h1 : a' = a := by omega
        have h2 : b' = b := by omega
        exact h (by rw [h1, h2]; exact .below i a b)
      have h1 := one_le_sq_add_sq hne
      have h2 : hor (corner i a b) (node i a' b') + 2 * ver (corner i a b) (node i a' b') ^ 2 =
          (2 ^ i) ^ 2 * ((2 * ((a : ℤ) - a')) ^ 2 + (2 * ((b : ℤ) - b')) ^ 2 + 2) := by
        simp only [hor, ver, gu, gv, level]; ring
      rw [h2]; simp only [linkValue]; nlinarith
    · have h2 : hor (corner j a b) (node (j + 1) a' b') +
          2 * ver (corner j a b) (node (j + 1) a' b') ^ 2 =
          (2 ^ j) ^ 2 * ((2 * (a : ℤ) - 4 * a' - 1) ^ 2 + (2 * (b : ℤ) - 4 * b' - 1) ^ 2) := by
        simp only [hor, ver, gu, gv, level]; ring
      have h3 : 2 < (2 * (a : ℤ) - 4 * a' - 1) ^ 2 + (2 * (b : ℤ) - 4 * b' - 1) ^ 2 := by
        have ha := one_le_sq (show 2 * (a : ℤ) - 4 * a' - 1 ≠ 0 by omega)
        have hb := one_le_sq (show 2 * (b : ℤ) - 4 * b' - 1 ≠ 0 by omega)
        by_cases hc : a' = a / 2
        · have : b' ≠ b / 2 := fun hc' => h (by rw [hc, hc']; exact .parent j a b)
          have := nine_le_sq (show 2 * (b : ℤ) - 4 * b' - 1 ≤ -3 ∨ 3 ≤ 2 * (b : ℤ) - 4 * b' - 1 by
            omega)
          omega
        · have := nine_le_sq (show 2 * (a : ℤ) - 4 * a' - 1 ≤ -3 ∨ 3 ≤ 2 * (a : ℤ) - 4 * a' - 1 by
            omega)
          omega
      rw [h2]; simp only [linkValue]; nlinarith
    · exact far_up i rfl hi
  · rcases (show i + 2 ≤ j ∨ j = i + 1 ∨ i = j ∨ j + 1 ≤ i by omega) with hi | rfl | rfl | hi
    · exact far_down (i + 1) rfl (by omega)
    · have h1 := one_le_sq (show 4 * (a : ℤ) + 2 - 2 * a' - 1 ≠ 0 by omega)
      have h2 : hor (corner (i + 1) a b) (corner i a' b') +
          2 * ver (corner (i + 1) a b) (corner i a' b') ^ 2 =
          (2 ^ i) ^ 2 * ((4 * (a : ℤ) + 2 - 2 * a' - 1) ^ 2 + (4 * (b : ℤ) + 2 - 2 * b' - 1) ^ 2 +
            8) := by
        simp only [hor, ver, gu, gv, level]; ring
      have h3 : linkValue (corner (i + 1) a b) = (2 ^ i) ^ 2 * 8 := by
        simp only [linkValue]; ring
      rw [h2, h3]
      have : (0 : ℤ) < (2 ^ i) ^ 2 := by positivity
      nlinarith [sq_nonneg (4 * (b : ℤ) + 2 - 2 * b' - 1)]
    · have hne : ((a : ℤ) - a' ≠ 0) ∨ ((b : ℤ) - b' ≠ 0) := by
        by_contra hc
        push Not at hc
        have h1 : a' = a := by omega
        have h2 : b' = b := by omega
        exact hr (by rw [h1, h2])
      have h1 := one_le_sq_add_sq hne
      have h2 : hor (corner i a b) (corner i a' b') + 2 * ver (corner i a b) (corner i a' b') ^ 2 =
          (2 ^ i) ^ 2 * (4 * (((a : ℤ) - a') ^ 2 + ((b : ℤ) - b') ^ 2)) := by
        simp only [hor, ver, gu, gv, level]; ring
      rw [h2]; simp only [linkValue]; nlinarith
    · exact far_up (i + 1) rfl (by omega)
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · have h1 := one_le_sq (show 2 * (a : ℤ) - 2 * a' - 1 ≠ 0 by omega)
      have h2 : hor (corner 0 a b) (midU a' b') + 2 * ver (corner 0 a b) (midU a' b') ^ 2 =
          (2 * (a : ℤ) - 2 * a' - 1) ^ 2 + (2 * (b : ℤ) - 2 * b') ^ 2 + 2 := by
        simp only [hor, ver, gu, gv, level]; ring
      rw [h2]; simp only [linkValue]; nlinarith [sq_nonneg (2 * (b : ℤ) - 2 * b')]
    · exact far_down 0 rfl hj
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · have h1 := one_le_sq (show 2 * (b : ℤ) - 2 * b' - 1 ≠ 0 by omega)
      have h2 : hor (corner 0 a b) (midV a' b') + 2 * ver (corner 0 a b) (midV a' b') ^ 2 =
          (2 * (a : ℤ) - 2 * a') ^ 2 + (2 * (b : ℤ) - 2 * b' - 1) ^ 2 + 2 := by
        simp only [hor, ver, gu, gv, level]; ring
      rw [h2]; simp only [linkValue]; nlinarith [sq_nonneg (2 * (a : ℤ) - 2 * a')]
    · exact far_down 0 rfl hj

/-- Midpoints are not close to vertices of positive level. -/
lemma two_le_of_level {s r : RawVertex} (hs : level s = 0) (hr : 1 ≤ level r) :
    2 ≤ hor s r + 2 * ver s r ^ 2 := by
  have h0 := hor_nonneg s r
  have h1 : ver s r ≠ 0 := by
    have : (2 : ℤ) ^ 1 ≤ 2 ^ level r := pow_le_pow_right₀ (by norm_num) hr
    simp only [ver, hs]; omega
  have := one_le_sq h1
  omega

lemma midU_hor {a b : ℕ} {r : RawVertex} (hl : level r = 0) (hr : r ≠ midU a b)
    (h : ¬ Link (midU a b) r) : 2 ≤ hor (midU a b) r := by
  rcases r with ⟨i, a', b'⟩ | ⟨i, a', b'⟩ | ⟨a', b'⟩ | ⟨a', b'⟩
  · obtain rfl : i = 0 := hl
    have h2 : hor (midU a b) (node 0 a' b') =
        (2 * (a : ℤ) - 2 * a' + 1) ^ 2 + 4 * ((b : ℤ) - b') ^ 2 := by
      simp only [hor, gu, gv]; ring
    rw [h2]
    have h1 := one_le_sq (show 2 * (a : ℤ) - 2 * a' + 1 ≠ 0 by omega)
    by_cases hb : b' = b
    · have h3 : a' ≠ a := fun ha => h (by rw [ha, hb]; exact .midU₁ a b)
      have h4 : a' ≠ a + 1 := fun ha => h (by rw [ha, hb]; exact .midU₂ a b)
      have := nine_le_sq (show 2 * (a : ℤ) - 2 * a' + 1 ≤ -3 ∨ 3 ≤ 2 * (a : ℤ) - 2 * a' + 1 by
        omega)
      nlinarith [sq_nonneg ((b : ℤ) - b')]
    · have := one_le_sq (show (b : ℤ) - b' ≠ 0 by omega)
      omega
  · simp [level] at hl
  · have hne : ((a : ℤ) - a' ≠ 0) ∨ ((b : ℤ) - b' ≠ 0) := by
      by_contra hc
      push Not at hc
      have h1 : a' = a := by omega
      have h2 : b' = b := by omega
      exact hr (by rw [h1, h2])
    have h1 := one_le_sq_add_sq hne
    have h2 : hor (midU a b) (midU a' b') = 4 * (((a : ℤ) - a') ^ 2 + ((b : ℤ) - b') ^ 2) := by
      simp only [hor, gu, gv]; ring
    omega
  · have h1 := one_le_sq (show 2 * (a : ℤ) - 2 * a' + 1 ≠ 0 by omega)
    have h3 := one_le_sq (show 2 * (b : ℤ) - 2 * b' - 1 ≠ 0 by omega)
    have h2 : hor (midU a b) (midV a' b') =
        (2 * (a : ℤ) - 2 * a' + 1) ^ 2 + (2 * (b : ℤ) - 2 * b' - 1) ^ 2 := by
      simp only [hor, gu, gv]; ring
    omega

/-- Exchange the two grid coordinates. -/
def swap : RawVertex → RawVertex
  | node j a b => node j b a
  | corner j a b => corner j b a
  | midU a b => midV b a
  | midV a b => midU b a

lemma swap_swap (r : RawVertex) : swap (swap r) = r := by cases r <;> rfl

lemma level_swap (r : RawVertex) : level (swap r) = level r := by cases r <;> rfl

lemma hor_swap (r r' : RawVertex) : hor (swap r) (swap r') = hor r r' := by
  have hu : ∀ r, gu (swap r) = gv r := by rintro (_ | _ | _ | _) <;> rfl
  have hv : ∀ r, gv (swap r) = gu r := by rintro (_ | _ | _ | _) <;> rfl
  unfold hor
  rw [hu, hu, hv, hv, add_comm]

lemma link_swap {s r : RawVertex} (h : Link s r) : Link (swap s) (swap r) := by
  cases h <;> constructor

lemma midV_hor {a b : ℕ} {r : RawVertex} (hl : level r = 0) (hr : r ≠ midV a b)
    (h : ¬ Link (midV a b) r) : 2 ≤ hor (midV a b) r := by
  rw [← hor_swap]
  refine midU_hor (by rwa [level_swap]) (fun e => hr ?_) fun e => h ?_
  · rw [← swap_swap r, e]; rfl
  · have := link_swap e
    rwa [swap_swap] at this

/-- Corners and midpoints. -/
def IsSub : RawVertex → Prop
  | node _ _ _ => False
  | _ => True

/-- For each corner and each midpoint the neighbours in `G_L` are strictly closer than all other
points. -/
lemma linkValue_lt {s r : RawVertex} (hs : IsSub s) (hr : r ≠ s) (h : ¬ Link s r) :
    linkValue s < hor s r + 2 * ver s r ^ 2 := by
  rcases s with ⟨i, a, b⟩ | ⟨i, a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact hs.elim
  · exact corner_lt hr h
  · refine lt_of_lt_of_le (show (1 : ℤ) < 2 by norm_num) ?_
    rcases Nat.eq_zero_or_pos (level r) with hl | hl
    · have := midU_hor hl hr h
      nlinarith [sq_nonneg (ver (midU a b) r)]
    · exact two_le_of_level rfl hl
  · refine lt_of_lt_of_le (show (1 : ℤ) < 2 by norm_num) ?_
    rcases Nat.eq_zero_or_pos (level r) with hl | hl
    · have := midV_hor hl hr h
      nlinarith [sq_nonneg (ver (midV a b) r)]
    · exact two_le_of_level rfl hl

/-! ## Contacts of the balls of nodes and corners -/

/-- Sixteen times the difference of the squares of the distance of two centres and of the sum of the
two radii, for the balls of nodes and corners. -/
def gap (r r' : RawVertex) : ℤ := 8 * hor r r' + 9 * ver r r' ^ 2 - (2 ^ level r + 2 ^ level r') ^ 2

lemma gap_comm (r r' : RawVertex) : gap r r' = gap r' r := by
  unfold gap; rw [hor_comm]; unfold ver; ring

lemma gap_pos_of_far {r r' : RawVertex} (h : level r + 2 ≤ level r') : 0 < gap r r' := by
  obtain ⟨q, hq, hq'⟩ := exists_pow_eq h
  have h0 := hor_nonneg r r'
  have hP2 : (0 : ℤ) < (2 ^ level r) ^ 2 := by positivity
  have h1 : gap r r' = 8 * hor r r' + (2 ^ level r) ^ 2 * (9 * (q - 1) ^ 2 - (q + 1) ^ 2) := by
    unfold gap ver; rw [hq']; ring
  have h2 : 0 < 9 * (q - 1) ^ 2 - (q + 1) ^ 2 := by nlinarith
  have := mul_pos hP2 h2
  omega

lemma gap_node_node {i j a b a' b' : ℕ} (hij : i ≤ j) (hne : node i a b ≠ node j a' b') :
    0 < gap (node i a b) (node j a' b') := by
  have hP2 : (0 : ℤ) < (2 ^ i) ^ 2 := by positivity
  rcases (show i = j ∨ j = i + 1 ∨ i + 2 ≤ j by omega) with rfl | rfl | h
  · have h1 := one_le_sq_add_sq (s := (a : ℤ) - a') (t := (b : ℤ) - b') (by
      by_contra hc
      push Not at hc
      exact hne (by rw [show a = a' by omega, show b = b' by omega]))
    have h2 : gap (node i a b) (node i a' b') =
        (2 ^ i) ^ 2 * (32 * (((a : ℤ) - a') ^ 2 + ((b : ℤ) - b') ^ 2) - 4) := by
      simp only [gap, hor, ver, gu, gv, level]; ring
    rw [h2]; exact mul_pos hP2 (by omega)
  · have h1 := one_le_sq_add_sq (s := 2 * (a : ℤ) - 4 * a' - 1) (t := 2 * (b : ℤ) - 4 * b' - 1)
      (Or.inl (by omega))
    have h2 : gap (node i a b) (node (i + 1) a' b') = (2 ^ i) ^ 2 *
        (8 * ((2 * (a : ℤ) - 4 * a' - 1) ^ 2 + (2 * (b : ℤ) - 4 * b' - 1) ^ 2)) := by
      simp only [gap, hor, ver, gu, gv, level]; ring
    rw [h2]; exact mul_pos hP2 (by omega)
  · exact gap_pos_of_far h

lemma gap_corner_corner {i j a b a' b' : ℕ} (hij : i ≤ j) (hne : corner i a b ≠ corner j a' b') :
    0 < gap (corner i a b) (corner j a' b') := by
  have hP2 : (0 : ℤ) < (2 ^ i) ^ 2 := by positivity
  rcases (show i = j ∨ j = i + 1 ∨ i + 2 ≤ j by omega) with rfl | rfl | h
  · have h1 := one_le_sq_add_sq (s := (a : ℤ) - a') (t := (b : ℤ) - b') (by
      by_contra hc
      push Not at hc
      exact hne (by rw [show a = a' by omega, show b = b' by omega]))
    have h2 : gap (corner i a b) (corner i a' b') =
        (2 ^ i) ^ 2 * (32 * (((a : ℤ) - a') ^ 2 + ((b : ℤ) - b') ^ 2) - 16) := by
      simp only [gap, hor, ver, gu, gv, level]; ring
    rw [h2]; exact mul_pos hP2 (by omega)
  · have h1 := one_le_sq_add_sq (s := 2 * (a : ℤ) - 4 * a' - 1) (t := 2 * (b : ℤ) - 4 * b' - 1)
      (Or.inl (by omega))
    have h2 : gap (corner i a b) (corner (i + 1) a' b') = (2 ^ i) ^ 2 *
        (8 * ((2 * (a : ℤ) - 4 * a' - 1) ^ 2 + (2 * (b : ℤ) - 4 * b' - 1) ^ 2)) := by
      simp only [gap, hor, ver, gu, gv, level]; ring
    rw [h2]; exact mul_pos hP2 (by omega)
  · exact gap_pos_of_far (by simp only [level]; omega)

lemma gap_corner_node {i j a b a' b' : ℕ} :
    0 ≤ gap (corner i a b) (node j a' b') ∧
      (gap (corner i a b) (node j a' b') = 0 → Link (corner i a b) (node j a' b')) := by
  have hP2 : (0 : ℤ) < (2 ^ i) ^ 2 := by positivity
  have pos : 0 < gap (corner i a b) (node j a' b') → 0 ≤ gap (corner i a b) (node j a' b') ∧
      (gap (corner i a b) (node j a' b') = 0 → Link (corner i a b) (node j a' b')) :=
    fun h => ⟨h.le, fun h' => absurd h' h.ne'⟩
  rcases (show j + 1 ≤ i ∨ j = i ∨ j = i + 1 ∨ j = i + 2 ∨ i + 3 ≤ j by omega) with
    h | rfl | rfl | rfl | h
  · rw [gap_comm] at pos ⊢
    exact pos (gap_pos_of_far (by simp only [level]; omega))
  · have h2 : gap (corner j a b) (node j a' b') =
        (2 ^ j) ^ 2 * (32 * (((a : ℤ) - a') ^ 2 + ((b : ℤ) - b') ^ 2)) := by
      simp only [gap, hor, ver, gu, gv, level]; ring
    refine ⟨by rw [h2]; positivity, fun h => ?_⟩
    by_cases hc : (a : ℤ) - a' ≠ 0 ∨ (b : ℤ) - b' ≠ 0
    · have h1 := one_le_sq_add_sq hc
      rw [h2] at h
      exact absurd h (mul_pos hP2 (by omega)).ne'
    · push Not at hc
      rw [show a' = a by omega, show b' = b by omega]
      exact .below j a b
  · have h2 : gap (corner i a b) (node (i + 1) a' b') = (2 ^ i) ^ 2 *
        (8 * ((2 * (a : ℤ) - 4 * a' - 1) ^ 2 + (2 * (b : ℤ) - 4 * b' - 1) ^ 2) - 16) := by
      simp only [gap, hor, ver, gu, gv, level]; ring
    have ha := one_le_sq (show 2 * (a : ℤ) - 4 * a' - 1 ≠ 0 by omega)
    have hb := one_le_sq (show 2 * (b : ℤ) - 4 * b' - 1 ≠ 0 by omega)
    refine ⟨by rw [h2]; exact mul_nonneg hP2.le (by omega), fun h => ?_⟩
    rw [h2] at h
    have h3 := (mul_eq_zero.1 h).resolve_left hP2.ne'
    have ha' : a' = a / 2 := by
      by_contra hc
      have := nine_le_sq (show 2 * (a : ℤ) - 4 * a' - 1 ≤ -3 ∨ 3 ≤ 2 * (a : ℤ) - 4 * a' - 1 by
        omega)
      omega
    have hb' : b' = b / 2 := by
      by_contra hc
      have := nine_le_sq (show 2 * (b : ℤ) - 4 * b' - 1 ≤ -3 ∨ 3 ≤ 2 * (b : ℤ) - 4 * b' - 1 by
        omega)
      omega
    rw [ha', hb']
    exact .parent i a b
  · refine pos ?_
    have h1 := one_le_sq_add_sq (s := 2 * (a : ℤ) - 8 * a' - 3) (t := 2 * (b : ℤ) - 8 * b' - 3)
      (Or.inl (by omega))
    have h2 : gap (corner i a b) (node (i + 2) a' b') = (2 ^ i) ^ 2 *
        (8 * ((2 * (a : ℤ) - 8 * a' - 3) ^ 2 + (2 * (b : ℤ) - 8 * b' - 3) ^ 2)) := by
      simp only [gap, hor, ver, gu, gv, level]; ring
    rw [h2]; exact mul_pos hP2 (by omega)
  · exact pos (gap_pos_of_far h)

/-- Midpoints. -/
def IsMid : RawVertex → Prop
  | midU _ _ => True
  | midV _ _ => True
  | _ => False

lemma gap_spec {r r' : RawVertex} (h : ¬ IsMid r) (h' : ¬ IsMid r') (hne : r ≠ r') :
    0 ≤ gap r r' ∧ (gap r r' = 0 → Link r r' ∨ Link r' r) := by
  have pos : 0 < gap r r' → 0 ≤ gap r r' ∧ (gap r r' = 0 → Link r r' ∨ Link r' r) :=
    fun h => ⟨h.le, fun h' => absurd h' h.ne'⟩
  rcases r with ⟨i, a, b⟩ | ⟨i, a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · rcases r' with ⟨j, a', b'⟩ | ⟨j, a', b'⟩ | ⟨a', b'⟩ | ⟨a', b'⟩
    · refine pos ?_
      rcases le_total i j with hij | hij
      · exact gap_node_node hij hne
      · rw [gap_comm]; exact gap_node_node hij hne.symm
    · rw [gap_comm]
      exact ⟨gap_corner_node.1, fun h => Or.inr (gap_corner_node.2 h)⟩
    · exact (h' trivial).elim
    · exact (h' trivial).elim
  · rcases r' with ⟨j, a', b'⟩ | ⟨j, a', b'⟩ | ⟨a', b'⟩ | ⟨a', b'⟩
    · exact ⟨gap_corner_node.1, fun h => Or.inl (gap_corner_node.2 h)⟩
    · refine pos ?_
      rcases le_total i j with hij | hij
      · exact gap_corner_corner hij hne
      · rw [gap_comm]; exact gap_corner_corner hij hne.symm
    · exact (h' trivial).elim
    · exact (h' trivial).elim
  · exact (h trivial).elim
  · exact (h trivial).elim

lemma gap_link {s r : RawVertex} (hs : ¬ IsMid s) (h : Link s r) : gap s r = 0 := by
  have h1 := link_value h
  cases h with
  | below j a b => simp only [gap, hor, ver, gu, gv, level]; ring
  | parent j a b =>
    simp only [gap, linkValue, ver, level] at h1 ⊢
    linear_combination 8 * h1
  | _ => exact (hs trivial).elim

/-! ## Midpoints -/

/-- The position of a midpoint is different from that of every vertex of level one. -/
lemma one_le_hor_of_level_one {s r : RawVertex} (hs : IsMid s) (hr : level r = 1) :
    1 ≤ hor s r := by
  rcases s with ⟨i, a, b⟩ | ⟨i, a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact hs.elim
  · exact hs.elim
  all_goals
    rcases r with ⟨i, a', b'⟩ | ⟨i, a', b'⟩ | ⟨a', b'⟩ | ⟨a', b'⟩
    · obtain rfl : i = 1 := hr
      refine one_le_sq_add_sq ?_
      simp only [gu, gv]; omega
    · obtain rfl : i = 0 := by simpa [level] using hr
      refine one_le_sq_add_sq ?_
      simp only [gu, gv]; omega
    · simp [level] at hr
    · simp [level] at hr

/-- Two midpoints, and a midpoint and a node of level `0` that are not adjacent, have horizontal
distance at least one. -/
lemma mid_hor {s r : RawVertex} (hs : IsMid s) (hl : level r = 0) (hr : r ≠ s) (h : ¬ Link s r) :
    2 ≤ hor s r := by
  rcases s with ⟨i, a, b⟩ | ⟨i, a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact hs.elim
  · exact hs.elim
  · exact midU_hor hl hr h
  · exact midV_hor hl hr h

end NearestNeighbourProducts

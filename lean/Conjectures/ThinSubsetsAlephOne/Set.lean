import Conjectures.ThinSubsetsAlephOne.Group
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.SymmDiff
import Mathlib.Algebra.Ring.Parity

/-!
# Thin subsets of groups of cardinality `ℵ₁`: the set

The set `T` of Section 3 of the written proof. `Edge t x` lists the pairs in Proposition 3.2.
-/

open Set

namespace ThinSubsetsAlephOne

/-! ### The paths -/

/-- The letter by which `pw ξ (i + 1)` differs from `pw ξ i`. -/
def step (ξ : Omega1) (i : ℕ) : F := if Even i then fa ξ else fh (i / 2)

/-- The words `π_ξ(i)`: `π_ξ(0) = p ξ`, `π_ξ(2k+1) = a ξ * π_ξ(2k)` and
`π_ξ(2k+2) = h k * π_ξ(2k+1)`; see `pw_odd` and `pw_even`. -/
def pw (ξ : Omega1) : ℕ → F
  | 0 => fp ξ
  | i + 1 => step ξ i * pw ξ i

theorem pw_zero (ξ : Omega1) : pw ξ 0 = fp ξ := rfl

theorem step_even (ξ : Omega1) (k : ℕ) : step ξ (2 * k) = fa ξ := by simp [step]

theorem step_odd (ξ : Omega1) (k : ℕ) : step ξ (2 * k + 1) = fh k := by
  have : (2 * k + 1) / 2 = k := by omega
  simp [step, this]

theorem pw_odd (ξ : Omega1) (k : ℕ) : pw ξ (2 * k + 1) = fa ξ * pw ξ (2 * k) := by
  rw [pw, step_even]

theorem pw_even (ξ : Omega1) (k : ℕ) : pw ξ (2 * k + 2) = fh k * pw ξ (2 * k + 1) := by
  rw [pw, step_odd]

open Classical in
theorem ex_p_pw (ζ ξ : Omega1) (i : ℕ) : ex (.p ζ) (pw ξ i) = if ξ = ζ then 1 else 0 := by
  induction i with
  | zero => simp [pw]
  | succ i ih => rw [pw, ex_mul, ih, step]; split_ifs <;> simp

open Classical in
theorem ex_a_pw (ζ ξ : Omega1) (i : ℕ) :
    ex (.a ζ) (pw ξ i) = if ξ = ζ then (((i + 1) / 2 : ℕ) : ℤ) else 0 := by
  induction i with
  | zero => simp [pw]
  | succ i ih =>
    rw [pw, ex_mul, ih, step]
    rcases Nat.even_or_odd i with h | h
    · by_cases h2 : ξ = ζ
      · obtain ⟨k, rfl⟩ := h
        simp [h2]; omega
      · simp [h, h2]
    · by_cases h2 : ξ = ζ
      · obtain ⟨k, rfl⟩ := h
        simp [h2]; omega
      · simp [Nat.not_even_iff_odd.mpr h, h2]

theorem ex_h_pw (k : ℕ) (ξ : Omega1) (i : ℕ) :
    ex (.h k) (pw ξ i) = if k < i / 2 then 1 else 0 := by
  induction i with
  | zero => simp [pw]
  | succ i ih =>
    rw [pw, ex_mul, ih, step]
    rcases Nat.even_or_odd i with h | h
    · obtain ⟨m, rfl⟩ := h
      have h1 : (m + m + 1) / 2 = (m + m) / 2 := by omega
      simp [h1]
    · obtain ⟨m, rfl⟩ := h
      have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      have h2 : (2 * m + 1) / 2 = m := by omega
      have h3 : ¬ Even (2 * m + 1) := by simp
      simp only [h1, h2, h3, ite_false, ex_of, Gen.h.injEq]
      split_ifs <;> omega

theorem pw_inj {ξ ζ : Omega1} {i j : ℕ} (h : pw ξ i = pw ζ j) : ξ = ζ ∧ i = j := by
  have h1 : ξ = ζ := by
    have := congrArg (ex (.p ζ)) h
    simp only [ex_p_pw] at this
    by_contra h2
    simp [h2] at this
  subst h1
  refine ⟨rfl, ?_⟩
  have h1 := congrArg (ex (.a ξ)) h
  simp only [ex_a_pw, ite_true] at h1
  have h2 := congrArg (ex (.h (i / 2))) h
  have h3 := congrArg (ex (.h (j / 2))) h
  simp only [ex_h_pw] at h2 h3
  split_ifs at h2 h3 <;> omega

/-- `a ξ` or its inverse, whichever moves `π_ξ(i)` along the path. -/
def aLetter (ξ : Omega1) (i : ℕ) : F := if Even i then fa ξ else (fa ξ)⁻¹

/-- For `0 < i`, the letter `h k` or its inverse that moves `π_ξ(i)` along the path. -/
def hLetter (i : ℕ) : F := if Even i then (fh (i / 2 - 1))⁻¹ else fh (i / 2)

theorem quotient_of_adjacent {w : F} {ξ : Omega1} {i j : ℕ} (h : pw ξ j = w * pw ξ i)
    (h2 : j = i + 1 ∨ i = j + 1) : w = aLetter ξ i ∨ (0 < i ∧ w = hLetter i) := by
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩ <;> rcases h2 with h2 | h2
  · subst h2
    rw [pw_odd] at h
    exact .inl (by simpa [aLetter] using (mul_right_cancel h).symm)
  · right
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    obtain rfl : j = 2 * m + 1 := by omega
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, pw_even, ← mul_assoc, right_eq_mul] at h
    refine ⟨by omega, ?_⟩
    simpa [hLetter] using eq_inv_of_mul_eq_one_left h
  · right
    subst h2
    rw [show 2 * k + 1 + 1 = 2 * k + 2 by ring, pw_even] at h
    refine ⟨by omega, ?_⟩
    have h3 : (2 * k + 1) / 2 = k := by omega
    simpa [hLetter, h3] using (mul_right_cancel h).symm
  · left
    obtain rfl : j = 2 * k := by omega
    rw [pw_odd, ← mul_assoc, right_eq_mul] at h
    simpa [aLetter] using eq_inv_of_mul_eq_one_left h

/-- The statement (3.1) up to finitely many points: if `w ≠ 1`, then only finitely many points
`π_ξ(i)` are moved by `w` to a point of a path, apart from the moves between neighbours on a
path, for which `w` is a letter. -/
theorem quotient_finite {w : F} (hw : w ≠ 1) : ∃ Φ : Set (Omega1 × ℕ), Φ.Finite ∧
    ∀ ζ j ξ i, pw ζ j = w * pw ξ i → (ξ, i) ∈ Φ ∨
      (ζ = ξ ∧ (j = i + 1 ∨ i = j + 1) ∧ (w = aLetter ξ i ∨ (0 < i ∧ w = hLetter i))) := by
  classical
  by_cases hne : ∃ ζ j ξ i, pw ζ j = w * pw ξ i ∧ ¬ (ζ = ξ ∧ (j = i + 1 ∨ i = j + 1))
  swap
  · push Not at hne
    refine ⟨∅, finite_empty, fun ζ j ξ i h => .inr ?_⟩
    obtain ⟨rfl, h2⟩ := hne ζ j ξ i h
    exact ⟨rfl, h2, quotient_of_adjacent h h2⟩
  obtain ⟨ζ₀, j₀, ξ₀, i₀, h₀, hn₀⟩ := hne
  refine ⟨{ξ₀} ×ˢ Iic (2 * (i₀ + j₀) + 3), (finite_singleton _).prod (finite_Iic _), ?_⟩
  intro ζ j ξ i h
  by_cases hadj : ζ = ξ ∧ (j = i + 1 ∨ i = j + 1)
  · obtain ⟨rfl, h2⟩ := hadj
    exact .inr ⟨rfl, h2, quotient_of_adjacent h h2⟩
  left
  have hp : ∀ g, ex g (pw ζ j) - ex g (pw ξ i) = ex g (pw ζ₀ j₀) - ex g (pw ξ₀ i₀) := by
    intro g; rw [h, h₀, ex_mul, ex_mul]; ring
  have hij : ζ = ξ → i ≠ j := by
    rintro rfl rfl
    exact hw (by simpa using h)
  simp only [mem_prod, mem_singleton_iff, mem_Iic]
  by_cases h0 : ζ₀ = ξ₀
  · subst h0
    have h1 : ζ = ξ := by
      have := hp (.p ζ)
      simp only [ex_p_pw, ite_true] at this
      by_contra h2
      simp [Ne.symm h2] at this
    subst h1
    have hij := hij rfl
    have hn : ¬ (j = i + 1 ∨ i = j + 1) := fun h => hadj ⟨rfl, h⟩
    refine ⟨?_, ?_⟩
    · by_contra h2
      have := hp (.a ζ)
      simp only [ex_a_pw, ite_true, ite_eq_right (Ne.symm h2)] at this
      omega
    · have h3 := hp (.h (i / 2))
      have h4 := hp (.h (i / 2 - 1))
      simp only [ex_h_pw] at h3 h4
      split_ifs at h3 h4 <;> omega
  · have h1 : ξ = ξ₀ := by
      have := hp (.p ξ₀)
      simp only [ex_p_pw, ite_true, ite_eq_right h0] at this
      by_contra h2
      rw [ite_eq_right h2] at this
      split_ifs at this <;> omega
    subst h1
    refine ⟨rfl, ?_⟩
    have h2 : ζ ≠ ξ := by
      rintro rfl
      have := hp (.p ζ)
      simp [ex_p_pw, h0] at this
    have := hp (.a ξ)
    simp only [ex_a_pw, ite_true, ite_eq_right h0, ite_eq_right h2] at this
    omega

/-! ### The set `T` -/

/-- `Near η ξ i` says that `π_ξ(i)` is one of the points `u_{ξη}`, `v_{ξη}`. -/
def Near (η ξ : Omega1) (i : ℕ) : Prop := ξ < η ∧ (i = 2 * phi η ξ ∨ i = 2 * phi η ξ + 2)

/-- The set `Π` of the points of the paths, as a subset of `G`. -/
def pathSet : Set G := {x | ∃ ξ i, x = io (pw ξ i)}

/-- The set `Y` of the points `y_{ξη} = b η * u_{ξη}` and `z_{ξη} = b η * v_{ξη}`. -/
def layerSet : Set G := {x | ∃ η ξ i, Near η ξ i ∧ x = b η * io (pw ξ i)}

/-- The set `T`. -/
def T : Set G := pathSet ∪ layerSet

theorem path_mem (ξ : Omega1) (i : ℕ) : io (pw ξ i) ∈ T := .inl ⟨ξ, i, rfl⟩

theorem layer_mem {η ξ : Omega1} {i : ℕ} (h : Near η ξ i) : b η * io (pw ξ i) ∈ T :=
  .inr ⟨η, ξ, i, h, rfl⟩

theorem layer_ne_path (η ξ ζ : Omega1) (i j : ℕ) : b η * io (pw ξ i) ≠ io (pw ζ j) :=
  fun h => b_mul_notMem η (pw ξ i) (h ▸ ⟨_, rfl⟩)

theorem path_inj {ξ ζ : Omega1} {i j : ℕ} (h : io (pw ξ i) = io (pw ζ j)) : ξ = ζ ∧ i = j :=
  pw_inj (io_injective h)

theorem layer_inj {η μ ξ ζ : Omega1} {i j : ℕ} (h : b η * io (pw ξ i) = b μ * io (pw ζ j)) :
    η = μ ∧ ξ = ζ ∧ i = j :=
  ⟨(b_mul_inj h).1, pw_inj (b_mul_inj h).2⟩

/-- By the relations of `G`, `z_{ξη} = s_k * y_{ξη}` for `k = φ_η(ξ)`. -/
theorem layer_step {ξ η : Omega1} (h : ξ < η) :
    b η * io (pw ξ (2 * phi η ξ + 2)) =
      io (fs (phi η ξ)) * (b η * io (pw ξ (2 * phi η ξ))) := by
  rw [pw_even, pw_odd, ← mul_assoc, map_mul io (_ * _), ← mul_assoc, b_rel h, mul_assoc]

/-- The pairs of a point `x` and a group element `t` in the list of Proposition 3.2. -/
inductive Edge : G → G → Prop
  | a (ξ i) : Edge (io (aLetter ξ i)) (io (pw ξ i))
  | h (ξ i) : 0 < i → Edge (io (hLetter i)) (io (pw ξ i))
  | b (η ξ i) : Near η ξ i → Edge (b η) (io (pw ξ i))
  | b' (η ξ i) : Near η ξ i → Edge (b η)⁻¹ (b η * io (pw ξ i))
  | s (η ξ) : ξ < η → Edge (io (fs (phi η ξ))) (b η * io (pw ξ (2 * phi η ξ)))
  | s' (η ξ) : ξ < η → Edge (io (fs (phi η ξ))⁻¹) (b η * io (pw ξ (2 * phi η ξ + 2)))

theorem aLetter_inj {ξ ζ : Omega1} {i j : ℕ} (h : aLetter ξ i = aLetter ζ j) : ξ = ζ := by
  have := congrArg (ex (.a ζ)) h
  by_contra hne
  simp only [aLetter] at this
  split_ifs at this <;> simp [hne] at this

theorem hLetter_le {i j : ℕ} (h : hLetter i = hLetter j) : i ≤ j + 4 := by
  by_contra hlt
  simp only [hLetter] at h
  split_ifs at h
  all_goals
    have h11 := congrArg (ex (.h (i / 2))) h
    have h12 := congrArg (ex (.h (i / 2 - 1))) h
    simp at h11 h12
    split_ifs at h11 h12 <;> omega

theorem phi_le_finite (η : Omega1) (n : ℕ) : {ξ | ξ < η ∧ phi η ξ ≤ n}.Finite :=
  Set.Finite.of_finite_image ((finite_Iic n).subset (by rintro _ ⟨ξ, h, rfl⟩; exact h.2))
    (fun x hx y hy h => phi_injOn η hx.1 hy.1 h)

/-- Points at which `w` is the letter `a ξ` or its inverse, close to the heights given by `η`. -/
theorem aLetter_finite (η : Omega1) (w : F) :
    {p : Omega1 × ℕ | w = aLetter p.1 p.2 ∧ p.1 < η ∧ p.2 ≤ 2 * phi η p.1 + 3}.Finite := by
  rcases eq_empty_or_nonempty
    {p : Omega1 × ℕ | w = aLetter p.1 p.2 ∧ p.1 < η ∧ p.2 ≤ 2 * phi η p.1 + 3} with h0 | h0
  · rw [h0]; exact finite_empty
  · obtain ⟨⟨ξ₀, i₀⟩, h2, -, -⟩ := h0
    refine ((finite_singleton ξ₀).prod (finite_Iic (2 * phi η ξ₀ + 3))).subset ?_
    rintro ⟨ξ, i⟩ ⟨h3, -, h4⟩
    obtain rfl : ξ = ξ₀ := aLetter_inj (h3.symm.trans h2)
    exact ⟨rfl, h4⟩

/-- Points at which `w` is a letter `h k` or its inverse, close to the heights given by `η`. -/
theorem hLetter_finite (η : Omega1) (w : F) :
    {p : Omega1 × ℕ | w = hLetter p.2 ∧ p.1 < η ∧ 2 * phi η p.1 ≤ p.2 + 1}.Finite := by
  rcases eq_empty_or_nonempty
    {p : Omega1 × ℕ | w = hLetter p.2 ∧ p.1 < η ∧ 2 * phi η p.1 ≤ p.2 + 1} with h0 | h0
  · rw [h0]; exact finite_empty
  · obtain ⟨⟨ξ₀, i₀⟩, h2, -, -⟩ := h0
    refine ((phi_le_finite η (i₀ + 5)).prod (finite_Iic (i₀ + 4))).subset ?_
    rintro ⟨ξ, i⟩ ⟨h6, h7, h8⟩
    have h9 : i ≤ i₀ + 4 := hLetter_le (h6.symm.trans h2)
    simp only at h7 h8
    exact ⟨⟨h7, by simp only; omega⟩, h9⟩

/-- For fixed `η` and `w`, only finitely many points `π_ξ(i)` are moved by `b η * w` to a point of
`Y`, unless `w = 1`. -/
theorem layer_quotient_finite (η : Omega1) {w : F} (hw : w ≠ 1) :
    {p : Omega1 × ℕ | ∃ ζ j, Near η ζ j ∧ pw ζ j = w * pw p.1 p.2}.Finite := by
  obtain ⟨Φ, hΦ, h⟩ := quotient_finite hw
  refine ((hΦ.union (aLetter_finite η w)).union (hLetter_finite η w)).subset ?_
  rintro ⟨ξ, i⟩ ⟨ζ, j, ⟨hj1, hj2⟩, he⟩
  rcases h ζ j ξ i he with h3 | ⟨rfl, h3, h4 | ⟨-, h4⟩⟩
  · exact .inl (.inl h3)
  · exact .inl (.inr ⟨h4, hj1, by simp only; omega⟩)
  · exact .inr ⟨h4, hj1, by simp only; omega⟩

theorem aLetter_step (ξ : Omega1) (i : ℕ) : ∃ j, (Even i ↔ ¬ Even j) ∧
    aLetter ξ i * pw ξ i = pw ξ j ∧ (aLetter ξ i)⁻¹ = aLetter ξ j := by
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · exact ⟨2 * k + 1, by simp, by simp [pw_odd, aLetter], by simp [aLetter]⟩
  · exact ⟨2 * k, by simp, by simp [pw_odd, aLetter], by simp [aLetter]⟩

theorem hLetter_step (ξ : Omega1) {i : ℕ} (hi : 0 < i) : ∃ j, 0 < j ∧ (Even i ↔ ¬ Even j) ∧
    hLetter i * pw ξ i = pw ξ j ∧ (hLetter i)⁻¹ = hLetter j := by
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have h3 : (2 * m + 1) / 2 = m := by omega
    refine ⟨2 * m + 1, by omega, by simp, ?_, by simp [hLetter, h3]⟩
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, pw_even]
    simp [hLetter, show 2 * m + 2 = 2 * (m + 1) by ring]
  · have h3 : (2 * k + 1) / 2 = k := by omega
    have h4 : 2 * k + 2 = 2 * (k + 1) := by ring
    exact ⟨2 * k + 2, by omega, by simp [h4], by simp [pw_even, hLetter, h3],
      by simp [hLetter, h3, h4]⟩

theorem Edge.mem {t x : G} (h : Edge t x) : x ∈ T := by
  cases h with
  | a ξ i => exact path_mem ..
  | h ξ i _ => exact path_mem ..
  | b η ξ i _ => exact path_mem ..
  | b' η ξ i h => exact layer_mem h
  | s η ξ h => exact layer_mem ⟨h, .inl rfl⟩
  | s' η ξ h => exact layer_mem ⟨h, .inr rfl⟩

theorem Edge.symm {t x : G} (h : Edge t x) : Edge t⁻¹ (t * x) := by
  cases h with
  | a ξ i =>
    obtain ⟨j, -, h1, h2⟩ := aLetter_step ξ i
    rw [← map_mul, ← map_inv, h1, h2]; exact .a ξ j
  | h ξ i hi =>
    obtain ⟨j, hj, -, h1, h2⟩ := hLetter_step ξ hi
    rw [← map_mul, ← map_inv, h1, h2]; exact .h ξ j hj
  | b η ξ i h => exact .b' η ξ i h
  | b' η ξ i h => simpa using Edge.b η ξ i h
  | s η ξ h => rw [← layer_step h, ← map_inv]; exact .s' η ξ h
  | s' η ξ h => rw [layer_step h]; simpa using Edge.s η ξ h

theorem Edge.mul_mem {t x : G} (h : Edge t x) : t * x ∈ T := h.symm.mem

/-- Case 2 of the proof of Proposition 3.2. -/
theorem path_to_layer (t : G) :
    {x | x ∈ pathSet ∧ t * x ∈ layerSet ∧ ¬ Edge t x}.Finite := by
  rcases eq_empty_or_nonempty {x | x ∈ pathSet ∧ t * x ∈ layerSet ∧ ¬ Edge t x} with h0 | h0
  · rw [h0]; exact finite_empty
  obtain ⟨_, ⟨ξ₀, i₀, rfl⟩, ⟨η, ζ₀, j₀, hn₀, h₀⟩, hE⟩ := h0
  have ht : t = b η * io (pw ζ₀ j₀ * (pw ξ₀ i₀)⁻¹) := by
    rw [map_mul, ← mul_assoc, ← h₀]; simp
  generalize hw : pw ζ₀ j₀ * (pw ξ₀ i₀)⁻¹ = w at ht
  have hw1 : w ≠ 1 := by
    rintro rfl
    obtain ⟨rfl, rfl⟩ := pw_inj (mul_inv_eq_one.mp hw)
    exact hE (by rw [ht]; simpa using Edge.b η ζ₀ j₀ hn₀)
  refine ((layer_quotient_finite η hw1).image fun p => io (pw p.1 p.2)).subset ?_
  rintro _ ⟨⟨ξ, i, rfl⟩, ⟨μ, ζ, j, hn, h⟩, -⟩
  rw [ht, mul_assoc, ← map_mul] at h
  obtain ⟨rfl, h2⟩ := b_mul_inj h
  exact ⟨(ξ, i), ⟨ζ, j, hn, h2.symm⟩, rfl⟩

/-- Case 1 of the proof of Proposition 3.2. -/
theorem path_to_path {t : G} (ht : t ≠ 1) :
    {x | x ∈ pathSet ∧ t * x ∈ pathSet ∧ ¬ Edge t x}.Finite := by
  by_cases h0 : t ∈ io.range
  · obtain ⟨w, rfl⟩ := h0
    have hw : w ≠ 1 := by rintro rfl; simp at ht
    obtain ⟨Φ, hΦ, h⟩ := quotient_finite hw
    refine (hΦ.image fun p => io (pw p.1 p.2)).subset ?_
    rintro _ ⟨⟨ξ, i, rfl⟩, ⟨ζ, j, h2⟩, hE⟩
    rw [← map_mul] at h2
    rcases h ζ j ξ i (io_injective h2).symm with h3 | ⟨-, -, rfl | ⟨h3, rfl⟩⟩
    · exact ⟨(ξ, i), h3, rfl⟩
    · exact absurd (Edge.a ξ i) hE
    · exact absurd (Edge.h ξ i h3) hE
  · convert finite_empty
    ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨⟨ξ, i, rfl⟩, ⟨ζ, j, h⟩, -⟩
    exact h0 ⟨pw ζ j * (pw ξ i)⁻¹, by rw [map_mul, ← h]; simp⟩

/-- Case 3 of the proof of Proposition 3.2. -/
theorem layer_to_path (t : G) :
    {x | x ∈ layerSet ∧ t * x ∈ pathSet ∧ ¬ Edge t x}.Finite := by
  refine ((path_to_layer t⁻¹).image fun x => t⁻¹ * x).subset ?_
  rintro x ⟨h1, h2, h3⟩
  exact ⟨t * x, ⟨h2, by simpa using h1, fun h => h3 (by simpa using h.symm)⟩, by simp⟩

/-- Case 4 of the proof of Proposition 3.2. -/
theorem layer_to_layer {t : G} (ht : t ≠ 1) :
    {x | x ∈ layerSet ∧ t * x ∈ layerSet ∧ ¬ Edge t x}.Finite := by
  have key : ∀ {η ξ i μ ζ j}, t * (b η * io (pw ξ i)) = b μ * io (pw ζ j) →
      t = b μ * io (pw ζ j * (pw ξ i)⁻¹) * (b η)⁻¹ := by
    intro η ξ i μ ζ j h
    rw [map_mul, ← mul_assoc, ← h]; simp [mul_assoc]
  rcases eq_empty_or_nonempty {x | x ∈ layerSet ∧ t * x ∈ layerSet ∧ ¬ Edge t x} with h0 | h0
  · rw [h0]; exact finite_empty
  obtain ⟨_, ⟨η, ξ₀, i₀, hn, rfl⟩, ⟨μ, ζ₀, j₀, hn', h₀⟩, hE⟩ := h0
  have ht₀ := key h₀
  by_cases hF : t ∈ io.range
  · -- here `t` is a letter `s k` or its inverse
    exfalso
    obtain ⟨rfl, hA⟩ := b_conj_mem (ht₀ ▸ hF)
    have h1 : ζ₀ = ξ₀ := by
      have := ex_p_of_mem_A hA ζ₀
      simp only [ex_mul, ex_inv, ex_p_pw, ite_true] at this
      by_contra h2
      simp [Ne.symm h2] at this
    subst h1
    have hij : i₀ ≠ j₀ := by
      rintro rfl
      exact ht (by rw [ht₀]; simp)
    obtain ⟨h1, h2⟩ := hn
    obtain ⟨-, h3⟩ := hn'
    rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl
    · exact hij rfl
    · rw [layer_step h1] at h₀
      rw [mul_right_cancel h₀] at hE
      exact hE (.s _ _ h1)
    · have h4 : t = io (fs (phi μ ζ₀))⁻¹ := by
        rw [layer_step h1, ← mul_assoc, mul_eq_right] at h₀
        rw [map_inv]; exact eq_inv_of_mul_eq_one_left h₀
      rw [h4] at hE
      exact hE (.s' _ _ h1)
    · exact hij rfl
  generalize pw ζ₀ j₀ * (pw ξ₀ i₀)⁻¹ = w at ht₀
  have key2 : ∀ {η' ξ i μ' ζ j}, t * (b η' * io (pw ξ i)) = b μ' * io (pw ζ j) →
      μ = μ' ∧ η = η' ∧ pw ζ j = w * pw ξ i := by
    intro η' ξ i μ' ζ j h
    obtain ⟨h1, h2, h3⟩ := b_conj_inj (ht₀ ▸ hF) (ht₀.symm.trans (key h))
    exact ⟨h1, h2, by rw [h3]; simp⟩
  by_cases hw : w = 1
  · subst hw
    have hne : η ≠ μ := by
      rintro rfl
      exact ht (by rw [ht₀]; simp)
    refine (((phi_close hne).image fun ξ => b η * io (pw ξ (2 * phi η ξ))).union
      ((phi_close hne).image fun ξ => b η * io (pw ξ (2 * phi η ξ + 2)))).subset ?_
    rintro _ ⟨⟨η', ξ, i, hn, rfl⟩, ⟨μ', ζ, j, hn', h⟩, -⟩
    obtain ⟨rfl, rfl, h1⟩ := key2 h
    obtain ⟨rfl, rfl⟩ := pw_inj (h1.trans (one_mul _))
    obtain ⟨h1, h2⟩ := hn
    obtain ⟨h3, h4⟩ := hn'
    have h5 : ζ ∈ {ξ | ξ < η ∧ ξ < μ ∧ phi η ξ ≤ phi μ ξ + 1 ∧ phi μ ξ ≤ phi η ξ + 1} :=
      ⟨h1, h3, by omega, by omega⟩
    rcases h2 with rfl | rfl
    · exact .inl ⟨ζ, h5, rfl⟩
    · exact .inr ⟨ζ, h5, rfl⟩
  · obtain ⟨Φ, hΦ, hq⟩ := quotient_finite hw
    refine (hΦ.image fun p => b η * io (pw p.1 p.2)).subset ?_
    rintro _ ⟨⟨η', ξ, i, hn, rfl⟩, ⟨μ', ζ, j, hn', h⟩, -⟩
    obtain ⟨rfl, rfl, h1⟩ := key2 h
    rcases hq ζ j ξ i h1 with h2 | ⟨-, h2, -⟩
    · exact ⟨(ξ, i), h2, rfl⟩
    · have h3 := hn.2
      have h4 := hn'.2
      omega

/-- The main part of Proposition 3.2: for `t ≠ 1`, all but finitely many `x ∈ T` with `t * x ∈ T`
are in the list. -/
theorem nonedge_finite {t : G} (ht : t ≠ 1) :
    {x | x ∈ T ∧ t * x ∈ T ∧ ¬ Edge t x}.Finite := by
  refine (((path_to_path ht).union (path_to_layer t)).union
    ((layer_to_path t).union (layer_to_layer ht))).subset ?_
  rintro x ⟨h1 | h1, h2 | h2, h3⟩
  · exact .inl (.inl ⟨h1, h2, h3⟩)
  · exact .inl (.inr ⟨h1, h2, h3⟩)
  · exact .inr (.inl ⟨h1, h2, h3⟩)
  · exact .inr (.inr ⟨h1, h2, h3⟩)

/-! ### Intersections -/

theorem edge_path {t : G} {ξ : Omega1} {i : ℕ} (h : Edge t (io (pw ξ i))) :
    t = io (aLetter ξ i) ∨ (0 < i ∧ t = io (hLetter i)) ∨ ∃ η, Near η ξ i ∧ t = b η := by
  generalize hx : io (pw ξ i) = x at h
  cases h with
  | a ζ j => obtain ⟨rfl, rfl⟩ := path_inj hx; exact .inl rfl
  | h ζ j hj => obtain ⟨rfl, rfl⟩ := path_inj hx; exact .inr (.inl ⟨hj, rfl⟩)
  | b η ζ j hn => obtain ⟨rfl, rfl⟩ := path_inj hx; exact .inr (.inr ⟨η, hn, rfl⟩)
  | b' η ζ j hn => exact (layer_ne_path _ _ _ _ _ hx.symm).elim
  | s η ζ hn => exact (layer_ne_path _ _ _ _ _ hx.symm).elim
  | s' η ζ hn => exact (layer_ne_path _ _ _ _ _ hx.symm).elim

theorem edge_layer {t : G} {η ξ : Omega1} {i : ℕ} (h : Edge t (b η * io (pw ξ i))) :
    t = (b η)⁻¹ ∨ (i = 2 * phi η ξ ∧ t = io (fs (phi η ξ))) ∨
      (i = 2 * phi η ξ + 2 ∧ t = io (fs (phi η ξ))⁻¹) := by
  generalize hx : b η * io (pw ξ i) = x at h
  cases h with
  | a ζ j => exact (layer_ne_path _ _ _ _ _ hx).elim
  | h ζ j hj => exact (layer_ne_path _ _ _ _ _ hx).elim
  | b η ζ j hn => exact (layer_ne_path _ _ _ _ _ hx).elim
  | b' μ ζ j hn => obtain ⟨rfl, rfl, rfl⟩ := layer_inj hx; exact .inl rfl
  | s μ ζ hn => obtain ⟨rfl, rfl, rfl⟩ := layer_inj hx; exact .inr (.inl ⟨rfl, rfl⟩)
  | s' μ ζ hn => obtain ⟨rfl, rfl, rfl⟩ := layer_inj hx; exact .inr (.inr ⟨rfl, rfl⟩)

theorem a_h_finite (t t' : G) :
    {p : Omega1 × ℕ | t = io (aLetter p.1 p.2) ∧ t' = io (hLetter p.2)}.Finite := by
  rcases eq_empty_or_nonempty
    {p : Omega1 × ℕ | t = io (aLetter p.1 p.2) ∧ t' = io (hLetter p.2)} with h0 | h0
  · rw [h0]; exact finite_empty
  obtain ⟨⟨ξ₀, i₀⟩, h1, h2⟩ := h0
  refine ((finite_singleton ξ₀).prod (finite_Iic (i₀ + 4))).subset ?_
  rintro ⟨ξ, i⟩ ⟨h3, h4⟩
  exact ⟨aLetter_inj (io_injective (h3.symm.trans h1)),
    hLetter_le (io_injective (h4.symm.trans h2))⟩

theorem a_b_finite (t t' : G) :
    {p : Omega1 × ℕ | t = io (aLetter p.1 p.2) ∧ ∃ η, Near η p.1 p.2 ∧ t' = b η}.Finite := by
  rcases eq_empty_or_nonempty
    {p : Omega1 × ℕ | t = io (aLetter p.1 p.2) ∧ ∃ η, Near η p.1 p.2 ∧ t' = b η} with h0 | h0
  · rw [h0]; exact finite_empty
  obtain ⟨⟨ξ₀, i₀⟩, rfl, η, -, rfl⟩ := h0
  refine (aLetter_finite η (aLetter ξ₀ i₀)).subset ?_
  rintro ⟨ξ, i⟩ ⟨h3, μ, ⟨h4, h5⟩, h6⟩
  obtain rfl := b_inj h6
  exact ⟨io_injective h3, h4, by simp only at h5 ⊢; omega⟩

theorem h_b_finite (t t' : G) :
    {p : Omega1 × ℕ | t = io (hLetter p.2) ∧ ∃ η, Near η p.1 p.2 ∧ t' = b η}.Finite := by
  rcases eq_empty_or_nonempty
    {p : Omega1 × ℕ | t = io (hLetter p.2) ∧ ∃ η, Near η p.1 p.2 ∧ t' = b η} with h0 | h0
  · rw [h0]; exact finite_empty
  obtain ⟨⟨ξ₀, i₀⟩, rfl, η, -, rfl⟩ := h0
  refine (hLetter_finite η (hLetter i₀)).subset ?_
  rintro ⟨ξ, i⟩ ⟨h3, μ, ⟨h4, h5⟩, h6⟩
  obtain rfl := b_inj h6
  exact ⟨io_injective h3, h4, by simp only at h5 ⊢; omega⟩

theorem b_b_finite {t t' : G} (h : t ≠ t') : {p : Omega1 × ℕ |
    (∃ η, Near η p.1 p.2 ∧ t = b η) ∧ ∃ η, Near η p.1 p.2 ∧ t' = b η}.Finite := by
  rcases eq_empty_or_nonempty {p : Omega1 × ℕ |
    (∃ η, Near η p.1 p.2 ∧ t = b η) ∧ ∃ η, Near η p.1 p.2 ∧ t' = b η} with h0 | h0
  · rw [h0]; exact finite_empty
  obtain ⟨-, ⟨η, -, rfl⟩, ⟨μ, -, rfl⟩⟩ := h0
  have hne : η ≠ μ := fun h' => h (by rw [h'])
  refine (((phi_close hne).image fun ξ => (ξ, 2 * phi η ξ)).union
    ((phi_close hne).image fun ξ => (ξ, 2 * phi η ξ + 2))).subset ?_
  rintro ⟨ξ, i⟩ ⟨⟨η', ⟨h1, h2⟩, h3⟩, ⟨μ', ⟨h4, h5⟩, h6⟩⟩
  obtain rfl := b_inj h3
  obtain rfl := b_inj h6
  simp only at h1 h2 h4 h5
  have h7 : ξ ∈ {ξ | ξ < η ∧ ξ < μ ∧ phi η ξ ≤ phi μ ξ + 1 ∧ phi μ ξ ≤ phi η ξ + 1} :=
    ⟨h1, h4, by omega, by omega⟩
  rcases h2 with rfl | rfl
  · exact .inl ⟨ξ, h7, rfl⟩
  · exact .inr ⟨ξ, h7, rfl⟩

theorem fs_inj {k l : ℕ} {t : G} (h : t = io (fs k) ∨ t = io (fs k)⁻¹)
    (h' : t = io (fs l) ∨ t = io (fs l)⁻¹) : k = l := by
  by_contra hne
  rcases h with rfl | rfl <;> rcases h' with h' | h' <;>
    · have := congrArg (ex (.s l)) (io_injective h')
      simp [hne] at this

theorem b_s_finite (t t' : G) : {x | ∃ η ξ i, Near η ξ i ∧ x = b η * io (pw ξ i) ∧ t = (b η)⁻¹ ∧
    (t' = io (fs (phi η ξ)) ∨ t' = io (fs (phi η ξ))⁻¹)}.Finite := by
  rcases eq_empty_or_nonempty {x | ∃ η ξ i, Near η ξ i ∧ x = b η * io (pw ξ i) ∧ t = (b η)⁻¹ ∧
    (t' = io (fs (phi η ξ)) ∨ t' = io (fs (phi η ξ))⁻¹)} with h0 | h0
  · rw [h0]; exact finite_empty
  obtain ⟨-, η, ξ₀, -, -, -, rfl, h1⟩ := h0
  refine (((phi_le_finite η (phi η ξ₀)).prod (finite_Iic (2 * phi η ξ₀ + 2))).image
    fun p => b η * io (pw p.1 p.2)).subset ?_
  rintro _ ⟨μ, ξ, i, ⟨h2, h3⟩, rfl, h4, h5⟩
  obtain rfl := b_inj (inv_injective h4)
  have h6 := fs_inj h1 h5
  exact ⟨(ξ, i), ⟨⟨h2, h6.ge⟩, by simp only [mem_Iic]; omega⟩, rfl⟩

/-- The sets in the list of Proposition 3.2 have finite pairwise intersections. -/
theorem edge_edge_finite {t t' : G} (h : t ≠ t') : {x | Edge t x ∧ Edge t' x}.Finite := by
  refine ((((((a_h_finite t t').union (a_h_finite t' t)).union
    ((a_b_finite t t').union (a_b_finite t' t))).union
    (((h_b_finite t t').union (h_b_finite t' t)).union (b_b_finite h))).image
      fun p => io (pw p.1 p.2)).union
    ((b_s_finite t t').union (b_s_finite t' t))).subset ?_
  rintro x ⟨h1, h2⟩
  rcases h1.mem with ⟨ξ, i, rfl⟩ | ⟨η, ξ, i, hn, rfl⟩
  · refine .inl ⟨(ξ, i), ?_, rfl⟩
    rcases edge_path h1 with h1 | ⟨-, h1⟩ | h1 <;> rcases edge_path h2 with h2 | ⟨-, h2⟩ | h2
    · exact absurd (h1.trans h2.symm) h
    · exact .inl (.inl (.inl ⟨h1, h2⟩))
    · exact .inl (.inr (.inl ⟨h1, h2⟩))
    · exact .inl (.inl (.inr ⟨h2, h1⟩))
    · exact absurd (h1.trans h2.symm) h
    · exact .inr (.inl (.inl ⟨h1, h2⟩))
    · exact .inl (.inr (.inr ⟨h2, h1⟩))
    · exact .inr (.inl (.inr ⟨h2, h1⟩))
    · exact .inr (.inr ⟨h1, h2⟩)
  · right
    rcases edge_layer h1 with h1 | ⟨hi, h1⟩ | ⟨hi, h1⟩ <;>
      rcases edge_layer h2 with h2 | ⟨hi', h2⟩ | ⟨hi', h2⟩
    · exact absurd (h1.trans h2.symm) h
    · exact .inl ⟨η, ξ, i, hn, rfl, h1, .inl h2⟩
    · exact .inl ⟨η, ξ, i, hn, rfl, h1, .inr h2⟩
    · exact .inr ⟨η, ξ, i, hn, rfl, h2, .inl h1⟩
    · exact absurd (h1.trans h2.symm) h
    · omega
    · exact .inr ⟨η, ξ, i, hn, rfl, h2, .inr h1⟩
    · omega
    · exact absurd (h1.trans h2.symm) h

/-! ### Proposition 3.2 as stated -/

/-- The set `E_t = {x ∈ T : t * x ∈ T}`. -/
def E (t : G) : Set G := {x | x ∈ T ∧ t * x ∈ T}

/-- Equality of two sets up to finitely many points. -/
def AlmostEq (X Y : Set G) : Prop := (symmDiff X Y).Finite

theorem E_almostEq {t : G} (ht : t ≠ 1) {Y : Set G} (h : ∀ x, Edge t x ↔ x ∈ Y) :
    AlmostEq (E t) Y := by
  refine (nonedge_finite ht).subset ?_
  rintro x (⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2⟩)
  · exact ⟨h1, h2, fun h4 => h3 ((h x).mp h4)⟩
  · have := (h x).mpr h1
    exact absurd ⟨this.mem, this.mul_mem⟩ h2

theorem b_notMem (η : Omega1) : b η ∉ io.range := by simpa using b_mul_notMem η 1

theorem b_inv_notMem (η : Omega1) : (b η)⁻¹ ∉ io.range := by
  rw [inv_mem_iff]; exact b_notMem η

theorem b_ne_b_inv (η μ : Omega1) : b η ≠ (b μ)⁻¹ := by
  intro h
  obtain ⟨g, ⟨-, hg⟩, -⟩ := G_universal (1 : F →* Multiplicative ℤ)
    (fun _ => Multiplicative.ofAdd 1) (by simp)
  have h1 := congrArg g h
  rw [map_inv, hg, hg] at h1
  exact absurd (congrArg Multiplicative.toAdd h1) (by decide)

theorem of_ne_of_inv (g g' : Gen) : (FreeGroup.of g : F) ≠ (FreeGroup.of g')⁻¹ := by
  classical
  intro h
  have := congrArg (ex g) h
  simp only [ex_inv, ex_of] at this
  split_ifs at this <;> simp at this

theorem of_ne_one (g : Gen) : (FreeGroup.of g : F) ≠ 1 := FreeGroup.of_ne_one g

/-- The pairs of the list with `t` in the free group. -/
theorem edge_io_iff {w : F} {x : G} : Edge (io w) x ↔
    (∃ ξ i, w = aLetter ξ i ∧ x = io (pw ξ i)) ∨
    (∃ ξ i, 0 < i ∧ w = hLetter i ∧ x = io (pw ξ i)) ∨
    (∃ η ξ, ξ < η ∧ w = fs (phi η ξ) ∧ x = b η * io (pw ξ (2 * phi η ξ))) ∨
    (∃ η ξ, ξ < η ∧ w = (fs (phi η ξ))⁻¹ ∧ x = b η * io (pw ξ (2 * phi η ξ + 2))) := by
  constructor
  · intro h
    rcases h.mem with ⟨ξ, i, rfl⟩ | ⟨η, ξ, i, hn, rfl⟩
    · rcases edge_path h with h1 | ⟨hi, h1⟩ | ⟨η, -, h1⟩
      · exact .inl ⟨ξ, i, io_injective h1, rfl⟩
      · exact .inr (.inl ⟨ξ, i, hi, io_injective h1, rfl⟩)
      · exact absurd ⟨w, h1⟩ (b_notMem η)
    · rcases edge_layer h with h1 | ⟨rfl, h1⟩ | ⟨rfl, h1⟩
      · exact absurd ⟨w, h1⟩ (b_inv_notMem η)
      · exact .inr (.inr (.inl ⟨η, ξ, hn.1, io_injective h1, rfl⟩))
      · exact .inr (.inr (.inr ⟨η, ξ, hn.1, io_injective h1, rfl⟩))
  · rintro (⟨ξ, i, rfl, rfl⟩ | ⟨ξ, i, hi, rfl, rfl⟩ | ⟨η, ξ, h, rfl, rfl⟩ | ⟨η, ξ, h, rfl, rfl⟩)
    · exact .a ξ i
    · exact .h ξ i hi
    · exact .s η ξ h
    · exact .s' η ξ h

theorem of_eq_aLetter {g : Gen} {ξ : Omega1} {i : ℕ} :
    FreeGroup.of g = aLetter ξ i ↔ g = .a ξ ∧ Even i := by
  unfold aLetter
  split_ifs with h
  · simp [h, FreeGroup.of_injective.eq_iff]
  · simp [h, of_ne_of_inv]

theorem of_inv_eq_aLetter {g : Gen} {ξ : Omega1} {i : ℕ} :
    (FreeGroup.of g)⁻¹ = aLetter ξ i ↔ g = .a ξ ∧ ¬ Even i := by
  unfold aLetter
  split_ifs with h
  · simp [h, (of_ne_of_inv _ _).symm]
  · simp [h, FreeGroup.of_injective.eq_iff]

theorem of_eq_hLetter {g : Gen} {i : ℕ} :
    FreeGroup.of g = hLetter i ↔ g = .h (i / 2) ∧ ¬ Even i := by
  unfold hLetter
  split_ifs with h
  · simp [h, of_ne_of_inv]
  · simp [h, FreeGroup.of_injective.eq_iff]

theorem of_inv_eq_hLetter {g : Gen} {i : ℕ} :
    (FreeGroup.of g)⁻¹ = hLetter i ↔ g = .h (i / 2 - 1) ∧ Even i := by
  unfold hLetter
  split_ifs with h
  · simp [h, FreeGroup.of_injective.eq_iff]
  · simp [h, (of_ne_of_inv _ _).symm]

theorem io_of_ne_one (g : Gen) : io (FreeGroup.of g) ≠ 1 := fun h =>
  of_ne_one g (io_injective (h.trans (map_one io).symm))

theorem io_of_inv_ne_one (g : Gen) : io (FreeGroup.of g)⁻¹ ≠ 1 := fun h =>
  io_of_ne_one g (by simpa using h)

theorem b_ne_one (η : Omega1) : b η ≠ 1 := fun h => b_notMem η (h ▸ one_mem _)

/-- **Proposition 3.2** for `a ξ`. -/
theorem prop_3_2_a (ξ : Omega1) :
    AlmostEq (E (io (fa ξ))) {x | ∃ k, x = io (pw ξ (2 * k))} := by
  refine E_almostEq (io_of_ne_one _) fun x => ?_
  simp only [edge_io_iff, of_eq_aLetter, of_eq_hLetter, FreeGroup.of_injective.eq_iff,
    of_ne_of_inv, Gen.a.injEq, reduceCtorEq, false_and, and_false, exists_false, or_false,
    mem_ofPred_eq]
  constructor
  · rintro ⟨ζ, i, ⟨rfl, k, rfl⟩, rfl⟩
    exact ⟨k, by rw [two_mul]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨ξ, 2 * k, ⟨rfl, by simp⟩, rfl⟩

/-- **Proposition 3.2** for the inverse of `a ξ`. -/
theorem prop_3_2_a_inv (ξ : Omega1) :
    AlmostEq (E (io (fa ξ))⁻¹) {x | ∃ k, x = io (pw ξ (2 * k + 1))} := by
  rw [← map_inv]
  refine E_almostEq (io_of_inv_ne_one _) fun x => ?_
  simp only [edge_io_iff, of_inv_eq_aLetter, of_inv_eq_hLetter, inv_inj,
    FreeGroup.of_injective.eq_iff, (of_ne_of_inv _ _).symm, Gen.a.injEq, reduceCtorEq, false_and,
    and_false, exists_false, or_false, mem_ofPred_eq]
  constructor
  · rintro ⟨ζ, i, ⟨rfl, hi⟩, rfl⟩
    obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hi
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨ξ, 2 * k + 1, ⟨rfl, by simp⟩, rfl⟩

/-- **Proposition 3.2** for `h k`. -/
theorem prop_3_2_h (k : ℕ) :
    AlmostEq (E (io (fh k))) {x | ∃ ξ, x = io (pw ξ (2 * k + 1))} := by
  refine E_almostEq (io_of_ne_one _) fun x => ?_
  simp only [edge_io_iff, of_eq_aLetter, of_eq_hLetter, FreeGroup.of_injective.eq_iff,
    of_ne_of_inv, Gen.h.injEq, reduceCtorEq, false_and, and_false, exists_false, or_false,
    false_or, mem_ofPred_eq]
  constructor
  · rintro ⟨ξ, i, hi, ⟨rfl, h⟩, rfl⟩
    exact ⟨ξ, by rw [Nat.two_mul_div_two_add_one_of_odd (Nat.not_even_iff_odd.mp h)]⟩
  · rintro ⟨ξ, rfl⟩
    exact ⟨ξ, 2 * k + 1, by omega, ⟨by omega, by simp⟩, rfl⟩

/-- **Proposition 3.2** for the inverse of `h k`. -/
theorem prop_3_2_h_inv (k : ℕ) :
    AlmostEq (E (io (fh k))⁻¹) {x | ∃ ξ, x = io (pw ξ (2 * k + 2))} := by
  rw [← map_inv]
  refine E_almostEq (io_of_inv_ne_one _) fun x => ?_
  simp only [edge_io_iff, of_inv_eq_aLetter, of_inv_eq_hLetter, inv_inj,
    FreeGroup.of_injective.eq_iff, (of_ne_of_inv _ _).symm, Gen.h.injEq, reduceCtorEq, false_and,
    and_false, exists_false, or_false, false_or, mem_ofPred_eq]
  constructor
  · rintro ⟨ξ, i, hi, ⟨rfl, m, rfl⟩, rfl⟩
    exact ⟨ξ, by rw [show 2 * ((m + m) / 2 - 1) + 2 = m + m by omega]⟩
  · rintro ⟨ξ, rfl⟩
    exact ⟨ξ, 2 * k + 2, by omega, ⟨by omega, k + 1, by ring⟩, rfl⟩

/-- **Proposition 3.2** for `s k`. -/
theorem prop_3_2_s (k : ℕ) : AlmostEq (E (io (fs k)))
    {x | ∃ η ξ, ξ < η ∧ phi η ξ = k ∧ x = b η * io (pw ξ (2 * phi η ξ))} := by
  refine E_almostEq (io_of_ne_one _) fun x => ?_
  simp only [edge_io_iff, of_eq_aLetter, of_eq_hLetter, FreeGroup.of_injective.eq_iff,
    of_ne_of_inv, Gen.s.injEq, reduceCtorEq, false_and, and_false, exists_false, or_false,
    false_or, mem_ofPred_eq, eq_comm (a := k)]

/-- **Proposition 3.2** for the inverse of `s k`. -/
theorem prop_3_2_s_inv (k : ℕ) : AlmostEq (E (io (fs k))⁻¹)
    {x | ∃ η ξ, ξ < η ∧ phi η ξ = k ∧ x = b η * io (pw ξ (2 * phi η ξ + 2))} := by
  rw [← map_inv]
  refine E_almostEq (io_of_inv_ne_one _) fun x => ?_
  simp only [edge_io_iff, of_inv_eq_aLetter, of_inv_eq_hLetter, inv_inj,
    FreeGroup.of_injective.eq_iff, (of_ne_of_inv _ _).symm, Gen.s.injEq, reduceCtorEq, false_and,
    and_false, exists_false, false_or, mem_ofPred_eq, eq_comm (a := k)]

/-- **Proposition 3.2** for `b η`. -/
theorem prop_3_2_b (η : Omega1) : AlmostEq (E (b η))
    {x | ∃ ξ < η, x = io (pw ξ (2 * phi η ξ)) ∨ x = io (pw ξ (2 * phi η ξ + 2))} := by
  refine E_almostEq (b_ne_one η) fun x => ⟨fun h => ?_, ?_⟩
  · rcases h.mem with ⟨ξ, i, rfl⟩ | ⟨μ, ξ, i, hn, rfl⟩
    · rcases edge_path h with h1 | ⟨-, h1⟩ | ⟨μ, ⟨h1, h2⟩, h3⟩
      · exact absurd ⟨_, h1.symm⟩ (b_notMem η)
      · exact absurd ⟨_, h1.symm⟩ (b_notMem η)
      · obtain rfl := b_inj h3
        exact ⟨ξ, h1, h2.imp (by rintro rfl; rfl) (by rintro rfl; rfl)⟩
    · rcases edge_layer h with h1 | ⟨-, h1⟩ | ⟨-, h1⟩
      · exact absurd h1 (b_ne_b_inv _ _)
      · exact absurd ⟨_, h1.symm⟩ (b_notMem η)
      · exact absurd ⟨_, h1.symm⟩ (b_notMem η)
  · rintro ⟨ξ, h, rfl | rfl⟩
    · exact .b η ξ _ ⟨h, .inl rfl⟩
    · exact .b η ξ _ ⟨h, .inr rfl⟩

/-- **Proposition 3.2** for the inverse of `b η`. -/
theorem prop_3_2_b_inv (η : Omega1) : AlmostEq (E (b η)⁻¹)
    {x | ∃ ξ < η, x = b η * io (pw ξ (2 * phi η ξ)) ∨
      x = b η * io (pw ξ (2 * phi η ξ + 2))} := by
  refine E_almostEq (inv_ne_one.mpr (b_ne_one η)) fun x => ⟨fun h => ?_, ?_⟩
  · rcases h.mem with ⟨ξ, i, rfl⟩ | ⟨μ, ξ, i, ⟨hn, h2⟩, rfl⟩
    · rcases edge_path h with h1 | ⟨-, h1⟩ | ⟨μ, -, h3⟩
      · exact absurd ⟨_, h1.symm⟩ (b_inv_notMem η)
      · exact absurd ⟨_, h1.symm⟩ (b_inv_notMem η)
      · exact absurd h3.symm (b_ne_b_inv _ _)
    · rcases edge_layer h with h1 | ⟨-, h1⟩ | ⟨-, h1⟩
      · obtain rfl := b_inj (inv_injective h1)
        exact ⟨ξ, hn, h2.imp (by rintro rfl; rfl) (by rintro rfl; rfl)⟩
      · exact absurd ⟨_, h1.symm⟩ (b_inv_notMem η)
      · exact absurd ⟨_, h1.symm⟩ (b_inv_notMem η)
  · rintro ⟨ξ, h, rfl | rfl⟩
    · exact .b' η ξ _ ⟨h, .inl rfl⟩
    · exact .b' η ξ _ ⟨h, .inr rfl⟩

/-- **Proposition 3.2**, first part: `E_t` is finite unless `t = 1` or `t` is one of the letters
`a ξ`, `h k`, `s k`, `b η` or an inverse of such a letter. -/
theorem prop_3_2_finite {t : G} (ht : t ≠ 1)
    (ha : ∀ ξ, t ≠ io (fa ξ) ∧ t ≠ (io (fa ξ))⁻¹) (hh : ∀ k, t ≠ io (fh k) ∧ t ≠ (io (fh k))⁻¹)
    (hs : ∀ k, t ≠ io (fs k) ∧ t ≠ (io (fs k))⁻¹) (hb : ∀ η, t ≠ b η ∧ t ≠ (b η)⁻¹) :
    (E t).Finite := by
  refine (nonedge_finite ht).subset ?_
  rintro x ⟨h1, h2⟩
  refine ⟨h1, h2, fun h => ?_⟩
  cases h with
  | a ξ i =>
    by_cases hi : Even i
    · exact (ha ξ).1 (by simp [aLetter, hi])
    · exact (ha ξ).2 (by simp [aLetter, hi])
  | h ξ i _ =>
    by_cases hi : Even i
    · exact (hh (i / 2 - 1)).2 (by simp [hLetter, hi])
    · exact (hh (i / 2)).1 (by simp [hLetter, hi])
  | b η ξ i _ => exact (hb η).1 rfl
  | b' η ξ i _ => exact (hb η).2 rfl
  | s η ξ _ => exact (hs _).1 rfl
  | s' η ξ _ => exact (hs _).2 (map_inv ..)

end ThinSubsetsAlephOne

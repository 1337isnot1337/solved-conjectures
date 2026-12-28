import Conjectures.FullStarMatching.Direction

/-!
# Affine families of extremal systems

Every large extremal value is attained by a member of an affine family of blow-ups of one template,
starting at a bounded size. The step of the family is `q g` with `g ≤ s ^ (1 + s (q - 1))`.
-/

namespace FullStarMatching

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

/-- The quadratic and linear terms of (1). -/
noncomputable def mainTerm (s q : ℕ) (m : ℝ) : ℝ := s * (lam q * m ^ 2 / 2) + rho s q * m

/-- The remaining term. -/
noncomputable def rest (s q m : ℕ) : ℝ := E s q m - mainTerm s q m

/-! ### Explicit bounds -/

/-- Bound for the deviations of the part sizes. -/
def devB (s q : ℕ) : ℕ := 6 * s ^ 3 * q ^ 2

/-- Noncenters with at least this many copies are frequent. -/
def freqB (s q : ℕ) : ℕ := denBound s q + s * devB s q + 1

/-- Bound for the number of vertices which are not copies of frequent noncenters. -/
def restB (s q : ℕ) : ℕ := 32 * s ^ 5 * q ^ 4 + 4 * (s * q) ^ 2 * freqB s q

/-- Bound for the loss in the linear program. -/
def lossB (s q : ℕ) : ℕ := s ^ 2 * (q * devB s q) + 2 * s ^ 3 * q ^ 3 + restB s q * s ^ 2 +
  s * q * (2 * devB s q + restB s q)

/-- Above this size a uniform family can be removed. -/
def peelB (s q : ℕ) : ℕ := lossB s q * (q * denBound s q * s ^ (s * q))

/-- The threshold for the affine families. -/
def threshold (s q : ℕ) : ℕ :=
  400 * s ^ 3 * q ^ 4 + peelB s q + q * (denBound s q + 1) * denBound s q ^ 2

/-- An affine family of blow-ups of a template on at most `36 s ^ 5 q ^ 4` noncenters, starting at
size `m₀` with step `q g`, whose values are the main term plus `γ`. -/
def IsRay (s q m₀ g : ℕ) (γ : ℝ) : Prop :=
  ∃ (l : ℕ) (S : Sys (Fin s) (Fin l)) (x y : Fin l → ℕ), l ≤ 36 * s ^ 5 * q ^ 4 ∧ S.Free q ∧
    ∑ i, x i = m₀ ∧ ∑ i, y i = q * g ∧
    ∀ t : ℕ, ((S.blow fun i => x i + t * y i).val : ℝ) =
      mainTerm s q ((m₀ + t * (q * g) : ℕ) : ℝ) + γ

variable {s q : ℕ}

theorem IsRay.le {m₀ g : ℕ} {γ : ℝ} (hq : 1 ≤ q) (h : IsRay s q m₀ g γ) (t : ℕ) :
    γ ≤ rest s q (m₀ + t * (q * g)) := by
  obtain ⟨l, S, x, y, -, hS, hx, hy, hv⟩ := h
  have h1 := (S.blow fun i => x i + t * y i).val_le_E' (m := m₀ + t * (q * g)) hq
    (Sys.free_blow hq hS _) (Fintype.card_fin s) (by
      simp [sum_add_distrib, ← mul_sum, hx, hy])
  have h2 : (((S.blow fun i => x i + t * y i).val : ℕ) : ℝ) ≤ E s q (m₀ + t * (q * g)) := by
    exact_mod_cast h1
  rw [hv] at h2
  rw [rest]; linarith

section Restrict

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Unused noncenters may be dropped from a template. -/
theorem val_blow_pull (S : Sys (Fin s) ι) (e : κ → ι) (he : Function.Injective e) (x : ι → ℕ)
    (hx : ∀ i, i ∉ Set.range e → x i = 0) :
    ((S.pull e).blow fun k => x (e k)).val = (S.blow x).val := by
  have h1 : ∀ a, ne (((S.pull e).blow fun k => x (e k)).G a) = ne ((S.blow x).G a) := by
    intro a
    have k1 := two_mul_ne_blow ((S.pull e).G a) fun k => x (e k)
    have k2 := two_mul_ne_blow (S.G a) x
    have k3 : ∑ i, ∑ j, x (e i) * x (e j) * (if ((S.pull e).G a).Adj i j then 1 else 0) =
        ∑ i, ∑ j, x i * x j * if (S.G a).Adj i j then 1 else 0 := by
      refine Fintype.sum_of_injective e he _ _ (fun i hi => ?_) fun i => ?_
      · exact sum_eq_zero fun j _ => by rw [hx i hi]; ring
      · refine Fintype.sum_of_injective e he _ _ (fun j hj => ?_) fun j => ?_
        · rw [hx j hj]; ring
        · have : ((S.pull e).G a).Adj i j ↔ (S.G a).Adj (e i) (e j) := Iff.rfl
          simp only [this]
    rw [k3] at k1
    have := k1.trans k2.symm
    exact Nat.eq_of_mul_eq_mul_left two_pos this
  have h2 : ∑ y, ne (((S.pull e).blow fun k => x (e k)).D y) = ∑ y, ne ((S.blow x).D y) := by
    rw [Fintype.sum_sigma, Fintype.sum_sigma]
    refine Fintype.sum_of_injective e he _ _ (fun i hi => ?_) fun i => rfl
    have : IsEmpty (Fin (x i)) := by rw [hx i hi]; infer_instance
    exact sum_of_isEmpty _
  rw [Sys.val, Sys.val, sum_congr rfl fun a _ => h1 a, h2]
  rfl

end Restrict

theorem mem_used {ι : Type*} [Fintype ι] (Mk : Finset ι) (x : ι → ℕ) (i : ι) :
    i ∈ used Mk x ↔ i ∉ Mk ∧ x i ≠ 0 := by simp [used]

section Peel

variable {ι : Type*} [Fintype ι] {S : Sys (Fin s) ι} {c : Fin s → ι → Fin q} {Mk Z : Finset ι}

/-- Multiplicities with the same error terms. -/
structure Rel (S : Sys (Fin s) ι) (c : Fin s → ι → Fin q) (Mk Z : Finset ι) (x x' : ι → ℕ) :
    Prop where
  one : ∀ i ∈ Mk, x' i = 1
  zero : ∀ i, i ∉ Z → x' i = 0
  dev : ∀ a j, mg c x' a j - mass x' / q = mg c x a j - mass x / q
  dbl : S.wd x' - rho s q * mass x' = S.wd x - rho s q * mass x

/-- A uniform optimal family with `g` copies in every part. -/
structure Dir (S : Sys (Fin s) ι) (c : Fin s → ι → Fin q) (Mk Z : Finset ι) (g : ℕ)
    (y : ι → ℕ) : Prop where
  pos : 1 ≤ g
  le : g ≤ denBound s q
  one : ∀ i ∈ Mk, y i = 0
  zero : ∀ i, i ∉ Z → y i = 0
  mg : ∀ a j, mg c y a j = g
  dbl : S.wd y = rho s q * (q * g)

theorem Dir.mass (hs : 1 ≤ s) {g : ℕ} {y : ι → ℕ} (h : Dir S c Mk Z g y) :
    FullStarMatching.mass y = q * g := by
  rw [← sum_mg c y ⟨0, hs⟩]; simp [h.mg]

theorem Dir.sum (hs : 1 ≤ s) {g : ℕ} {y : ι → ℕ} (h : Dir S c Mk Z g y) : ∑ i, y i = q * g := by
  have := h.mass hs; rw [mass_cast] at this; exact_mod_cast this

theorem Rel.add (hs : 1 ≤ s) (hq : 1 ≤ q) {x x' : ι → ℕ} (h : Rel S c Mk Z x x') {g : ℕ}
    {y : ι → ℕ} (hy : Dir S c Mk Z g y) (t : ℕ) : Rel S c Mk Z x fun i => x' i + t * y i := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  refine ⟨fun i hi => by simp [h.one i hi, hy.one i hi], fun i hi => by
    simp [h.zero i hi, hy.zero i hi], fun a j => ?_, ?_⟩
  · rw [mg_add_mul, mass_add_mul, hy.mg, hy.mass hs, ← h.dev a j]; field_simp; ring
  · rw [S.wd_add_mul, mass_add_mul, hy.dbl, hy.mass hs, ← h.dbl]; ring

/-- All members of an affine family have the same error term. -/
theorem Rel.val (hq : 1 ≤ q) (F : Frame S q c Mk) {x x' : ι → ℕ} (hx : ∀ i ∈ Mk, x i = 1)
    (h : Rel S c Mk Z x x') : ((S.blow x').val : ℝ) - mainTerm s q (mass x') =
      (S.blow x).val - mainTerm s q (mass x) := by
  rw [F.val_blow hq x hx, F.val_blow hq x' h.one]
  simp only [h.dev, mainTerm]
  linarith [h.dbl]

/-- The conditions which allow a uniform family to be removed. -/
structure Near (S : Sys (Fin s) ι) (c : Fin s → ι → Fin q) (Mk : Finset ι) (x : ι → ℕ) : Prop where
  one : ∀ i ∈ Mk, x i = 1
  card : (Mk.card : ℝ) ≤ 32 * s ^ 5 * q ^ 4
  few : (used Mk x).card ≤ 4 * (s * q) ^ 2
  dev : ∀ a j, |mg c x a j - mass x / q| ≤ devB s q
  dbl : rho s q * mass x - 2 * s ^ 3 * q ^ 3 ≤ S.wd x

theorem rho_le_sq (hs : 1 ≤ s) (hq : 2 ≤ q) : rho s q ≤ s ^ 2 := by
  have h1 := rho_le_pairs hs hq
  have h2 := lam_le_one q
  rw [Nat.cast_choose_two] at h1
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h4 : (0 : ℝ) ≤ s * (s - 1) / 2 := by nlinarith
  nlinarith

theorem Near.exists_dir (hs : 1 ≤ s) (hq : 2 ≤ q) (F : Frame S q c Mk) {x : ι → ℕ}
    (hx : Near S c Mk x) (hZ : ∀ i, i ∉ Z → x i = 0) (hm : peelB s q < ∑ i, x i) :
    ∃ g y, Dir S c Mk Z g y ∧ (∀ i, y i ≤ x i) ∧ ∀ i, y i ≠ 0 → (S.D i).CliqueFree q := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hρ := rho_le_sq hs hq
  have hloss : lossBound s q (devB s q) (2 * s ^ 3 * q ^ 3) (restB s q) ≤ lossB s q := by
    rw [lossBound, lossB]; push_cast
    have : rho s q * (q * devB s q) ≤ s ^ 2 * (q * devB s q) := by gcongr
    linarith
  obtain ⟨y, g, h1, h2, h3, h4, h5, h6, h10⟩ := F.exists_direction hs hq x hx.one
    (Δ := devB s q) (c₁ := 2 * s ^ 3 * q ^ 3) (σ := restB s q) (Nat.cast_nonneg _) (by positivity)
    hx.dev hx.dbl (K := freqB s q) (by unfold freqB; omega) (by
      have h0 := Nat.cast_nonneg (α := ℝ) (denBound s q)
      unfold freqB; push_cast; linarith) (by
      have h7 : ((used Mk x).card : ℝ) ≤ 4 * (s * q) ^ 2 := by exact_mod_cast hx.few
      have h8 := mul_le_mul_of_nonneg_right h7 (Nat.cast_nonneg (α := ℝ) (freqB s q))
      have h9 := hx.card
      rw [restB]; push_cast; linarith) (by
      have h7 : ((peelB s q : ℕ) : ℝ) < mass x := by rw [mass_cast]; exact_mod_cast hm
      refine lt_of_le_of_lt ?_ h7
      rw [peelB]; push_cast
      gcongr)
  exact ⟨g, y, ⟨h1, h2, h4, fun i hi => by have := h3 i; rw [hZ i hi] at this; omega, h5, h6⟩, h3,
    h10⟩

/-- Removing uniform families until the size is bounded. -/
theorem Near.peel (hs : 1 ≤ s) (hq : 2 ≤ q) (F : Frame S q c Mk) {x : ι → ℕ}
    (hx : Near S c Mk x) (hZ : ∀ i, i ∉ Z → x i = 0) :
    ∃ (r : ι → ℕ) (n : ℕ → ℕ), Rel S c Mk Z x r ∧ ∑ i, r i ≤ peelB s q ∧
      (∀ g, n g ≠ 0 → ∃ y, Dir S c Mk Z g y) ∧
      ∑ i, x i = ∑ i, r i + q * ∑ g ∈ range (denBound s q + 1), n g * g := by
  induction hn : ∑ i, x i using Nat.strong_induction_on generalizing x with
  | _ N ih =>
  subst hn
  by_cases hm : ∑ i, x i ≤ peelB s q
  · exact ⟨x, fun _ => 0, ⟨hx.one, hZ, fun _ _ => rfl, rfl⟩, hm, fun g h => absurd rfl h, by simp⟩
  obtain ⟨g, y, hy, hyx, -⟩ := hx.exists_dir hs hq F hZ (not_le.1 hm)
  let x1 : ι → ℕ := fun i => x i - y i
  have hx1 : (fun i => x1 i + 1 * y i) = x := by
    funext i; have := hyx i; simp only [x1]; omega
  have hsum : ∑ i, x i = ∑ i, x1 i + q * g := by
    rw [← hy.sum hs, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have := hyx i; simp only [x1]; omega
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hmg : ∀ a j, mg c x a j = mg c x1 a j + g := by
    intro a j
    have := mg_add_mul c x1 y 1 a j
    rw [hx1, hy.mg] at this; push_cast at this; linarith
  have hmass : mass x = mass x1 + q * g := by
    have := mass_add_mul x1 y 1
    rw [hx1, hy.mass hs] at this; push_cast at this; linarith
  have hwd : S.wd x = S.wd x1 + rho s q * (q * g) := by
    have := S.wd_add_mul x1 y 1
    rw [hx1, hy.dbl] at this; push_cast at this; linarith
  have hdev : ∀ a j, mg c x a j - mass x / q = mg c x1 a j - mass x1 / q := by
    intro a j; rw [hmg, hmass]; field_simp; ring
  have hN : Near S c Mk x1 := by
    refine ⟨fun i hi => by simp only [x1]; rw [hx.one i hi, hy.one i hi], hx.card, ?_, ?_, ?_⟩
    · refine le_trans (card_le_card fun i hi => ?_) hx.few
      obtain ⟨-, h1, h2⟩ := mem_filter.1 hi
      exact mem_filter.2 ⟨mem_univ _, h1, fun h0 => h2 (by simp [x1, h0])⟩
    · intro a j; rw [← hdev]; exact hx.dev a j
    · have := hx.dbl; rw [hwd, hmass] at this; linarith
  have hZ1 : ∀ i, i ∉ Z → x1 i = 0 := fun i hi => by simp [x1, hZ i hi]
  have hg0 : 0 < q * g := Nat.mul_pos (by omega) hy.pos
  obtain ⟨r, n, h1, h2, h3, h4⟩ := ih _ (by omega) hN hZ1 rfl
  refine ⟨r, fun h => n h + if h = g then 1 else 0, ⟨h1.one, h1.zero, fun a j => ?_, ?_⟩, h2, ?_, ?_⟩
  · rw [h1.dev, hdev]
  · rw [h1.dbl, hwd, hmass]; ring
  · intro h hh
    by_cases hg : h = g
    · exact ⟨y, hg ▸ hy⟩
    · exact h3 h (by simpa [hg] using hh)
  · rw [hsum, h4]
    have : g ∈ range (denBound s q + 1) := mem_range.2 (by have := hy.le; omega)
    simp only [add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', this, ite_true]
    ring

/-- Adding bounded numbers of copies of several uniform families. -/
theorem Rel.add_many (hs : 1 ≤ s) (hq : 1 ≤ q) {x r : ι → ℕ} (h : Rel S c Mk Z x r) (n : ℕ → ℕ)
    (hn : ∀ g, n g ≠ 0 → ∃ y, Dir S c Mk Z g y) (H : Finset ℕ) :
    ∃ x', Rel S c Mk Z x x' ∧ ∑ i, x' i = ∑ i, r i + q * ∑ g ∈ H, n g * g := by
  induction H using Finset.induction_on with
  | empty => exact ⟨r, h, by simp⟩
  | insert g H hg ih =>
    obtain ⟨x', h1, h2⟩ := ih
    by_cases h0 : n g = 0
    · exact ⟨x', h1, by rw [h2, sum_insert hg, h0]; ring⟩
    · obtain ⟨y, hy⟩ := hn g h0
      refine ⟨_, h1.add hs hq hy (n g), ?_⟩
      rw [sum_add_distrib, ← mul_sum, hy.sum hs, h2, sum_insert hg]; ring

/-- Peeling and exchanging leave one unbounded uniform family. -/
theorem Near.exists_affine (hs : 1 ≤ s) (hq : 2 ≤ q) (F : Frame S q c Mk) {x : ι → ℕ}
    (hx : Near S c Mk x) (hZ : ∀ i, i ∉ Z → x i = 0) (hm : peelB s q < ∑ i, x i) :
    ∃ (x0 y : ι → ℕ) (g t : ℕ), Rel S c Mk Z x x0 ∧ Dir S c Mk Z g y ∧
      ∑ i, x0 i ≤ peelB s q + q * (denBound s q + 1) * denBound s q ^ 2 ∧
      ∑ i, x i = ∑ i, x0 i + t * (q * g) := by
  obtain ⟨r, n, h1, h2, h3, h4⟩ := hx.peel hs hq F hZ
  set G := denBound s q with hG
  obtain ⟨g, hg⟩ : ∃ g, n g ≠ 0 := by
    by_contra! hno
    simp only [hno, zero_mul, sum_const_zero, mul_zero, add_zero] at h4
    omega
  obtain ⟨y, hy⟩ := h3 g hg
  obtain ⟨x0, k1, k2⟩ := h1.add_many hs (by omega) (fun h => n h % g) (fun h hh => h3 h (by
    intro h0; exact hh (by simp [h0]))) (range (G + 1))
  have e : ∑ h ∈ range (G + 1), n h * h =
      ∑ h ∈ range (G + 1), n h % g * h + g * ∑ h ∈ range (G + 1), n h / g * h := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun h _ => ?_
    have := Nat.mod_add_div (n h) g
    calc n h * h = (n h % g + g * (n h / g)) * h := by rw [this]
      _ = _ := by ring
  refine ⟨x0, y, g, ∑ h ∈ range (G + 1), n h / g * h, k1, hy, ?_, ?_⟩
  · rw [k2]
    have h5 : ∑ h ∈ range (G + 1), n h % g * h ≤ ∑ _h ∈ range (G + 1), G * G := by
      refine sum_le_sum fun h hh => Nat.mul_le_mul ?_ (by have := mem_range.1 hh; omega)
      exact (Nat.mod_lt _ hy.pos).le.trans hy.le
    rw [sum_const, card_range, smul_eq_mul] at h5
    have h6 := Nat.mul_le_mul_left q h5
    calc _ ≤ peelB s q + q * ((G + 1) * (G * G)) := Nat.add_le_add h2 h6
      _ = _ := by ring
  · rw [h4, k2, e]; ring

end Peel

/-- An extremal blow-up satisfying the conditions for removing uniform families. -/
theorem exists_near (hs : 1 ≤ s) (hq : 2 ≤ q) {m : ℕ} (hm : 400 * s ^ 3 * q ^ 4 ≤ m) :
    ∃ (S : Sys (Fin s) (Fin m)) (c : Fin s → Fin m → Fin q) (Mk : Finset (Fin m)) (x : Fin m → ℕ),
      Frame S q c Mk ∧ Near S c Mk x ∧ ∑ i, x i = m ∧ (S.blow x).val = E s q m ∧
      Mk.card + (used Mk x).card ≤ 36 * s ^ 5 * q ^ 4 := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hm2 : 100 * s ^ 2 ≤ m := by
    refine le_trans ?_ hm
    calc 100 * s ^ 2 = 100 * s ^ 2 * 1 := by ring
      _ ≤ 400 * s ^ 3 * q ^ 4 := Nat.mul_le_mul (Nat.mul_le_mul (by norm_num)
        (Nat.pow_le_pow_right hs (by norm_num))) (Nat.one_le_pow _ _ (by omega))
  obtain ⟨S, hS, hv⟩ := exists_sys hs hq hm2
  obtain ⟨c, Mk, x, F, h1, h2, h3, h4, h5, h6⟩ := (⟨hS, hv⟩ : S.Ext q).exists_frame hs hq hm
  have hmass : mass x = m := by rw [mass_cast, h2]
  refine ⟨S, c, Mk, x, F, ⟨h1, h4, h5.le, fun a j => ?_, ?_⟩, h2, h3, ?_⟩
  · rw [hmass]
    apply abs_le_of_sq_le_sq _ (Nat.cast_nonneg _)
    have k1 : (mg c x a j - m / q) ^ 2 ≤ ∑ a, ∑ j, (mg c x a j - m / q) ^ 2 :=
      (single_le_sum (f := fun j => (mg c x a j - m / q) ^ 2) (fun _ _ => sq_nonneg _)
        (mem_univ j)).trans (single_le_sum (f := fun a => ∑ j, (mg c x a j - m / q) ^ 2)
          (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ a))
    refine (k1.trans h6).trans ?_
    rw [devB]; push_cast
    have k2 : (s : ℝ) ^ 5 ≤ s ^ 6 := pow_le_pow_right₀ hs' (by norm_num)
    have k3 : (s : ℝ) ^ 5 * q ^ 4 ≤ s ^ 6 * q ^ 4 := by gcongr
    have k4 : (0 : ℝ) ≤ s ^ 6 * q ^ 4 := by positivity
    calc (32 : ℝ) * s ^ 5 * q ^ 4 ≤ 36 * (s ^ 6 * q ^ 4) := by linarith
      _ = _ := by ring
  · have k1 := lower_bound hs hq m
    have k2 := F.val_blow (by omega) x h1
    rw [h3, hmass] at k2
    have k3 : (0 : ℝ) ≤ ∑ a, ∑ j, (mg c x a j - m / q) ^ 2 :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    have k4 : (0 : ℝ) ≤ Frame.missing S c :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _
    have k5 := S.card_C_le
    have k6 := Sys.choose_three_le s
    have k7 : (s : ℝ) ^ 3 * 1 ≤ s ^ 3 * q ^ 3 := by
      gcongr; exact one_le_pow₀ (by linarith)
    have k8 : (0 : ℝ) ≤ s ^ 3 := by positivity
    rw [hmass]
    linarith
  · have u1 : Mk.card ≤ 32 * s ^ 5 * q ^ 4 := by exact_mod_cast h4
    have u2 : (s * q) ^ 2 ≤ s ^ 5 * q ^ 4 := by
      rw [mul_pow]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hs (by norm_num))
        (Nat.pow_le_pow_right (by omega) (by norm_num))
    have u4 : 36 * s ^ 5 * q ^ 4 = 32 * s ^ 5 * q ^ 4 + 4 * (s ^ 5 * q ^ 4) := by ring
    omega

/-- A blow-up may be written with a template on the noncenters in use. -/
theorem exists_restrict (hq : 1 ≤ q) {m : ℕ} (S : Sys (Fin s) (Fin m)) (hS : S.Free q)
    (Z : Finset (Fin m)) : ∃ (S' : Sys (Fin s) (Fin Z.card)) (e : Fin Z.card → Fin m), S'.Free q ∧
      (∀ x : Fin m → ℕ, (∀ i, i ∉ Z → x i = 0) → ∑ k, x (e k) = ∑ i, x i ∧
        (S'.blow fun k => x (e k)).val = (S.blow x).val) ∧ ∀ k, e k ∈ Z := by
  let e : Fin Z.card → Fin m := fun k => (Z.equivFin.symm k : Fin m)
  have he : Function.Injective e := Subtype.val_injective.comp Z.equivFin.symm.injective
  have heZ : ∀ i, i ∉ Set.range e → i ∉ Z := by
    intro i hi hZ'
    exact hi ⟨Z.equivFin ⟨i, hZ'⟩, by simp [e]⟩
  exact ⟨S.pull e, e, Sys.free_pull hq hS e, fun x hx =>
    ⟨Fintype.sum_of_injective e he _ _ (fun i hi => hx i (heZ i hi)) fun _ => rfl,
      val_blow_pull S e he x fun i hi => hx i (heZ i hi)⟩, fun k => (Z.equivFin.symm k).2⟩

/-- An extremal value attained by a blow-up of a template on at most `36 s ^ 5 q ^ 4` noncenters. -/
theorem exists_template (hs : 1 ≤ s) (hq : 2 ≤ q) {m : ℕ} (hm : 400 * s ^ 3 * q ^ 4 ≤ m) :
    ∃ (l : ℕ) (S : Sys (Fin s) (Fin l)) (x : Fin l → ℕ), l ≤ 36 * s ^ 5 * q ^ 4 ∧ S.Free q ∧
      ∑ i, x i = m ∧ (S.blow x).val = E s q m := by
  obtain ⟨S, c, Mk, x, F, hN, h1, h2, h3⟩ := exists_near hs hq hm
  obtain ⟨S', e, k1, k2, -⟩ := exists_restrict (by omega) S F.free (Mk ∪ used Mk x)
  obtain ⟨k3, k4⟩ := k2 x fun i hi => by
    by_contra h
    by_cases hM : i ∈ Mk
    · exact hi (mem_union_left _ hM)
    · exact hi (mem_union_right _ ((mem_used Mk x i).2 ⟨hM, h⟩))
  exact ⟨_, S', _, (card_union_le _ _).trans h3, k1, k3.trans h1, k4.trans h2⟩

/-- The extremal value at every large size lies on a bounded affine family. -/
theorem exists_ray (hs : 1 ≤ s) (hq : 2 ≤ q) {m : ℕ} (hm : threshold s q < m) :
    ∃ m₀ g t, m₀ ≤ threshold s q ∧ 1 ≤ g ∧ g ≤ denBound s q ∧ m = m₀ + t * (q * g) ∧
      IsRay s q m₀ g (rest s q m) := by
  have hm1 : 400 * s ^ 3 * q ^ 4 ≤ m := by unfold threshold at hm; omega
  have hm3 : peelB s q < m := by unfold threshold at hm; omega
  obtain ⟨S, c, Mk, x, F, hN, h2, h3, h4⟩ := exists_near hs hq hm1
  let Z : Finset (Fin m) := Mk ∪ used Mk x
  have hZ : ∀ i, i ∉ Z → x i = 0 := by
    intro i hi
    by_contra h
    by_cases hM : i ∈ Mk
    · exact hi (mem_union_left _ hM)
    · exact hi (mem_union_right _ ((mem_used Mk x i).2 ⟨hM, h⟩))
  have hmass : mass x = m := by rw [mass_cast, h2]
  obtain ⟨x0, y, g, t, k1, k2, k3, k4⟩ := hN.exists_affine hs hq F hZ (by rw [h2]; exact hm3)
  refine ⟨∑ i, x0 i, g, t, k3.trans (by unfold threshold; omega), k2.pos, k2.le,
    by rw [← k4, h2], ?_⟩
  obtain ⟨S', e, l1, l2, -⟩ := exists_restrict (by omega) S F.free Z
  refine ⟨Z.card, S', fun k => x0 (e k), fun k => y (e k), (card_union_le _ _).trans h4,
    l1, (l2 x0 k1.zero).1, by rw [(l2 y k2.zero).1, k2.sum hs], fun t => ?_⟩
  have w1 := k1.add hs (by omega : 1 ≤ q) k2 t
  have w2 := w1.val (by omega) F hN.one
  have w3 := (l2 (fun i => x0 i + t * y i) w1.zero).2
  rw [w3]
  rw [h3, hmass, mass_cast] at w2
  have w4 : ∑ i, (x0 i + t * y i) = ∑ i, x0 i + t * (q * g) := by
    rw [sum_add_distrib, ← mul_sum, k2.sum hs]
  rw [w4] at w2
  rw [rest]; linarith

/-- The remaining term is determined by the residue class. -/
theorem rest_periodic (hs : 1 ≤ s) (hq : 2 ≤ q) {P : ℕ}
    (hP : ∀ g, 1 ≤ g → g ≤ denBound s q → q * g ∣ P) {m m' : ℕ} (hm : threshold s q < m)
    (hm' : threshold s q < m') (h : m ≡ m' [MOD P]) : rest s q m = rest s q m' := by
  have key : ∀ m m' : ℕ, threshold s q < m → threshold s q < m' → m ≡ m' [MOD P] →
      rest s q m ≤ rest s q m' := by
    intro m m' hm hm' h
    obtain ⟨m₀, g, t, h1, h2, h3, h4, h5⟩ := exists_ray hs hq hm
    have k1 : m₀ ≡ m' [MOD q * g] := by
      refine Nat.ModEq.trans ?_ (h.of_dvd (hP g h2 h3))
      rw [h4]
      exact (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).2 ⟨t, by
        rw [Nat.add_sub_cancel_left]; ring⟩
    obtain ⟨t', ht'⟩ := (Nat.modEq_iff_dvd' (by omega)).1 k1
    have k2 := h5.le (by omega : 1 ≤ q) t'
    rwa [show m₀ + t' * (q * g) = m' by rw [mul_comm t', ← ht']; omega] at k2
  exact le_antisymm (key _ _ hm hm' h) (key _ _ hm' hm h.symm)

end FullStarMatching

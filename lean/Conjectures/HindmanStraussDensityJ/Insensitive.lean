import Conjectures.HindmanStraussDensityJ.Cubes
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Insensitive sets of words

A set of words over `Option α` is insensitive for the letter `a : α` if exchanging `a` and the extra
letter does not change membership. If the density Hales–Jewett theorem holds for `α`, then
intersections of insensitive sets are, up to a small error, disjoint unions of subspaces of any given
dimension. We use this in the following dual form: a function that has nonpositive sums over all
such subspaces of the set has a small sum over the set.
-/

open Finset Combinatorics
open scoped Classical

namespace HindmanStraussDensityJ

variable {α ι κ η : Type} [Fintype ι] [Fintype κ] [Fintype η] [Fintype α]

/-- Replace the extra letter by `a`. -/
def repl (a : α) (x : ι → Option α) : ι → Option α := fun i => some ((x i).getD a)

/-- Membership does not change if the extra letter is replaced by `a`. -/
def Insens (a : α) (E : Set (ι → Option α)) : Prop := ∀ x, x ∈ E ↔ repl a x ∈ E

omit [Fintype ι] [Fintype α] in
theorem repl_repl (a : α) (x : ι → Option α) : repl a (repl a x) = repl a x := rfl

omit [Fintype ι] [Fintype α] in
theorem Insens.congr {a : α} {E : Set (ι → Option α)} (h : Insens a E) {x y : ι → Option α}
    (hxy : repl a x = repl a y) : x ∈ E ↔ y ∈ E := by rw [h x, h y, hxy]

omit [Fintype ι] [Fintype α] in
theorem Insens.compl {a : α} {E : Set (ι → Option α)} (h : Insens a E) : Insens a Eᶜ :=
  fun x => not_congr (h x)

omit [Fintype ι] [Fintype α] [Fintype η] in
theorem repl_subspace (a : α) (V : Subspace η (Option α) ι) (x : η → Option α) :
    repl a (V (repl a x)) = repl a (V x) := by
  funext i
  cases h : V.idxFun i <;> simp [repl, Subspace.apply_def, h]

omit [Fintype ι] [Fintype α] [Fintype η] in
theorem Insens.preimage {a : α} {E : Set (ι → Option α)} (h : Insens a E)
    (V : Subspace η (Option α) ι) : Insens a {x | V x ∈ E} :=
  fun x => h.congr (repl_subspace a V x).symm

omit [Fintype ι] [Fintype η] [Fintype α] in
theorem subspace_injective {β : Type} (V : Subspace η β ι) {x y : η → β} (h : V x = V y) :
    x = y := by
  funext j
  obtain ⟨i, hi⟩ := V.proper j
  simpa [Subspace.apply_def, hi] using congrFun h i

/-! ### Words with few letters in `α` -/

/-- The positions in `F` as an index set. -/
def Pos (F : Finset ι) : Type := F

noncomputable instance (F : Finset ι) : Fintype (Pos F) := inferInstanceAs (Fintype F)

omit [Fintype ι] in
@[simp] theorem card_pos' (F : Finset ι) : Fintype.card (Pos F) = F.card := Fintype.card_coe F

/-- The word that is `w` on `F` and has the extra letter elsewhere. -/
noncomputable def ext (F : Finset ι) (w : Pos F → α) : ι → Option α :=
  fun i => if h : i ∈ F then some (w ⟨i, h⟩) else none

theorem sum_ext (f : (ι → Option α) → ℝ) : ∑ x, f x = ∑ F : Finset ι, ∑ w : Pos F → α, f (ext F w) := by
  have h0 : ∑ F : Finset ι, ∑ w : Pos F → α, f (ext F w) =
      ∑ p : (Σ F : Finset ι, (Pos F → α)), f (ext p.1 p.2) :=
    (Fintype.sum_sigma fun p : (Σ F : Finset ι, (Pos F → α)) => f (ext p.1 p.2)).symm
  rw [h0]
  symm
  refine sum_bij (fun p _ => ext p.1 p.2) (fun _ _ => mem_univ _) ?_ ?_ fun _ _ => rfl
  · rintro ⟨F, w⟩ - ⟨F', w'⟩ - h
    have hF : F = F' := by
      ext i
      have := congrFun h i
      by_cases h1 : i ∈ F <;> by_cases h2 : i ∈ F' <;> simp_all [ext]
    subst hF
    congr 1
    funext i
    have h1 := congrFun h i.1
    have h2 : i.1 ∈ F := i.2
    have h3 := (by simpa [ext, h2] using h1 : w ⟨i.1, h2⟩ = w' ⟨i.1, h2⟩)
    exact h3
  · intro x _
    refine ⟨⟨univ.filter fun i => (x i).isSome, fun i => (x i.1).get (mem_filter.1 i.2).2⟩,
      mem_univ _, ?_⟩
    funext i
    cases h : x i <;> simp [ext, h]

theorem card_ext : (Fintype.card (ι → Option α) : ℝ) =
    ∑ F : Finset ι, (Fintype.card (Pos F → α) : ℝ) := by
  simpa using sum_ext (ι := ι) (α := α) fun _ => (1 : ℝ)

theorem sum_small [Nonempty α] (N : ℕ) :
    ∑ F : Finset ι, (if F.card < N then (Fintype.card (Pos F → α) : ℝ) else 0) ≤
      2 ^ N * (3 / 4) ^ Fintype.card ι * Fintype.card (ι → Option α) := by
  have hk : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos (α := α)
  have h1 : ∀ F : Finset ι, (if F.card < N then (Fintype.card (Pos F → α) : ℝ) else 0) ≤
      2 ^ N * (Fintype.card α / 2 : ℝ) ^ F.card := by
    intro F
    have h2 : (Fintype.card (Pos F → α) : ℝ) = Fintype.card α ^ F.card := by
      rw [Fintype.card_fun]; simp
    split_ifs with h
    · rw [h2, div_pow, mul_div_assoc', le_div_iff₀ (by positivity), mul_comm]
      gcongr
      · norm_num
    · positivity
  refine (sum_le_sum fun F _ => h1 F).trans ?_
  have h3 : ∑ F : Finset ι, (Fintype.card α / 2 : ℝ) ^ F.card =
      (Fintype.card α / 2 + 1 : ℝ) ^ Fintype.card ι := by
    have := Finset.sum_pow_mul_eq_add_pow (Fintype.card α / 2 : ℝ) 1 (univ : Finset ι)
    simpa using this
  rw [← mul_sum, h3, mul_assoc]
  have h4 : (Fintype.card (ι → Option α) : ℝ) = (Fintype.card α + 1 : ℝ) ^ Fintype.card ι := by
    rw [Fintype.card_fun]; simp
  rw [h4, ← mul_pow]
  gcongr
  linarith

omit [Fintype ι] [Fintype α] [Fintype η] in
/-- A subspace of words on `F` over `α` gives one of words over `Option α`. -/
theorem exists_extend (F : Finset ι) (V : Subspace η α (Pos F)) :
    ∃ U : Subspace η (Option α) ι, ∀ (a : α) (x : η → Option α),
      repl a (U x) = repl a (ext F (V fun j => (x j).getD a)) := by
  refine ⟨⟨fun i => if h : i ∈ F then (V.idxFun ⟨i, h⟩).map some id else .inl none,
    fun j => ?_⟩, fun a x => ?_⟩
  · obtain ⟨⟨i, hi⟩, h3⟩ := V.proper j
    exact ⟨i, by simp [hi, h3]⟩
  · funext i
    by_cases hi : i ∈ F
    · cases h3 : V.idxFun ⟨i, hi⟩ with
      | inl b =>
        simp only [repl, ext, Subspace.apply_def, hi, h3, dite_true]
        exact congrArg some (Subspace.apply_inl h3).symm
      | inr j =>
        simp only [repl, ext, Subspace.apply_def, hi, h3, dite_true]
        exact congrArg some (Subspace.apply_inr (l := V) (x := fun j => (x j).getD a) h3).symm
    · simp [repl, ext, Subspace.apply_def, hi]

/-- A dense insensitive set contains a subspace. -/
theorem exists_subspace [Nonempty α] (h : DHJ α) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (ι : Type) [Fintype ι], N ≤ Fintype.card ι → ∀ (a : α) (E : Set (ι → Option α)),
      Insens a E → ε * Fintype.card (ι → Option α) ≤ ∑ x, ind E x →
      ∃ V : Subspace (Idx d) (Option α) ι, ∀ x, V x ∈ E := by
  obtain ⟨N, hN⟩ := h.subspace d (ε / 2) (by positivity)
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (2 : ℝ) ^ N * (3 / 4) ^ M < ε / 2 := by
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 2 / 2 ^ N by positivity)
      (show (3 / 4 : ℝ) < 1 by norm_num)
    exact ⟨M, by rwa [lt_div_iff₀ (by positivity), mul_comm] at hM⟩
  refine ⟨M, fun ι _ hι a E hE hd => ?_⟩
  by_contra hcon
  have hT : (0 : ℝ) < Fintype.card (ι → Option α) := Nat.cast_pos.2 Fintype.card_pos
  have h1 : ∀ F : Finset ι, N ≤ F.card →
      ∑ w : Pos F → α, ind E (ext F w) ≤ ε / 2 * Fintype.card (Pos F → α) := by
    intro F hF
    by_contra! h2
    obtain ⟨V, hV⟩ := hN (Pos F) (by simpa using hF) {w | ext F w ∈ E} h2.le
    obtain ⟨U, hU⟩ := exists_extend F V
    exact hcon ⟨U, fun x => (hE.congr (hU a x)).2 (hV fun j => (x j).getD a)⟩
  have h2 : ∑ x, ind E x ≤ ∑ F : Finset ι, (ε / 2 * Fintype.card (Pos F → α) +
      if F.card < N then (Fintype.card (Pos F → α) : ℝ) else 0) := by
    rw [sum_ext]
    refine sum_le_sum fun F _ => ?_
    split_ifs with h3
    · have : ∑ w : Pos F → α, ind E (ext F w) ≤ Fintype.card (Pos F → α) :=
        (sum_le_sum fun w _ => ind_le_one _ _).trans (by simp)
      have : 0 ≤ ε / 2 * (Fintype.card (Pos F → α) : ℝ) := by positivity
      linarith
    · rw [add_zero]; exact h1 F (by omega)
  rw [sum_add_distrib, ← mul_sum, ← card_ext] at h2
  have h3 := sum_small (ι := ι) (α := α) N
  have h4 : (2 : ℝ) ^ N * (3 / 4) ^ Fintype.card ι < ε / 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hι) (by positivity)) hM
  nlinarith

/-! ### Covering by subspaces -/

/-- The set `E` is, up to the proportion `ε` of all words, a disjoint union of subspaces of dimension
`d`, in dual form. -/
def Covers {β : Type} [Fintype β] (d : ℕ) (ε : ℝ) (E : Set (ι → β)) : Prop :=
  ∀ f : (ι → β) → ℝ, (∀ x, f x ≤ 1) →
    (∀ V : Subspace (Idx d) β ι, (∀ x, V x ∈ E) → ∑ x, f (V x) ≤ 0) →
    ∑ x, ind E x * f x ≤ ε * Fintype.card (ι → β)

/-- A chosen subspace of a set, or the empty set. -/
noncomputable def sel {β : Type} (d : ℕ) (P : Set (ι → β)) : Set (ι → β) :=
  if h : ∃ V : Subspace (Idx d) β ι, ∀ x, V x ∈ P then Set.range (⇑h.choose) else ∅

omit [Fintype ι] in
theorem sel_subset {β : Type} (d : ℕ) (P : Set (ι → β)) : sel d P ⊆ P := by
  unfold sel
  split_ifs with h
  · rintro _ ⟨x, rfl⟩; exact h.choose_spec x
  · exact Set.empty_subset _

theorem sum_sel {β : Type} [Fintype β] (d : ℕ) (P : Set (ι → β)) (f : (ι → β) → ℝ)
    (hf : ∀ V : Subspace (Idx d) β ι, (∀ x, V x ∈ P) → ∑ x, f (V x) ≤ 0) :
    ∑ t, ind (sel d P) t * f t ≤ 0 := by
  unfold sel
  split_ifs with h
  · refine le_of_eq_of_le ?_ (hf _ h.choose_spec)
    rw [← sum_image (f := f) (s := univ) (g := ⇑h.choose)
      fun x _ y _ hxy => subspace_injective _ hxy]
    rw [← sum_subset (subset_univ (univ.image ⇑h.choose))]
    · refine sum_congr rfl fun t ht => ?_
      rw [ind_of_mem (by simpa using ht), one_mul]
    · intro t _ ht
      rw [ind_of_notMem (by simpa using ht), zero_mul]
  · simp [ind]

theorem one_le_sum_sel {β : Type} [Fintype β] [Nonempty β] (d : ℕ) (P : Set (ι → β))
    (h : ∃ V : Subspace (Idx d) β ι, ∀ x, V x ∈ P) : 1 ≤ ∑ t, ind (sel d P) t := by
  have h1 : h.choose (Classical.arbitrary _) ∈ sel d P := by
    unfold sel
    rw [dite_eq_left h]
    exact ⟨_, rfl⟩
  rw [← ind_of_mem h1]
  exact single_le_sum (f := ind (sel d P)) (fun _ _ => ind_nonneg _ _) (mem_univ _)

omit [Fintype ι] [Fintype κ] [Fintype α] in
theorem repl_glue {ζ : Type} (e : ι ⊕ κ ≃ ζ) (a : α) (t : ι → Option α) (y : κ → Option α) :
    repl a (glue e t y) = glue e (repl a t) (repl a y) := by
  funext i
  obtain ⟨j, rfl⟩ := e.surjective i
  cases j <;> simp [repl]

/-- The induction behind `covers_insens`: each step removes subspaces along a new block of
coordinates. -/
theorem covers_aux [Nonempty α] {d N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {a : α}
    (hN : ∀ E : Set (Idx N → Option α), Insens a E →
      ε / 2 * Fintype.card (Idx N → Option α) ≤ ∑ x, ind E x →
      ∃ V : Subspace (Idx d) (Option α) (Idx N), ∀ x, V x ∈ E) {μ : ℝ}
    (hμ : μ = 1 - 1 / Fintype.card (Idx N → Option α)) (j : ℕ) :
    ∀ (ι : Type) [Fintype ι], j * N ≤ Fintype.card ι → ∀ E : Set (ι → Option α), Insens a E →
      ∀ f : (ι → Option α) → ℝ, (∀ x, f x ≤ 1) →
        (∀ V : Subspace (Idx d) (Option α) ι, (∀ x, V x ∈ E) → ∑ x, f (V x) ≤ 0) →
        ∑ x, ind E x * f x ≤ ε / 2 * (1 - μ ^ j) * Fintype.card (ι → Option α) +
          μ ^ j * ∑ x, ind E x := by
  have hn : (1 : ℝ) ≤ Fintype.card (Idx N → Option α) := by exact_mod_cast Fintype.card_pos
  have hμ0 : 0 ≤ μ := by rw [hμ, sub_nonneg, div_le_one (by linarith)]; exact hn
  induction j with
  | zero =>
    intro ι _ _ E _ f hf _
    simp only [pow_zero, sub_self, mul_zero, zero_mul, zero_add, one_mul]
    refine sum_le_sum fun x _ => ?_
    nlinarith [ind_nonneg E x, hf x]
  | succ j ih =>
    intro ι _ hι E hE f hf hV
    rw [add_mul, one_mul] at hι
    obtain ⟨κ, _, e, hκ⟩ := exists_split (n := N) (ζ := ι) (by omega)
    let F : (κ → Option α) → Set (Idx N → Option α) := fun y => {t | glue e t y ∈ E}
    let E1 : (Idx N → Option α) → Set (κ → Option α) :=
      fun t => {y | glue e t y ∈ E ∧ t ∉ sel d (F y)}
    have hF : ∀ y, Insens a (F y) := fun y t => hE.congr (by
      rw [repl_glue, repl_glue, repl_repl])
    have hFr : ∀ y, F y = F (repl a y) := fun y => Set.ext fun t => hE.congr (by
      rw [repl_glue, repl_glue, repl_repl])
    have hE1 : ∀ t, Insens a (E1 t) := fun t y => by
      have h1 : t ∈ F y ↔ t ∈ F (repl a y) := by rw [← hFr]
      exact and_congr h1 (by rw [← hFr])
    have hsplit : ∀ t y, ind E (glue e t y) = ind (E1 t) y + ind (sel d (F y)) t := by
      intro t y
      by_cases h1 : t ∈ sel d (F y)
      · rw [ind_of_mem h1, ind_of_notMem fun h2 : y ∈ E1 t => h2.2 h1,
          ind_of_mem (show glue e t y ∈ E from sel_subset d (F y) h1), zero_add]
      · rw [ind_of_notMem h1, add_zero]
        exact ind_congr ⟨fun h2 => ⟨h2, h1⟩, fun h2 => h2.1⟩
    set n : ℝ := (Fintype.card (Idx N → Option α) : ℝ) with hndef
    set k : ℝ := (Fintype.card (κ → Option α) : ℝ) with hkdef
    have hT : (Fintype.card (ι → Option α) : ℝ) = n * k := card_glue e
    set s : ℝ := ∑ t, ∑ y, ind (sel d (F y)) t with hs
    set e1 : ℝ := ∑ t, ∑ y, ind (E1 t) y with he1
    have he0 : ∑ x, ind E x = e1 + s := by
      rw [sum_glue e, he1, hs, ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl fun y _ => hsplit t y
    have hmain : ∑ x, ind E x * f x ≤ ε / 2 * (1 - μ ^ j) * (n * k) + μ ^ j * e1 := by
      have h1 : ∑ t, ∑ y, ind (sel d (F y)) t * f (glue e t y) ≤ 0 := by
        rw [sum_comm]
        refine sum_nonpos fun y _ => sum_sel d (F y) (fun t => f (glue e t y)) fun V hVF => ?_
        obtain ⟨W, hW⟩ := exists_left e V y
        simp only [← hW]
        exact hV W fun x => by rw [hW]; exact hVF x
      have h2 : ∀ t, ∑ y, ind (E1 t) y * f (glue e t y) ≤
          ε / 2 * (1 - μ ^ j) * k + μ ^ j * ∑ y, ind (E1 t) y := by
        refine fun t => ih κ (by omega) (E1 t) (hE1 t) _ (fun y => hf _) fun V hVE => ?_
        obtain ⟨W, hW⟩ := exists_right e t V
        simp only [← hW]
        exact hV W fun x => by rw [hW]; exact (hVE x).1
      have h3 : ∑ x, ind E x * f x = ∑ t, ∑ y, ind (E1 t) y * f (glue e t y) +
          ∑ t, ∑ y, ind (sel d (F y)) t * f (glue e t y) := by
        rw [sum_glue e, ← sum_add_distrib]
        refine sum_congr rfl fun t _ => ?_
        rw [← sum_add_distrib]
        exact sum_congr rfl fun y _ => by rw [hsplit, add_mul]
      have h4 := sum_le_sum fun t (_ : t ∈ univ) => h2 t
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, ← hndef, ← mul_sum] at h4
      rw [h3]
      calc _ ≤ _ := add_le_add h4 h1
        _ = _ := by ring
    have hsel : ∑ x, ind E x ≤ n * s + ε / 2 * (n * k) := by
      rw [sum_glue e, sum_comm, hs, sum_comm (f := fun t y => ind (sel d (F y)) t), mul_sum]
      have h1 : ε / 2 * (n * k) = ∑ _y : κ → Option α, ε / 2 * n := by
        rw [sum_const, nsmul_eq_mul, card_univ]; ring
      rw [h1, ← sum_add_distrib]
      refine sum_le_sum fun y _ => ?_
      have h2 : ∑ t, ind E (glue e t y) = ∑ t, ind (F y) t := rfl
      rw [h2]
      have h3 : 0 ≤ ∑ t, ind (sel d (F y)) t := sum_nonneg fun t _ => ind_nonneg _ _
      by_cases h4 : ε / 2 * n ≤ ∑ t, ind (F y) t
      · have h5 := one_le_sum_sel d (F y) (hN (F y) (hF y) h4)
        have h6 : ∑ t, ind (F y) t ≤ n := (sum_le_sum fun t _ => ind_le_one _ _).trans (by simp [n])
        have h7 : 0 ≤ ∑ t, ind (F y) t := sum_nonneg fun t _ => ind_nonneg _ _
        nlinarith
      · nlinarith
    rw [hT, he0]
    refine hmain.trans ?_
    rw [he0] at hsel
    have h5 : (1 / n) * (e1 + s) ≤ s + 1 / n * (ε / 2 * (n * k)) := by
      have := mul_le_mul_of_nonneg_left hsel (show 0 ≤ 1 / n by positivity)
      calc _ ≤ _ := this
        _ = _ := by field_simp
    have h6 := mul_le_mul_of_nonneg_left h5 (pow_nonneg hμ0 j)
    have h7 : μ ^ (j + 1) = μ ^ j * (1 - 1 / n) := by rw [pow_succ, hμ]
    rw [h7]
    nlinarith

/-- An insensitive set of long words is covered by subspaces. -/
theorem covers_insens [Nonempty α] (h : DHJ α) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (ι : Type) [Fintype ι], N ≤ Fintype.card ι → ∀ (a : α) (E : Set (ι → Option α)),
      Insens a E → Covers d ε E := by
  obtain ⟨N, hN⟩ := exists_subspace h d (show 0 < ε / 2 by positivity)
  have hn : (1 : ℝ) ≤ Fintype.card (Idx N → Option α) := by exact_mod_cast Fintype.card_pos
  have hμ0 : 0 ≤ 1 - 1 / (Fintype.card (Idx N → Option α) : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hn
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 2 by positivity)
    (show 1 - 1 / (Fintype.card (Idx N → Option α) : ℝ) < 1 by
      rw [sub_lt_self_iff]; positivity)
  refine ⟨j * N, fun ι _ hι a E hE f hf hV => ?_⟩
  refine (covers_aux hε.le (hN (Idx N) (by simp) a) rfl j ι hι E hE f hf hV).trans ?_
  have h1 : ∑ x, ind E x ≤ Fintype.card (ι → Option α) :=
    (sum_le_sum fun x _ => ind_le_one _ _).trans (by simp)
  have h2 : 0 ≤ ∑ x, ind E x := sum_nonneg fun x _ => ind_nonneg _ _
  have h3 := pow_nonneg hμ0 j
  have hT : (0 : ℝ) ≤ Fintype.card (ι → Option α) := Nat.cast_nonneg _
  have h4 := mul_le_mul_of_nonneg_left h1 h3
  have h5 := mul_le_mul_of_nonneg_right hj.le hT
  have h6 := mul_nonneg (mul_nonneg hε.le h3) hT
  linarith

/-- An intersection of insensitive sets of long words, for different letters, is covered by
subspaces. -/
theorem covers_inter [Nonempty α] (h : DHJ α) (S : Finset α) : ∀ (d : ℕ) {ε : ℝ}, 0 < ε →
    ∃ N : ℕ, ∀ (ι : Type) [Fintype ι], N ≤ Fintype.card ι → ∀ E : α → Set (ι → Option α),
      (∀ a ∈ S, Insens a (E a)) → Covers d ε {x | ∀ a ∈ S, x ∈ E a} := by
  induction S using Finset.induction_on with
  | empty =>
    intro d ε hε
    refine ⟨d, fun ι _ hι E _ f _ hV => ?_⟩
    obtain ⟨κ, _, e, -⟩ := exists_split (n := d) (ζ := ι) hι
    refine le_trans ?_ (show 0 ≤ ε * (Fintype.card (ι → Option α) : ℝ) by positivity)
    rw [sum_glue e, sum_comm]
    refine sum_nonpos fun y _ => ?_
    obtain ⟨W, hW⟩ := exists_left e (default : Subspace (Idx d) (Option α) (Idx d)) y
    have h1 := hV W fun x a ha => absurd ha (notMem_empty a)
    have h2 : ∀ x : Idx d → Option α, (default : Subspace (Idx d) (Option α) (Idx d)) x = x :=
      fun _ => rfl
    simpa [ind, hW, h2] using h1
  | insert b S _ ih =>
    intro d ε hε
    obtain ⟨d', hd'⟩ := ih d (show 0 < ε / 2 by positivity)
    obtain ⟨N, hN⟩ := covers_insens h d' (show 0 < ε / 2 by positivity)
    refine ⟨N, fun ι _ hι E hE f hf hV => ?_⟩
    have h1 := hN ι hι b (E b) (hE b (mem_insert_self b S))
      (fun x => ind {x | ∀ a ∈ S, x ∈ E a} x * f x - ε / 2) (fun x => by
        by_cases hx : x ∈ {x | ∀ a ∈ S, x ∈ E a}
        · rw [ind_of_mem hx]; linarith [hf x]
        · rw [ind_of_notMem hx]; linarith) fun V hVE => by
          have h2 := hd' (Idx d') (by simp) (fun a => {x | V x ∈ E a})
            (fun a ha => (hE a (mem_insert_of_mem ha)).preimage V) (fun x => f (V x))
            (fun x => hf _) fun W hW => by
              obtain ⟨U, hU⟩ := exists_comp V W
              simp only [← hU]
              refine hV U fun x a ha => ?_
              rw [hU]
              rcases mem_insert.1 ha with rfl | ha
              · exact hVE _
              · exact hW x a ha
          rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, sub_nonpos, mul_comm _ (ε / 2)]
          exact h2
    have h2 : ∀ x, ind {x | ∀ a ∈ insert b S, x ∈ E a} x * f x ≤
        ind (E b) x * (ind {x | ∀ a ∈ S, x ∈ E a} x * f x - ε / 2) + ε / 2 := by
      intro x
      by_cases hb : x ∈ E b
      · rw [ind_of_mem hb, one_mul, sub_add_cancel]
        refine le_of_eq (congrArg (· * f x) (ind_congr ?_))
        simp [hb]
      · rw [ind_of_notMem hb, ind_of_notMem (A := {x | ∀ a ∈ insert b S, x ∈ E a})
          fun hx => hb (hx b (mem_insert_self b S))]
        linarith
    refine (sum_le_sum fun x _ => h2 x).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ]
    linarith

end HindmanStraussDensityJ

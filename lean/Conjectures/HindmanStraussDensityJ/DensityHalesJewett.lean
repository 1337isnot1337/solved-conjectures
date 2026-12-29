import Conjectures.HindmanStraussDensityJ.GrahamRothschild
import Mathlib.Data.Fintype.Option

/-!
# The density Hales–Jewett theorem

We prove the theorem of Furstenberg and Katznelson by induction on the alphabet, with a density
increment argument along the lines of Dodos, Kanellopoulos and Tyros. A set without lines whose
density is almost critical has nearly the same density on all fibres over a first block of
coordinates. By the Graham–Rothschild theorem there is a subspace of the first block for which every
line over the smaller alphabet lies in many fibres. This gives a dense intersection of insensitive
sets that the given set nearly misses. The set is therefore denser on the complement, which is
covered by subspaces.
-/

open Finset Combinatorics
open scoped Classical

namespace HindmanStraussDensityJ

/-- Sets of density at least `δ` in cubes of large dimension contain a line. -/
def DHJAt (β : Type) [Fintype β] (δ : ℝ) : Prop :=
  ∃ N : ℕ, ∀ (ι : Type) [Fintype ι], N ≤ Fintype.card ι → ∀ A : Set (ι → β),
    δ * Fintype.card (ι → β) ≤ ∑ x, ind A x → ∃ l : Line β ι, ∀ a, l a ∈ A

theorem exists_split' {μ ζ : Type} [Fintype μ] [Fintype ζ]
    (h : Fintype.card μ ≤ Fintype.card ζ) : ∃ (κ : Type) (_ : Fintype κ) (_ : μ ⊕ κ ≃ ζ),
      Fintype.card κ = Fintype.card ζ - Fintype.card μ := by
  obtain ⟨κ, _, e, hκ⟩ := exists_split h
  exact ⟨κ, inferInstance, (Equiv.sumCongr (Fintype.equivOfCardEq (by simp)) (Equiv.refl κ)).trans e,
    hκ⟩

/-- A set without lines has a section without lines, over many remaining coordinates, whose fibres
over all points of a given block have almost the density of the original set. -/
theorem exists_stable {β : Type} [Fintype β] [Nonempty β] (μ : Type) [Fintype μ] {ε δ : ℝ}
    (hε : 0 < ε) (j : ℕ) : ∀ (ι : Type) [Fintype ι], (j + 1) * Fintype.card μ ≤ Fintype.card ι →
      ∀ A : Set (ι → β), (¬ ∃ l : Line β ι, ∀ a, l a ∈ A) → ∀ d : ℝ, δ ≤ d →
      1 < d + j * (ε / Fintype.card (μ → β)) → d * Fintype.card (ι → β) ≤ ∑ x, ind A x →
      ∃ (κ : Type) (_ : Fintype κ) (A' : Set (μ ⊕ κ → β)),
        (¬ ∃ l : Line β (μ ⊕ κ), ∀ a, l a ∈ A') ∧ ∀ t : μ → β,
          (δ - ε) * Fintype.card (κ → β) ≤ ∑ y, ind A' (glue (Equiv.refl _) t y) := by
  have hm : (0 : ℝ) < Fintype.card (μ → β) := Nat.cast_pos.2 Fintype.card_pos
  induction j with
  | zero =>
    intro ι _ _ A _ d _ hd hA
    exfalso
    have hT : (0 : ℝ) < Fintype.card (ι → β) := Nat.cast_pos.2 Fintype.card_pos
    have h1 : ∑ x, ind A x ≤ Fintype.card (ι → β) :=
      (sum_le_sum fun x _ => ind_le_one _ _).trans (by simp)
    simp only [Nat.cast_zero, zero_mul, add_zero] at hd
    nlinarith
  | succ j ih =>
    intro ι _ hι A hl d hδ hd hA
    rw [add_mul, one_mul] at hι
    obtain ⟨κ, _, e, hκ⟩ := exists_split' (μ := μ) (ζ := ι) (by omega)
    have hk : (0 : ℝ) < Fintype.card (κ → β) := Nat.cast_pos.2 Fintype.card_pos
    by_cases hall : ∀ t : μ → β, (δ - ε) * Fintype.card (κ → β) ≤ ∑ y, ind A (glue e t y)
    · refine ⟨κ, inferInstance, {x | x ∘ e.symm ∈ A}, ?_, hall⟩
      rintro ⟨l, h⟩
      refine hl ⟨⟨l.idxFun ∘ e.symm, ?_⟩, h⟩
      obtain ⟨i, hi⟩ := l.proper
      exact ⟨e i, by simpa using hi⟩
    · push Not at hall
      obtain ⟨t₀, ht₀⟩ := hall
      obtain ⟨t, ht⟩ : ∃ t : μ → β, (d + ε / Fintype.card (μ → β)) * Fintype.card (κ → β) ≤
          ∑ y, ind A (glue e t y) := by
        by_contra! hcon
        have h1 : ∑ t, ∑ y, ind A (glue e t y) ≤
            ∑ t : μ → β, ((d + ε / Fintype.card (μ → β)) * Fintype.card (κ → β) -
              if t = t₀ then (ε + ε / Fintype.card (μ → β)) * Fintype.card (κ → β) else 0) := by
          refine sum_le_sum fun t _ => ?_
          split_ifs with h
          · subst h
            nlinarith
          · rw [sub_zero]; exact (hcon t).le
        rw [← sum_glue e, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ,
          sum_ite_eq' univ t₀, ite_eq_left (mem_univ _)] at h1
        rw [card_glue e] at hA
        have h2 : (Fintype.card (μ → β) : ℝ) * ((d + ε / Fintype.card (μ → β)) *
            Fintype.card (κ → β)) = d * (Fintype.card (μ → β) * Fintype.card (κ → β)) +
              ε * Fintype.card (κ → β) := by field_simp
        have h3 : 0 < ε / Fintype.card (μ → β) * Fintype.card (κ → β) := by positivity
        nlinarith
      refine ih κ (by rw [add_mul, one_mul] at hι ⊢; omega) {y | glue e t y ∈ A} ?_ _
        (hδ.trans (by linarith [show 0 < ε / Fintype.card (μ → β) by positivity])) ?_ ht
      · rintro ⟨l, h⟩
        obtain ⟨U, hU⟩ := exists_right e t (default : Subspace κ β κ)
        obtain ⟨m, hm⟩ := exists_comp_line U l
        exact hl ⟨m, fun a => by rw [hm, hU]; exact h a⟩
      · push_cast at hd
        linarith

/-- The main step: a line-free set all of whose fibres are dense has a subspace with larger
density. The numbers `θ`, `γ`, `ε` satisfy the stated inequality. -/
theorem no_stable {α : Type} [Fintype α] [Nonempty α] {δ γ ε θ : ℝ} {m₀ m d : ℕ} (hε : 0 ≤ ε)
    (hδ : 0 < δ) (hγδ : δ / 2 ≤ δ - 2 * γ) (hθ : 0 < θ)
    (hγ : 0 ≤ γ)
    (hm₀ : ∀ B : Set (Idx m₀ → α), δ / 2 / 2 * Fintype.card (Idx m₀ → α) ≤ ∑ x, ind B x →
      ∃ l : Line α (Idx m₀), ∀ a, l a ∈ B)
    (hθm : θ * Fintype.card (Line α (Idx m₀)) ≤ δ / 2 / 2) (hm : m₀ ≤ m)
    (hP : (Fintype.card (Idx m → α) : ℝ) ≤ ε * Fintype.card (Idx m → Option α))
    (hcov : ∀ E : α → Set (Idx m → Option α), (∀ a ∈ univ, Insens a (E a)) →
      Covers d ε {x | ∀ a ∈ univ, x ∈ E a})
    (hd : ∀ A : Set (Idx d → Option α), (δ + γ) * Fintype.card (Idx d → Option α) ≤ ∑ x, ind A x →
      ∃ l : Line (Option α) (Idx d), ∀ a, l a ∈ A)
    (hnum : 3 * γ + (Fintype.card α + 1) * ε < δ * θ * (1 - ε))
    {μ κ : Type} [Fintype μ] [Fintype κ]
    (hμ : ∀ c : (μ → Option α) → Prop, ∃ W : Subspace (Idx m) (Option α) μ,
      Pure W ∧ ∃ q, ∀ x, (∃ j, x j = none) → c (W x) = q)
    {A : Set (μ ⊕ κ → Option α)} (hl : ¬ ∃ l : Line (Option α) (μ ⊕ κ), ∀ a, l a ∈ A)
    (hA : ∀ t : μ → Option α, (δ - 2 * γ) * Fintype.card (κ → Option α) ≤
      ∑ y, ind A (glue (Equiv.refl _) t y)) : False := by
  set K : ℝ := (Fintype.card (κ → Option α) : ℝ) with hK
  set T : ℝ := (Fintype.card (Idx m → Option α) : ℝ) with hT
  have hK0 : 0 < K := Nat.cast_pos.2 Fintype.card_pos
  have hT0 : 0 < T := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨W, hW, q, hq⟩ := hμ fun u => θ * K ≤
    ∑ y : κ → Option α, ind {y | ∀ a, glue (Equiv.refl _) (repl a u) y ∈ A} y
  let F : (κ → Option α) → Set (Idx m → Option α) :=
    fun y => {x | glue (Equiv.refl _) (W x) y ∈ A}
  -- all lines of `W` are good
  have hgood : ∀ x : Idx m → Option α, (∃ j, x j = none) →
      θ * K ≤ ∑ y : κ → Option α, ind {y | ∀ a, repl a x ∈ F y} y := by
    suffices h : ∃ x : Idx m → Option α, (∃ j, x j = none) ∧
        θ * K ≤ ∑ y : κ → Option α, ind {y | ∀ a, glue (Equiv.refl _) (repl a (W x)) y ∈ A} y by
      obtain ⟨x, hx, h1⟩ := h
      have hqt : q := by rw [← hq x hx]; exact h1
      intro x' hx'
      have h2 : θ * K ≤ ∑ y : κ → Option α,
          ind {y | ∀ a, glue (Equiv.refl _) (repl a (W x')) y ∈ A} y := by
        have := hq x' hx'
        rw [← this] at hqt
        exact hqt
      have h3 : ∀ a, W (repl a x') = repl a (W x') := fun a => hW a x'
      simp only [← h3] at h2
      exact h2
    obtain ⟨η, _, e, -⟩ := exists_split (n := m₀) (ζ := Idx m) (by simpa using hm)
    let a₀ : α := Classical.arbitrary α
    let G : (κ → Option α) → Set (Idx m₀ → α) :=
      fun y => {w | glue e (fun i => some (w i)) (fun _ => some a₀) ∈ F y}
    set n : ℝ := (Fintype.card (Idx m₀ → α) : ℝ) with hn
    have hn0 : 0 < n := Nat.cast_pos.2 Fintype.card_pos
    let f : (κ → Option α) → ℝ := fun y => (∑ w, ind (G y) w) / n
    have h1 : δ / 2 * K ≤ ∑ y, f y := by
      rw [← sum_div, le_div_iff₀ hn0, sum_comm]
      have h2 : ∀ w : Idx m₀ → α, δ / 2 * K ≤ ∑ y, ind (G y) w := fun w =>
        (mul_le_mul_of_nonneg_right hγδ hK0.le).trans (hA _)
      have h3 := sum_le_sum fun w (_ : w ∈ univ) => h2 w
      rw [sum_const, nsmul_eq_mul, card_univ, ← hn] at h3
      linarith
    have h2 := half_le_sum (fun y => by
      rw [div_le_one hn0]
      refine (sum_le_sum fun t _ => ind_le_one _ _).trans (by simp [n])) (by positivity) h1
    obtain ⟨hL, l, hl'⟩ := exists_dense_part (B := fun l : Line α (Idx m₀) =>
        {y : κ → Option α | ∀ a, l a ∈ G y}) (fun y (hy : δ / 2 / 2 ≤ f y) =>
        hm₀ (G y) (by rwa [le_div_iff₀ hn0] at hy)) (by positivity) h2
    refine ⟨glue e l.idxFun fun _ => some a₀, ?_, ?_⟩
    · obtain ⟨i, hi⟩ := l.proper
      exact ⟨e (.inl i), by simpa using hi⟩
    · refine (mul_le_mul_of_nonneg_right ((le_div_iff₀ hL).2 hθm) hK0.le).trans (hl'.trans (le_of_eq ?_))
      refine sum_congr rfl fun y _ => ind_congr (forall_congr' fun a => ?_)
      rw [← hW, repl_glue]
      rfl
  -- the set nearly misses the intersection of the insensitive sets
  let D : (κ → Option α) → α → Set (Idx m → Option α) := fun y a => {x | repl a x ∈ F y}
  have hD : ∀ y a, Insens a (D y a) := fun y a x => by
    change repl a x ∈ F y ↔ repl a (repl a x) ∈ F y
    rw [repl_repl]
  have hmiss : ∀ y x, x ∈ F y → (∀ a, x ∈ D y a) → ∀ j, x j ≠ none := by
    intro y x hx hxD j hj
    let l : Line (Option α) (Idx m) :=
      ⟨fun i => if x i = none then none else some (x i), j, by simp [hj]⟩
    have hln : l none = x := by
      funext i
      by_cases h : x i = none <;> simp [l, h]
    have hls : ∀ a, l (some a) = repl a x := fun a => by
      funext i
      cases h : x i <;> simp [l, repl, h]
    obtain ⟨U, hU⟩ := exists_left (Equiv.refl _) W y
    obtain ⟨m, hm⟩ := exists_comp_line U l
    refine hl ⟨m, fun a => ?_⟩
    rw [hm, hU]
    cases a with
    | none => rw [hln]; exact hx
    | some a => rw [hls]; exact hxD a
  -- sums over structured sets
  let f : (κ → Option α) → (Idx m → Option α) → ℝ := fun y x => ind (F y) x - (δ + γ)
  have hf : ∀ y x, f y x ≤ 1 := fun y x => by
    have := ind_le_one (F y) x
    simp only [f]; linarith
  have hV : ∀ y, ∀ V : Subspace (Idx d) (Option α) (Idx m), ∑ x, f y (V x) ≤ 0 := by
    intro y V
    by_contra! hcon
    simp only [f] at hcon
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, sub_pos, mul_comm] at hcon
    obtain ⟨l, hl1⟩ := hd {x | V x ∈ F y} hcon.le
    obtain ⟨U, hU⟩ := exists_left (Equiv.refl _) W y
    obtain ⟨m1, hm1⟩ := exists_comp_line V l
    obtain ⟨m2, hm2⟩ := exists_comp_line U m1
    exact hl ⟨m2, fun a => by rw [hm2, hU, hm1]; exact hl1 a⟩
  have hstruct : ∀ y, ∀ E : α → Set (Idx m → Option α), (∀ a, Insens a (E a)) →
      ∑ x, ind {x | ∀ a, x ∈ E a} x * f y x ≤ ε * T := fun y E hE => by
    simpa only [mem_univ, forall_true_left] using
      hcov E (fun a _ => hE a) (f y) (hf y) fun V _ => hV y V
  have hcompl : ∀ y, ∀ S : Finset α,
      ∑ x, ind {x | ∀ a ∈ S, x ∈ D y a}ᶜ x * f y x ≤ S.card * (ε * T) := by
    intro y S
    induction S using Finset.induction_on with
    | empty =>
      rw [card_empty, Nat.cast_zero, zero_mul]
      refine le_of_eq (sum_eq_zero fun x _ => ?_)
      rw [ind_of_notMem (by simp), zero_mul]
    | insert b S hb ih =>
      have h1 := hstruct y (fun a => if a = b then (D y a)ᶜ else if a ∈ S then D y a else Set.univ)
        (fun a => by
          split_ifs
          · exact (hD y a).compl
          · exact hD y a
          · exact fun x => Iff.rfl)
      have h2 : ∀ x, ind {x | ∀ a ∈ insert b S, x ∈ D y a}ᶜ x =
          ind {x | ∀ a ∈ S, x ∈ D y a}ᶜ x +
          ind {x | ∀ a, x ∈ if a = b then (D y a)ᶜ else if a ∈ S then D y a else Set.univ} x := by
        intro x
        by_cases h3 : ∀ a ∈ S, x ∈ D y a
        · rw [ind_of_notMem (A := {x | ∀ a ∈ S, x ∈ D y a}ᶜ) (fun h => h h3), zero_add]
          refine ind_congr ⟨fun h4 a => ?_, fun h4 h5 => ?_⟩
          · split_ifs with h5 h6
            · subst h5
              exact fun h6 => h4 fun a' ha' => (mem_insert.1 ha').elim (fun h => h ▸ h6) (h3 a')
            · exact h3 a h6
            · trivial
          · have h6 := h4 b
            rw [ite_eq_left rfl] at h6
            exact h6 (h5 b (mem_insert_self b S))
        · rw [ind_of_mem (A := {x | ∀ a ∈ S, x ∈ D y a}ᶜ) h3,
            ind_of_mem (A := {x | ∀ a ∈ insert b S, x ∈ D y a}ᶜ)
              fun h => h3 fun a ha => h a (mem_insert_of_mem ha), ind_of_notMem, add_zero]
          intro h4
          refine h3 fun a ha => ?_
          have h5 := h4 a
          rwa [ite_eq_right (by rintro rfl; exact hb ha), ite_eq_left ha] at h5
      simp only [h2, add_mul, sum_add_distrib]
      rw [card_insert_of_notMem hb]
      push_cast
      linarith
  -- count
  let P : Set (Idx m → Option α) := {x | ∀ j, x j ≠ none}
  have hPc : ∑ x, ind P x ≤ ε * T := by
    refine le_trans (le_of_eq ?_) hP
    have h1 : ∑ x, ind P x = ∑ x ∈ univ.image fun (w : Idx m → α) i => some (w i), (1 : ℝ) := by
      rw [← sum_subset (subset_univ (univ.image fun (w : Idx m → α) i => some (w i)))]
      · refine sum_congr rfl fun x hx => ind_of_mem ?_
        obtain ⟨w, -, rfl⟩ := mem_image.1 hx
        exact fun j => by simp
      · refine fun x _ hx => ind_of_notMem fun h => hx (mem_image.2
          ⟨fun i => (x i).get (Option.isSome_iff_ne_none.2 (h i)), mem_univ _, ?_⟩)
        funext i; simp
    rw [h1, sum_const, nsmul_eq_mul, mul_one, card_image_of_injective, card_univ]
    exact fun w w' h => funext fun i => Option.some.inj (congrFun h i)
  let Q : (κ → Option α) → Set (Idx m → Option α) := fun y => {x | ∀ a ∈ univ, x ∈ D y a}
  have hpt : ∀ y, ∑ x, ind (F y) x + (δ + γ) * ∑ x, ind (Q y) x ≤
      (δ + γ) * T + (Fintype.card α + 1) * (ε * T) := by
    intro y
    have h1 : ∑ x, ind (Q y)ᶜ x * f y x ≤ Fintype.card α * (ε * T) := by
      have := hcompl y univ
      rwa [card_univ] at this
    have h2 : ∀ x, ind (F y) x + (δ + γ) * ind (Q y) x ≤
        (δ + γ) + ind (Q y)ᶜ x * f y x + ind P x := by
      intro x
      by_cases hx : x ∈ Q y
      · rw [ind_of_mem hx, ind_of_notMem (A := (Q y)ᶜ) (fun h => h hx)]
        have : ind (F y) x ≤ ind P x :=
          ind_mono fun h => hmiss y x h fun a => hx a (mem_univ a)
        linarith
      · rw [ind_of_notMem hx, ind_of_mem (A := (Q y)ᶜ) hx]
        have := ind_nonneg P x
        simp only [f]
        linarith
    have h3 := sum_le_sum fun x (_ : x ∈ univ) => h2 x
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
      card_univ, ← hT] at h3
    linarith
  have h1 := sum_le_sum fun y (_ : y ∈ univ) => hpt y
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ, ← hK, sum_comm,
    sum_comm (f := fun y x => ind (Q y) x)] at h1
  have h2 : (δ - 2 * γ) * K * T ≤ ∑ x, ∑ y, ind (F y) x := by
    have h3 := sum_le_sum fun x (_ : x ∈ univ) => hA (W x)
    rw [sum_const, nsmul_eq_mul, card_univ, ← hT, mul_comm] at h3
    exact h3
  have h3 : θ * K * (T - ε * T) ≤ ∑ x, ∑ y, ind (Q y) x := by
    have h4 : ∀ x : Idx m → Option α, θ * K - θ * K * ind P x ≤ ∑ y, ind (Q y) x := by
      intro x
      by_cases hx : x ∈ P
      · rw [ind_of_mem hx]
        have : 0 ≤ ∑ y, ind (Q y) x := sum_nonneg fun y _ => ind_nonneg _ _
        linarith
      · rw [ind_of_notMem hx, mul_zero, sub_zero]
        refine (hgood x ?_).trans (sum_le_sum fun y _ => le_of_eq (ind_congr ?_))
        · by_contra h
          exact hx fun j hj => h ⟨j, hj⟩
        · exact ⟨fun h a _ => h a, fun h a => h a (mem_univ a)⟩
    have h5 := sum_le_sum fun x (_ : x ∈ univ) => h4 x
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, ← hT, ← mul_sum] at h5
    have h6 := mul_le_mul_of_nonneg_left hPc (mul_pos hθ hK0).le
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ δ + γ by positivity)
  have hKT : 0 < K * T := mul_pos hK0 hT0
  have h5 : (δ - 2 * γ + (δ + γ) * θ * (1 - ε)) * (K * T) ≤
      (δ + γ + (Fintype.card α + 1) * ε) * (K * T) := by linarith
  have h6 := le_of_mul_le_mul_right h5 hKT
  have hε1 : 0 < 1 - ε := by
    by_contra! h
    have h7 : δ * θ * (1 - ε) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    have : 0 ≤ (Fintype.card α + 1 : ℝ) * ε := by positivity
    linarith
  have h7 : 0 ≤ γ * (θ * (1 - ε)) := by positivity
  linarith

theorem exists_pow_ratio (α : Type) [Fintype α] {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m, M ≤ m →
      (Fintype.card (Idx m → α) : ℝ) ≤ ε * Fintype.card (Idx m → Option α) := by
  have hk : (0 : ℝ) ≤ Fintype.card α := Nat.cast_nonneg _
  have hr : (Fintype.card α : ℝ) / (Fintype.card α + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε hr
  refine ⟨M, fun m hm => ?_⟩
  have h1 := (pow_le_pow_of_le_one (by positivity) hr.le hm).trans hM.le
  rw [div_pow, div_le_iff₀ (by positivity)] at h1
  simpa [Fintype.card_fun] using h1

/-- The density increment: the critical density can be lowered. -/
theorem density_step {α : Type} [Fintype α] [Nonempty α] (h : DHJ α) {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ : ℝ, 0 < γ ∧ (DHJAt (Option α) (δ + γ) → DHJAt (Option α) (δ - γ)) := by
  obtain ⟨m₀, hm₀⟩ := h (δ / 2 / 2) (by positivity)
  set θ : ℝ := δ / 2 / 2 / (Fintype.card (Line α (Idx m₀)) + 1) with hθdef
  have hθ : 0 < θ := by positivity
  have hk : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  set γ : ℝ := min (δ / 4) (δ * θ / 16) with hγdef
  have hγ : 0 < γ := by positivity
  set ε : ℝ := min (1 / 2) (δ * θ / (16 * (Fintype.card α + 1))) with hεdef
  have hε : 0 < ε := by positivity
  refine ⟨γ, hγ, fun ⟨d, hd⟩ => ?_⟩
  obtain ⟨m₁, hm₁⟩ := covers_inter h univ d hε
  obtain ⟨m₂, hm₂⟩ := exists_pow_ratio α hε
  set m := m₀ + m₁ + m₂ with hm
  obtain ⟨μ, _, hμ⟩ := graham_rothschild (α := α) m Prop
  have hc : (0 : ℝ) < Fintype.card (μ → Option α) := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨j, hj⟩ := exists_nat_gt ((1 - (δ - γ)) / (γ / Fintype.card (μ → Option α)))
  rw [div_lt_iff₀ (by positivity)] at hj
  refine ⟨(j + 1) * Fintype.card μ, fun ι _ hι A hA => ?_⟩
  by_contra hl
  obtain ⟨κ, _, A', hl', hA'⟩ := exists_stable (δ := δ - γ) μ hγ j ι hι A hl (δ - γ) le_rfl
    (by linarith) hA
  have hγ1 : γ ≤ δ / 4 := min_le_left _ _
  have hγ2 : γ ≤ δ * θ / 16 := min_le_right _ _
  have hε1 : ε ≤ 1 / 2 := min_le_left _ _
  have hε2 : (Fintype.card α + 1) * ε ≤ δ * θ / 16 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans (le_of_eq ?_)
    field_simp
  have h0 : 0 < δ * θ := by positivity
  refine no_stable (δ := δ) (γ := γ) (ε := ε) (θ := θ) (m₀ := m₀) (m := m) (d := d) hε.le hδ
    (by linarith) hθ hγ.le (fun B hB => hm₀ _ (by simp) B hB) ?_ (by omega) (hm₂ m (by omega))
    (fun E hE => hm₁ (Idx m) (by simp; omega) E hE) (fun A hA => hd _ (by simp) A hA) ?_ hμ hl'
    (fun t => ?_)
  · rw [hθdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  · nlinarith
  · have := hA' t
    rwa [show δ - γ - γ = δ - 2 * γ by ring] at this

theorem DHJ.option {α : Type} [Fintype α] [Nonempty α] (h : DHJ α) : DHJ (Option α) := by
  by_contra hcon
  obtain ⟨δ₁, hδ₁, hbad⟩ : ∃ δ, 0 < δ ∧ ¬ DHJAt (Option α) δ := by
    unfold DHJ at hcon
    push Not at hcon
    obtain ⟨δ, hδ, h1⟩ := hcon
    refine ⟨δ, hδ, ?_⟩
    unfold DHJAt
    push Not
    exact h1
  let S : Set ℝ := {δ | DHJAt (Option α) δ}
  have hup : ∀ δ ∈ S, ∀ δ', δ ≤ δ' → δ' ∈ S := by
    rintro δ ⟨N, hN⟩ δ' hle
    exact ⟨N, fun ι _ hι A hA => hN ι hι A (le_trans (by gcongr) hA)⟩
  have hlow : ∀ δ ∈ S, δ₁ ≤ δ := fun δ hδ => by
    by_contra! hlt
    exact hbad (hup δ hδ δ₁ hlt.le)
  have h2 : (2 : ℝ) ∈ S := by
    refine ⟨0, fun ι _ _ A hA => ?_⟩
    exfalso
    have hT : (0 : ℝ) < Fintype.card (ι → Option α) := Nat.cast_pos.2 Fintype.card_pos
    have h1 : ∑ x, ind A x ≤ Fintype.card (ι → Option α) :=
      (sum_le_sum fun x _ => ind_le_one _ _).trans (by simp)
    linarith
  have hpos : 0 < sInf S := lt_of_lt_of_le hδ₁ (le_csInf ⟨2, h2⟩ hlow)
  obtain ⟨γ, hγ, hstep⟩ := density_step h hpos
  obtain ⟨s, hs, hs'⟩ := exists_lt_of_csInf_lt ⟨2, h2⟩ (show sInf S < sInf S + γ by linarith)
  have h3 : sInf S - γ ∈ S := hstep (hup s hs _ hs'.le)
  have := csInf_le ⟨δ₁, hlow⟩ h3
  linarith

theorem DHJ.congr {α β : Type} [Fintype α] [Fintype β] (h : DHJ β) (e : α ≃ β) : DHJ α := by
  intro δ hδ
  obtain ⟨N, hN⟩ := h δ hδ
  refine ⟨N, fun ι _ hι A hA => ?_⟩
  obtain ⟨l, hl⟩ := hN ι hι {x | (fun i => e.symm (x i)) ∈ A} (by
    refine le_trans (le_of_eq ?_) (hA.trans (le_of_eq ?_))
    · simp [Fintype.card_congr e]
    · exact Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl ι) e) _ _ fun x =>
        ind_congr (by simp [Equiv.arrowCongr]))
  refine ⟨l.map e.symm, fun a => ?_⟩
  have h1 := hl (e a)
  have h2 : l.map e.symm a = e.symm ∘ l (e a) := by
    rw [← Line.map_apply, e.symm_apply_apply]
  rw [h2]
  exact h1

theorem DHJ.of_subsingleton {α : Type} [Fintype α] [Subsingleton α] : DHJ α := by
  refine fun δ hδ => ⟨1, fun ι _ hι A hA => ?_⟩
  have : Nonempty ι := Fintype.card_pos_iff.1 hι
  refine ⟨Line.diagonal α ι, fun a => ?_⟩
  have : Nonempty α := ⟨a⟩
  have hT : (0 : ℝ) < Fintype.card (ι → α) := Nat.cast_pos.2 Fintype.card_pos
  by_contra hcon
  rw [sum_eq_zero fun x _ => ind_of_notMem (by
    rwa [Subsingleton.elim x (Line.diagonal α ι a)])] at hA
  nlinarith

/-- **The density Hales–Jewett theorem** of Furstenberg and Katznelson: for every finite alphabet
`α` and `δ > 0`, every set of words of large length and density at least `δ` contains a
combinatorial line. -/
theorem density_hales_jewett (α : Type) [Fintype α] : DHJ α := by
  suffices h : ∀ k, DHJ (Fin k) from (h _).congr (Fintype.equivFin α)
  intro k
  induction k with
  | zero => exact DHJ.of_subsingleton
  | succ k ih =>
    rcases k with _ | k
    · have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
      exact DHJ.of_subsingleton
    · exact ih.option.congr (Fintype.equivOfCardEq (by simp))

end HindmanStraussDensityJ

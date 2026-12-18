import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! # Spanning hypercubes from the lists of even vertices

In the formulation of Erdős 1035, a cube edge changes exactly one bit.
We prove an exact Hall criterion on the unused vertices, given a placement
of the odd vertices. We also show that a uniform positive missing-density
bound for all sufficiently large dimensions suffices, even for arbitrary
finite vertex types. The construction of such placements is a separate input.
-/

noncomputable section
open scoped Classical
open Finset

namespace Erdos1035Spanning

abbrev Word (d : ℕ) := Fin d → Bool

variable {d : ℕ} {V : Type*}

def Edge (x y : Word d) : Prop := ∃! i, x i ≠ y i

def odd (x : Word d) : Prop := Odd (univ.filter fun i => x i).card

def Spans (d : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ e : Word d ≃ V, ∀ x y, Edge x y → G.Adj (e x) (e y)

private lemma edge_symm {x y : Word d} (h : Edge x y) : Edge y x := by
  obtain ⟨i, hi, h⟩ := h
  exact ⟨i, Ne.symm hi, fun j hj => h j (Ne.symm hj)⟩

private lemma different_parity {x y : Word d} (h : Edge x y) : odd x ↔ ¬ odd y := by
  obtain ⟨i, hi, h⟩ := h
  let X (z : Word d) := univ.filter fun j => z j
  have rest : (X x).erase i = (X y).erase i := by
    ext j
    by_cases e : j = i
    · subst j; simp
    have : x j = y j := Classical.byContradiction fun hj => e (h j hj)
    simp [X, this]
  have size (z : Word d) : (X z).card = ((X z).erase i).card + (z i).toNat := by
    cases e : z i
    · have out : i ∉ X z := by simp [X, e]
      rw [erase_eq_of_notMem out]; rfl
    · exact (card_erase_add_one (show i ∈ X z by simp [X, e])).symm
  change Odd (X x).card ↔ ¬ Odd (X y).card
  rw [size x, size y, rest, Nat.odd_iff, Nat.odd_iff]
  cases hx : x i <;> cases hy : y i <;> simp_all only [Bool.toNat_true,
    Bool.toNat_false, ne_eq, not_true_eq_false] <;> omega

abbrev OddWord (d : ℕ) := {x : Word d // odd x}
abbrev EvenWord (d : ℕ) := {x : Word d // ¬ odd x}

variable [Fintype V]

def choices (G : SimpleGraph V) (f : OddWord d ↪ V) (y : EvenWord d) : Finset V :=
  univ.filter fun v => v ∉ Set.range f ∧ ∀ x : OddWord d, Edge x.val y.val → G.Adj (f x) v

def Feasible (d : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ f : OddWord d ↪ V, ∀ S : Finset (EvenWord d), S.card ≤ (S.biUnion (choices G f)).card

/-- Common-neighbor lists can be matched exactly when the cube spans. -/
theorem hall_iff (G : SimpleGraph V) (hv : Fintype.card V = 2 ^ d) :
    Feasible d G ↔ Spans d G := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨g, hg, h⟩ := (all_card_le_biUnion_card_iff_existsInjective' (choices G f)).mp hf
    have disj (x : OddWord d) (y : EvenWord d) : f x ≠ g y := by
      exact fun he => (mem_filter.mp (h y)).2.1 ⟨x, he⟩
    let a := fun x : Word d => if t : odd x then f ⟨x, t⟩ else g ⟨x, t⟩
    have inj : Function.Injective a := by
      intro x y he
      dsimp [a] at he
      split_ifs at he
      · exact congrArg Subtype.val (f.injective he)
      · exact (disj _ _ he).elim
      · exact (disj _ _ he.symm).elim
      · exact congrArg Subtype.val (hg he)
    have bij := (Fintype.bijective_iff_injective_and_card a).mpr
      ⟨inj, by simp [Word, hv]⟩
    refine ⟨Equiv.ofBijective a bij, ?_⟩
    intro x y e
    change G.Adj (a x) (a y)
    by_cases hx : odd x
    · have hy := (different_parity e).mp hx
      simp only [a, hx, hy, ↓reduceDIte]
      exact (mem_filter.mp (h ⟨y, hy⟩)).2.2 ⟨x, hx⟩ e
    · have hy := (different_parity (edge_symm e)).mpr hx
      simp only [a, hx, hy, ↓reduceDIte]
      exact ((mem_filter.mp (h ⟨x, hx⟩)).2.2 ⟨y, hy⟩ (edge_symm e)).symm
  · rintro ⟨e, h⟩
    let f : OddWord d ↪ V := ⟨fun x => e x, e.injective.comp Subtype.val_injective⟩
    refine ⟨f, (all_card_le_biUnion_card_iff_existsInjective' (choices G f)).mpr
      ⟨fun y => e y, e.injective.comp Subtype.val_injective, ?_⟩⟩
    intro y
    refine mem_filter.mpr ⟨mem_univ _, ?_, fun x => h _ _⟩
    rintro ⟨x, he⟩
    exact y.property ((e.injective (show e x.val = e y.val from he)) ▸ x.property)

def Dense (d : ℕ) (c : ℝ) (G : SimpleGraph V) : Prop :=
  ∀ v, (1 - c) * 2 ^ d < ((univ.filter fun w => G.Adj v w).card : ℝ)

/-- Uniformity on a tail suffices. Below the threshold the smaller chosen
constant forces degree strictly larger than the order minus one. -/
theorem all_dimensions (K : ℕ) (c : ℝ) (hc : 0 < c)
    (large : ∀ d ≥ K, ∀ (G : SimpleGraph (Fin (2 ^ d))), Dense d c G → Feasible d G) :
    ∃ b : ℝ, 0 < b ∧ ∀ d : ℕ, ∀ (U : Type*) [Fintype U], Fintype.card U = 2 ^ d →
      ∀ G : SimpleGraph U, Dense d b G → Spans d G := by
  let b := min c ((2 : ℝ) ^ K)⁻¹
  refine ⟨b, lt_min hc (by positivity), ?_⟩
  intro n U _ hU G hd
  let e : Fin (2 ^ n) ≃ U := Fintype.equivOfCardEq (by simp [hU])
  have deg (v : U) : (1 - b) * 2 ^ n < (G.degree v : ℝ) := by
    have eq : (univ.filter fun w => G.Adj v w) = G.neighborFinset v := by ext; simp
    have h := hd v
    rw [eq, G.card_neighborFinset_eq_degree] at h
    exact h
  by_cases hn : K ≤ n
  · have hi : Dense n c (G.comap e) := by
      intro v
      have eq : (univ.filter fun w => (G.comap e).Adj v w) =
          (G.comap e).neighborFinset v := by ext; simp
      erw [eq, SimpleGraph.card_neighborFinset_eq_degree, ((SimpleGraph.Iso.comap e G).degree_eq v).symm]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left _ _) _) (by
        positivity)) (deg (e v))
    obtain ⟨p, hp⟩ := (hall_iff _ (Fintype.card_fin _)).mp (large n hn _ hi)
    exact ⟨p.trans e, hp⟩
  · let v := e ⟨0, by positivity⟩
    have hdeg := G.degree_lt_card_verts v
    rw [hU] at hdeg
    have le : (G.degree v : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast hdeg
    have bound : b * 2 ^ n ≤ 1 := by
      calc
        _ ≤ ((2 : ℝ) ^ K)⁻¹ * 2 ^ K := mul_le_mul (min_le_right _ _)
          (pow_le_pow_right₀ (by norm_num) (le_of_not_ge hn)) (by positivity) (by positivity)
        _ = _ := inv_mul_cancel₀ (by positivity)
    have := deg v
    exfalso
    linarith

end Erdos1035Spanning

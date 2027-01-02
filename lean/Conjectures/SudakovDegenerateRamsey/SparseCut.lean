import Conjectures.SudakovDegenerateRamsey.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp

/-!
# The sparse-cut recursion

In a two-coloured complete host we find a large set that is dense between all large disjoint pairs
of subsets in both colours, or a family of disjoint sets with very few edges of one colour between
any two of them. In the second case we clean the family, so that every vertex is joined in the other
colour to almost all of every other set.
-/

namespace SudakovDegenerateRamsey

open Finset SimpleGraph

open scoped Classical

noncomputable section

variable {V : Type*}

/-- Any two disjoint subsets of `S` of size at least `ε |S|` have edge density at least `p`. -/
def Dense (K : SimpleGraph V) (ε p : ℝ) (S : Finset V) : Prop :=
  ∀ X ⊆ S, ∀ Y ⊆ S, Disjoint X Y → ε * #S ≤ #X → ε * #S ≤ #Y →
    p * #X * #Y ≤ ∑ x ∈ X, (#(nb K x Y) : ℝ)

/-- There are `k` pairwise disjoint subsets of `U` of size at least `m₀`, with density of `K` at
most `δ` between any two of them. -/
def SparseFamily (K : SimpleGraph V) (U : Finset V) (m₀ δ : ℝ) (k : ℕ) : Prop :=
  ∃ F : Fin k → Finset V, (∀ i, F i ⊆ U ∧ m₀ ≤ #(F i)) ∧
    ∀ i j, i ≠ j → Disjoint (F i) (F j) ∧
      ∑ x ∈ F i, (#(nb K x (F j)) : ℝ) ≤ δ * #(F i) * #(F j)

lemma SparseFamily.mono {K : SimpleGraph V} {U U' : Finset V} {m₀ δ : ℝ} {k : ℕ}
    (h : SparseFamily K U m₀ δ k) (hU : U ⊆ U') : SparseFamily K U' m₀ δ k := by
  obtain ⟨F, h1, h2⟩ := h
  exact ⟨F, fun i => ⟨(h1 i).1.trans hU, (h1 i).2⟩, h2⟩

lemma markov_nb (K : SimpleGraph V) (Y Z : Finset V) (t : ℝ) :
    (#{y ∈ Y | t < #(nb K y Z)} : ℝ) * t ≤ ∑ y ∈ Y, (#(nb K y Z) : ℝ) := by
  rw [← nsmul_eq_mul, ← sum_const]
  exact (sum_le_sum fun y hy => (mem_filter.mp hy).2.le).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)

lemma sum_nb_comm_real (K : SimpleGraph V) (X Y : Finset V) :
    ∑ x ∈ X, (#(nb K x Y) : ℝ) = ∑ y ∈ Y, (#(nb K y X) : ℝ) := by
  exact_mod_cast sum_nb_comm K X Y

/-- One step of the recursion: joining a family inside `X` and a family inside the rest of `Y`. -/
lemma SparseFamily.join {K : SimpleGraph V} {X Y : Finset V} {m₀ δ : ℝ} {k : ℕ}
    (hXY : Disjoint X Y) (F : Fin k → Finset V) (hF : ∀ i, F i ⊆ X ∧ m₀ ≤ #(F i))
    (hF' : ∀ i j, i ≠ j → Disjoint (F i) (F j) ∧
      ∑ x ∈ F i, (#(nb K x (F j)) : ℝ) ≤ δ * #(F i) * #(F j))
    (hY : ∀ y ∈ Y, ∀ i, (#(nb K y (F i)) : ℝ) ≤ δ * #(F i))
    (hG : SparseFamily K Y m₀ δ k) : SparseFamily K (X ∪ Y) m₀ δ (k + k) := by
  obtain ⟨F', h1, h2⟩ := hG
  have hcross : ∀ i j, ∑ x ∈ F' j, (#(nb K x (F i)) : ℝ) ≤ δ * #(F' j) * #(F i) := by
    intro i j
    refine (sum_le_sum fun y hy => hY y ((h1 j).1 hy) i).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul]; ring
  have hd : ∀ i j, Disjoint (F i) (F' j) := fun i j =>
    disjoint_of_subset_left (hF i).1 (disjoint_of_subset_right (h1 j).1 hXY)
  refine ⟨fun i => Sum.elim F F' (finSumFinEquiv.symm i), fun i => ?_, fun i j hij => ?_⟩
  · dsimp only
    rcases finSumFinEquiv.symm i with i | i
    · exact ⟨(hF i).1.trans subset_union_left, (hF i).2⟩
    · exact ⟨(h1 i).1.trans subset_union_right, (h1 i).2⟩
  · dsimp only
    have hij' : finSumFinEquiv.symm i ≠ finSumFinEquiv.symm j := fun h => hij (by simpa using h)
    rcases h3 : finSumFinEquiv.symm i with i' | i' <;> rcases h4 : finSumFinEquiv.symm j with j' | j'
    · exact hF' i' j' fun h => hij' (by rw [h3, h4, h])
    · refine ⟨hd i' j', ?_⟩
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [sum_nb_comm_real]; exact (hcross i' j').trans (le_of_eq (by ring))
    · exact ⟨(hd j' i').symm, hcross j' i'⟩
    · exact h2 i' j' fun h => hij' (by rw [h3, h4, h])

/-- **Sparse-cut lemma.** The exponents `e c` are at most `h`. A set of size at least
`(2/ε)^(e true + e false) m₀` contains a set of size at least `m₀` that is dense in both colours, or
for some colour `c` a family of `2^(e c)` disjoint sets of size at least `m₀` with density of colour
`c` at most `4 · 2^h p` between any two of them. -/
theorem sparse_cut (G : SimpleGraph V) {ε p m₀ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hm : 1 ≤ m₀) (h : ℕ) : ∀ n : ℕ, ∀ e : Bool → ℕ, (∀ c, e c ≤ h) → e true + e false = n →
    ∀ U : Finset V, (2 / ε) ^ n * m₀ ≤ #U →
      (∃ S ⊆ U, m₀ ≤ #S ∧ ∀ c, Dense (hue G c) ε p S) ∨
        ∃ c, SparseFamily (hue G c) U m₀ (4 * 2 ^ h * p) (2 ^ e c) := by
  have h2ε : 1 ≤ 2 / ε := by rw [le_div_iff₀ hε]; linarith
  intro n
  induction n with
  | zero =>
    intro e _ hn U hU
    right
    refine ⟨true, ?_⟩
    have : e true = 0 := by omega
    rw [this, pow_zero]
    exact ⟨fun _ => U, fun _ => ⟨Subset.rfl, by simpa using hU⟩, fun i j hij =>
      absurd (Subsingleton.elim i j) hij⟩
  | succ n ih =>
    intro e he hn U hU
    have hU1 : m₀ ≤ #U := le_trans (by nlinarith [one_le_pow₀ h2ε (n := n + 1)]) hU
    by_cases h0 : ∃ c, e c = 0
    · obtain ⟨c, hc⟩ := h0
      right
      refine ⟨c, ?_⟩
      rw [hc, pow_zero]
      exact ⟨fun _ => U, fun _ => ⟨Subset.rfl, hU1⟩, fun i j hij =>
        absurd (Subsingleton.elim i j) hij⟩
    push Not at h0
    by_cases hdense : ∀ c, Dense (hue G c) ε p U
    · exact .inl ⟨U, Subset.rfl, hU1, hdense⟩
    push Not at hdense
    obtain ⟨c, hc⟩ := hdense
    unfold Dense at hc
    push Not at hc
    obtain ⟨X, hXU, Y, hYU, hXY, hX, hY, hlt⟩ := hc
    set K := hue G c
    have hUpos : (0 : ℝ) < #U := by linarith
    have hXpos : (0 : ℝ) < #X := lt_of_lt_of_le (by positivity) hX
    have hYpos : (0 : ℝ) < #Y := lt_of_lt_of_le (by positivity) hY
    have hp : 0 < p := by
      by_contra hp
      push Not at hp
      have : 0 ≤ ∑ x ∈ X, (#(nb K x Y) : ℝ) := sum_nonneg fun _ _ => by positivity
      have h3 : p * (#X * #Y) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hp (by positivity)
      linarith
    have hsize : (2 / ε) ^ n * m₀ ≤ ε * #U / 2 := by
      rw [pow_succ] at hU
      have : (2 / ε) ^ n * m₀ = ((2 / ε) ^ n * (2 / ε) * m₀) * (ε / 2) := by field_simp
      rw [this]
      nlinarith
    set e' := Function.update e c (e c - 1)
    have he' : ∀ b, e' b ≤ h := fun b => by
      by_cases hb : b = c
      · subst hb; simp only [e', Function.update_self]; have := he b; omega
      · simp only [e', Function.update_of_ne hb]; exact he b
    have hn' : e' true + e' false = n := by
      have := h0 c
      cases c <;> simp [e'] <;> omega
    have hother : ∀ b, b ≠ c → e' b = e b := fun b hb => by simp [e', hb]
    have hself : e' c = e c - 1 := by simp [e']
    set X' := {x ∈ X | ¬ 2 * p * #Y < #(nb K x Y)}
    have hX' : ε * #U / 2 ≤ #X' := by
      have h1 := markov_nb K X Y (2 * p * #Y)
      have h2 : (#{x ∈ X | 2 * p * #Y < #(nb K x Y)} : ℝ) + #X' = #X := by
        exact_mod_cast card_filter_add_card_filter_not _
      have h3 : (#{x ∈ X | 2 * p * #Y < #(nb K x Y)} : ℝ) * 2 < #X := by
        have : (#{x ∈ X | 2 * p * #Y < #(nb K x Y)} : ℝ) * 2 * (p * #Y) < #X * (p * #Y) := by
          linarith
        exact lt_of_mul_lt_mul_right this (by positivity)
      linarith
    rcases ih e' he' hn' X' (hsize.trans hX') with ⟨S, hS, hS'⟩ | ⟨b, hb⟩
    · exact .inl ⟨S, hS.trans ((filter_subset _ _).trans hXU), hS'⟩
    by_cases hbc : b = c
    swap
    · rw [hother b hbc] at hb
      exact .inr ⟨b, hb.mono ((filter_subset _ _).trans hXU)⟩
    subst hbc
    rw [hself] at hb
    obtain ⟨F, hF1, hF2⟩ := hb
    set δ := 4 * 2 ^ h * p
    have hδ : 0 < δ := by positivity
    set Y' := {y ∈ Y | ∀ i, (#(nb K y (F i)) : ℝ) ≤ δ * #(F i)}
    have hFpos : ∀ i, (0 : ℝ) < #(F i) := fun i => by linarith [(hF1 i).2]
    have hbad : ∀ i, (#{y ∈ Y | δ * #(F i) < #(nb K y (F i))} : ℝ) ≤ #Y / (2 * 2 ^ h) := by
      intro i
      have h1 := markov_nb K Y (F i) (δ * #(F i))
      rw [sum_nb_comm_real] at h1
      have h2 : ∑ x ∈ F i, (#(nb K x Y) : ℝ) ≤ #(F i) * (2 * p * #Y) := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun x hx => not_lt.mp (mem_filter.mp ((hF1 i).1 hx)).2
      rw [le_div_iff₀ (by positivity)]
      have h3 : (#{y ∈ Y | δ * #(F i) < #(nb K y (F i))} : ℝ) * (2 * 2 ^ h) * (2 * p * #(F i)) ≤
          #Y * (2 * p * #(F i)) := by
        calc _ = (#{y ∈ Y | δ * #(F i) < #(nb K y (F i))} : ℝ) * (δ * #(F i)) := by
              simp only [δ]; ring
          _ ≤ _ := h1.trans (h2.trans (le_of_eq (by ring)))
      exact le_of_mul_le_mul_right h3 (by have := hFpos i; positivity)
    have hY' : ε * #U / 2 ≤ #Y' := by
      have h1 : Y ⊆ Y' ∪ univ.biUnion fun i => {y ∈ Y | δ * #(F i) < #(nb K y (F i))} := by
        intro y hy
        by_cases h : ∀ i, (#(nb K y (F i)) : ℝ) ≤ δ * #(F i)
        · exact mem_union_left _ (mem_filter.mpr ⟨hy, h⟩)
        · push Not at h
          obtain ⟨i, hi⟩ := h
          exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hy, hi⟩⟩)
      have h2 : (#Y : ℝ) ≤ #Y' + ∑ i, (#{y ∈ Y | δ * #(F i) < #(nb K y (F i))} : ℝ) := by
        exact_mod_cast (card_le_card h1).trans
          ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
      have h3 : ∑ i, (#{y ∈ Y | δ * #(F i) < #(nb K y (F i))} : ℝ) ≤ #Y / 2 := by
        refine (sum_le_sum fun i _ => hbad i).trans ?_
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h4 : ((2 ^ (e b - 1) : ℕ) : ℝ) ≤ 2 ^ h := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by have := he b; omega)
        calc _ ≤ (2 : ℝ) ^ h * (#Y / (2 * 2 ^ h)) := by gcongr
          _ = _ := by field_simp
      linarith
    rcases ih e' he' hn' Y' (hsize.trans hY') with ⟨S, hS, hS'⟩ | ⟨b', hb'⟩
    · exact .inl ⟨S, hS.trans ((filter_subset _ _).trans hYU), hS'⟩
    by_cases hbc : b' = b
    swap
    · rw [hother b' hbc] at hb'
      exact .inr ⟨b', hb'.mono ((filter_subset _ _).trans hYU)⟩
    subst hbc
    rw [hself] at hb'
    right
    refine ⟨b', ?_⟩
    have hpow : 2 ^ e b' = 2 ^ (e b' - 1) + 2 ^ (e b' - 1) := by
      rw [← two_mul, ← pow_succ']; congr 1; have := h0 b'; omega
    rw [hpow]
    refine (SparseFamily.join ?_ F hF1 hF2 (fun y hy => (mem_filter.mp hy).2) hb').mono
      (union_subset ((filter_subset _ _).trans hXU) ((filter_subset _ _).trans hYU))
    exact disjoint_of_subset_left (filter_subset _ _)
      (disjoint_of_subset_right (filter_subset _ _) hXY)

/-- Cleaning a family: half of each set can be kept so that every remaining vertex has few
neighbours of colour `c` in every other set, and is joined in the other colour to all the rest. -/
lemma clean_family {G : SimpleGraph V} {c : Bool} {U : Finset V} {m₀ δ η : ℝ} {k q : ℕ}
    (hm : 0 < m₀) (hη : 0 < η) (hF : SparseFamily (hue G c) U m₀ δ k) (hqk : q ≤ k)
    (hq : q * δ ≤ η / 2) :
    ∃ A : Fin q → Finset V, (∀ i, A i ⊆ U ∧ m₀ / 2 ≤ #(A i)) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      ∀ i j, i ≠ j → ∀ x ∈ A i, (#(A j) : ℝ) - #(nb (hue G !c) x (A j)) ≤ 2 * η * #(A j) := by
  obtain ⟨F₀, h1, h2⟩ := hF
  let F : Fin q → Finset V := fun i => F₀ (Fin.castLE hqk i)
  have hne : ∀ i j : Fin q, i ≠ j → Fin.castLE hqk i ≠ Fin.castLE hqk j := fun i j h h' =>
    h (Fin.castLE_injective hqk h')
  have hFpos : ∀ i, (0 : ℝ) < #(F i) := fun i => lt_of_lt_of_le hm (h1 _).2
  let A : Fin q → Finset V := fun i =>
    {x ∈ F i | ∀ j, i ≠ j → (#(nb (hue G c) x (F j)) : ℝ) ≤ η * #(F j)}
  have hA : ∀ i, (#(F i) : ℝ) / 2 ≤ #(A i) := by
    intro i
    have h3 : F i ⊆ A i ∪ ({j | i ≠ j} : Finset (Fin q)).biUnion fun j =>
        {x ∈ F i | η * #(F j) < #(nb (hue G c) x (F j))} := by
      intro x hx
      by_cases h : ∀ j, i ≠ j → (#(nb (hue G c) x (F j)) : ℝ) ≤ η * #(F j)
      · exact mem_union_left _ (mem_filter.mpr ⟨hx, h⟩)
      · push Not at h
        obtain ⟨j, hij, hj⟩ := h
        exact mem_union_right _ (mem_biUnion.mpr ⟨j, by simp [hij], mem_filter.mpr ⟨hx, hj⟩⟩)
    have h4 : (#(F i) : ℝ) ≤ #(A i) + ∑ j with i ≠ j,
        (#{x ∈ F i | η * #(F j) < #(nb (hue G c) x (F j))} : ℝ) := by
      exact_mod_cast (card_le_card h3).trans
        ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
    have h5 : ∀ j ∈ ({j | i ≠ j} : Finset (Fin q)),
        (#{x ∈ F i | η * #(F j) < #(nb (hue G c) x (F j))} : ℝ) ≤ δ / η * #(F i) := by
      intro j hj
      have h6 := markov_nb (hue G c) (F i) (F j) (η * #(F j))
      have h7 := h6.trans (h2 _ _ (hne i j (by simpa using hj))).2
      have h8 : (#{x ∈ F i | η * #(F j) < #(nb (hue G c) x (F j))} : ℝ) * η * #(F j) ≤
          δ * #(F i) * #(F j) := by linarith
      have h9 := le_of_mul_le_mul_right h8 (hFpos j)
      rw [div_mul_eq_mul_div, le_div_iff₀ hη]; exact h9
    have h6 : ∑ j with i ≠ j, (#{x ∈ F i | η * #(F j) < #(nb (hue G c) x (F j))} : ℝ) ≤
        #(F i) / 2 := by
      by_cases hδ : 0 ≤ δ
      · refine (sum_le_sum h5).trans ?_
        rw [sum_const, nsmul_eq_mul]
        have h7 : (#({j | i ≠ j} : Finset (Fin q)) : ℝ) ≤ q := by
          exact_mod_cast (card_le_univ _).trans (by simp)
        calc _ ≤ (q : ℝ) * (δ / η * #(F i)) := by gcongr
          _ = q * δ / η * #(F i) := by ring
          _ ≤ (η / 2) / η * #(F i) := by gcongr
          _ = _ := by field_simp
      · push Not at hδ
        refine (sum_nonpos fun j hj => (h5 j hj).trans ?_).trans (by positivity)
        exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hδ.le hη.le)
          (by positivity)
    linarith
  refine ⟨A, fun i => ⟨(filter_subset _ _).trans (h1 _).1, ?_⟩, fun i j hij => ?_,
    fun i j hij x hx => ?_⟩
  · have := (h1 (Fin.castLE hqk i)).2
    have h3 := hA i
    simp only [F] at h3; linarith
  · exact disjoint_of_subset_left (filter_subset _ _)
      (disjoint_of_subset_right (filter_subset _ _) (h2 _ _ (hne i j hij)).1)
  · have h3 : (#(nb (hue G c) x (A j)) : ℝ) ≤ η * #(F j) :=
      le_trans (by exact_mod_cast card_le_card (nb_mono _ _ (filter_subset _ _)))
        ((mem_filter.mp hx).2 j hij)
    have h4 : A j ⊆ nb (hue G !c) x (A j) ∪ nb (hue G c) x (A j) := by
      intro y hy
      have hxy : x ≠ y := by
        rintro rfl
        exact (disjoint_left.mp (h2 _ _ (hne i j hij)).1) (mem_filter.mp hx).1 (mem_filter.mp hy).1
      by_cases h : (hue G c).Adj x y
      · exact mem_union_right _ (mem_nb.mpr ⟨hy, h⟩)
      · exact mem_union_left _ (mem_nb.mpr ⟨hy, hue_cover G c hxy h⟩)
    have h5 : (#(A j) : ℝ) ≤ #(nb (hue G !c) x (A j)) + #(nb (hue G c) x (A j)) := by
      exact_mod_cast (card_le_card h4).trans (card_union_le _ _)
    have h6 := hA j
    nlinarith

end

end SudakovDegenerateRamsey

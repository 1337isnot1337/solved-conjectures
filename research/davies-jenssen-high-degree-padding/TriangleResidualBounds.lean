import TriangleResidualMoves
import TriangleFreeTenth

/-!
# Combining residual degree changes with thinning

Above the reference degree D, keep an explicit error term for the
sum of the excess degrees. A vertex is available at most half the time.
-/

open Finset SimpleGraph
open scoped Classical

namespace TriangleFreeIndependenceRatio.Moves
open Edge Thinning
noncomputable section

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def excess (G : SimpleGraph V) (D : ℕ) := ∑ v, ((adjList G v).card - D)

private lemma available_half (G : SimpleGraph V) (v : V) :
    2 * #((indepSets G).filter fun I => v ∈ avail G I) ≤ (indepSets G).card := by
  let A := (indepSets G).filter fun I => v ∈ avail G I
  have sub : A ∪ A.image (insert v) ⊆ indepSets G := by
    intro J hJ
    rcases mem_union.mp hJ with h|h
    · exact (mem_filter.mp h).1
    obtain ⟨I, hi, rfl⟩ := mem_image.mp h
    obtain ⟨a, b⟩ := mem_filter.mp hi
    rw [mem_indepSets] at a ⊢
    have c := (mem_avail.mp b).2
    intro x hx y hy
    rw [mem_insert] at hx hy
    rcases hx with rfl|hx <;> rcases hy with rfl|hy
    · exact G.irrefl
    · exact c y hy
    · exact fun h => c x hx h.symm
    · exact a x hx y hy
  have out (I) (hi : I ∈ A) := (mem_avail.mp (mem_filter.mp hi).2).1
  have dis : Disjoint A (A.image (insert v)) := by
    refine disjoint_left.mpr fun I hi h => ?_
    obtain ⟨J, _, rfl⟩ := mem_image.mp h
    exact out _ hi (mem_insert_self ..)
  have inj : Set.InjOn (insert v) (A : Set (Finset V)) := by
    intro I hi J hj h
    change insert v I = insert v J at h
    simpa only [erase_insert (out I hi), erase_insert (out J hj)] using
      congrArg (fun S : Finset V => S.erase v) h
  have h := card_le_card sub
  rw [card_union_of_disjoint dis, card_image_of_injOn inj, ← two_mul] at h
  exact h

private lemma excess_mass (G : SimpleGraph V) (D : ℕ) :
    2 * (∑ I ∈ indepSets G, ∑ v ∈ avail G I, ((adjList G v).card - D)) ≤
      (indepSets G).card * excess G D := by
  rw [sum_comm' (t' := (univ : Finset V))
    (s' := fun v => (indepSets G).filter fun I => v ∈ avail G I) (by intro I v; simp)]
  unfold excess
  simp only [mul_sum, sum_const, smul_eq_mul, ← mul_assoc]
  exact sum_le_sum fun v _ => Nat.mul_le_mul_right _ (available_half G v)

def sendCost (w : ℕ → ℕ) (d : ℕ) : ℕ := d * branches d * w (d - 1)
def room (w : ℕ → ℕ) (D d : ℕ) : ℕ := (D - d) * w d

def tally (G : SimpleGraph V) (p : ℕ → ℕ) :=
  ∑ I ∈ indepSets G, ∑ v ∈ avail G I, p (nbr G I v).card

private lemma weighted (ht : G.CliqueFree 3) (D : ℕ) (w : ℕ → ℕ) (hw : Antitone w) :
    2 * tally G (sendCost w) ≤
      2 * tally G (room w D) + w 0 * (indepSets G).card * excess G D := by
  have a : tally G (sendCost w) ≤ tally G (room w D) +
      w 0 * (∑ I ∈ indepSets G, ∑ v ∈ avail G I, ((adjList G v).card - D)) := by
    refine (transport ht w hw).trans ?_
    unfold tally
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun I _ => sum_le_sum fun v _ => ?_
    let k := (adjList G v).card
    let r := (nbr G I v).card
    have le : k - r ≤ D - r + (k - D) := by omega
    refine (Nat.mul_le_mul_right (w r) le).trans ?_
    rw [add_mul, mul_comm (k - D)]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hw (Nat.zero_le r))) _
  have b := Nat.mul_le_mul_left (w 0) (excess_mass G D)
  nlinarith only [a, b]

/-- A sufficient scalar test using a decreasing weight and a fixed reference degree. -/
def test (D : ℕ) (w : ℕ → ℕ) (A B : ℚ) (d : ℕ) : Prop :=
  2600000 * x + 2*A + 100000 * (d * price d) + 2 * (room w D d : ℚ) <
    1200000 * (x + z^d) + 2*B * (2:ℚ)^d + 2 * (sendCost w d : ℚ)

private lemma aggregate [Nonempty V] (ht : G.CliqueFree 3) {D : ℕ} {w : ℕ → ℕ} {A B : ℚ}
    (h : ∀ d, test D w A B d) :
    (2600000*x + 2*A) * mass G + 100000 * cost G + 2 * (tally G (room w D) : ℚ) <
      1200000 * vertices G + 2*B * ((indepSets G).card * (Fintype.card V : ℚ) - mass G) +
      2 * (tally G (sendCost w) : ℚ) := by
  have hm : mass G = ∑ K ∈ indepSets G, ∑ _v ∈ avail G K, (1:ℚ) := by
    simp only [mass, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (sum_card_avail (G := G)).symm
  rw [← sum_twos ht, hm, vertices, cost]
  simp only [tally, Nat.cast_sum, mul_sum, mul_one, ← sum_add_distrib]
  unfold test at h
  obtain ⟨I, hi, v, hv, _⟩ := exists_low_degree ht
  exact sum_lt_sum (fun K _ => sum_le_sum fun u _ => (h (nbr G K u).card).le)
    ⟨I, hi, sum_lt_sum (fun u _ => (h (nbr G I u).card).le)
      ⟨v, hv, h (nbr G I v).card⟩⟩

theorem criterion [Nonempty V] (ht : G.CliqueFree 3) {D : ℕ} {w : ℕ → ℕ} {A B : ℚ}
    (hw : Antitone w) (h : ∀ d, test D w A B d) :
    2 * (1300000 + A + B) * meanIndepSize G <
      2600000 * (G.indepNum : ℚ) + 2*B * (Fintype.card V : ℚ) + w 0 * (excess G D : ℚ) := by
  have hN : (0:ℚ) < ((indepSets G).card : ℚ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨∅, empty_mem_indepSets⟩
  have hmean : meanIndepSize G = mass G / (indepSets G).card := by
    simp [meanIndepSize, mass]
  have lim : 2 * (tally G (sendCost w) : ℚ) ≤
      2 * (tally G (room w D) : ℚ) + w 0 * ((indepSets G).card : ℚ) * excess G D := by
    exact_mod_cast weighted ht D w hw
  rw [hmean, mul_div_assoc', div_lt_iff₀ hN]
  linarith only [residual_sum ht, aggregate ht h, lim]

end
end TriangleFreeIndependenceRatio.Moves

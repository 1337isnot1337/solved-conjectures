import WildSupportSteiner
import WildSupportCount
import WildTightFinish
import WildExchangeSharp

/-!
# Applying a bound on winning partitions to the two graph orders

The frame estimate is an explicit hypothesis. The certificate, its
probabilistic interpretation and the cycle analysis are separate checks.
-/

noncomputable section
namespace WildExchange.Double.Density.Support
open Finset WildFour WildFour.Factorization.Rooted.Design
open scoped Classical

private theorem recover {X : Type*} {S : Finset (Layout X)}
    (h : 0 < partitionCount S) : S.Nonempty :=
  card_pos.mp (lt_of_lt_of_le h card_image_le)

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]
  (F : Factorization V C) (P : Layout V)

abbrev wins := partitionCount (winning F P)
abbrev starts := partitionCount (distant F P)

/-- Any positive lower bound gives both sharp graph values and a
partition with two isolated triples at exchange distance exactly two. -/
theorem at_both_orders {U : Type*} [Fintype U] [DecidableEq U] [DecidableEq C]
    (e : Option U ≃ V) (nu : Fintype.card U = 33) (root : P none = e none)
    (w : 0 < wins F P) :
    HasWildNumber F.colour 22 ∧
    HasWildNumber (fun x y => F.colour (e (some x)) (e (some y))) 22 ∧
    ∃ Q, distance_two F P Q ∧ guarded F Q univ := by
  have nv : Fintype.card V = 34 := by
    rw [← Fintype.card_congr e,Fintype.card_option,nu]
  have nc := colour_count F (P none) nv
  obtain ⟨R,m⟩ := recover w
  obtain ⟨r,b⟩ := (at_win _).mp m
  obtain ⟨x,y⟩ := sharp_both F e nu nc R (r.trans root) b
  have pos : 0 < starts F P := by
    have bound : wins F P ≤ 440 * starts F P := partitions F P
    omega
  obtain ⟨Q,m⟩ := recover pos
  exact ⟨x,y,Q,(at_two Q).mp m⟩

variable [DecidableEq C]

/-- The two certificate inequalities with denominators cleared.
The multiplier of the winning fraction is 137281 in ordinary units. -/
def Estimate : Prop :=
  let total := partitionCount (atRoot P)
  let m := (blocks F (P none)).card
  let d := hist F (P none) 2
  let g := (Tight.edges (tight F) univ).card
  (3213300 + 450*d)*total ≤ 1372810000*wins F P + (10000*m + 316*g)*total ∧
  (3655500 + 450*d)*total ≤ 1372810000*wins F P + (10000*m + 165*allSquares F)*total

omit [DecidableEq V] in
private theorem order (L : Layout V) : Fintype.card V = 34 := by
  rw [← Fintype.card_congr L]
  simp [Port,Block]

/-- Convert a margin, in units of 1/10000, to counts on both sides. -/
def Many (q : ℕ) : Prop :=
  q * 599606337852121600000 ≤ 1372810000 * wins F P ∧
  wins F P ≤ 440 * starts F P

theorem via_pairs (h : Estimate F P) {q : ℕ}
    (margin : q + 10000*(blocks F (P none)).card + 316*(Tight.edges (tight F) univ).card ≤
      3213300 + 450*hist F (P none) 2) : Many F P q := by
  have e := h.1
  rw [partition_count] at e
  have b := (Nat.mul_le_mul_right 599606337852121600000 margin).trans e
  rw [Nat.add_mul, Nat.add_mul, Nat.add_assoc] at b
  rw [Nat.add_mul (10000 * _) _ _] at b
  exact ⟨Nat.le_of_add_le_add_right b, partitions F P⟩

theorem via_squares (h : Estimate F P) {q : ℕ}
    (margin : q + 10000*(blocks F (P none)).card + 165*allSquares F ≤
      3655500 + 450*hist F (P none) 2) : Many F P q := by
  have e := h.2
  rw [partition_count] at e
  have b := (Nat.mul_le_mul_right 599606337852121600000 margin).trans e
  rw [Nat.add_mul, Nat.add_mul, Nat.add_assoc] at b
  rw [Nat.add_mul (10000 * _) _ _] at b
  exact ⟨Nat.le_of_add_le_add_right b, partitions F P⟩

/-- The first cutoff uses only the total number of colour pairs. -/
theorem direct (h : Estimate F P) (small : (blocks F (P none)).card ≤ 304) :
    2818059375894617 ≤ wins F P ∧ 6404680399761 ≤ starts F P := by
  have t : (Tight.edges (tight F) univ).card ≤ 528 := by
    unfold Tight.edges
    refine card_filter_le _ _ |>.trans ?_
    rw [card_powersetCard, card_univ, colour_count F (P none) (order P)]
    decide
  obtain ⟨x,y⟩ := via_pairs F P h (q := 6452) (by omega)
  omega

theorem small_support (h : Estimate F P)
    (small : (blocks F (P none)).card ≤ 309) :
    3752753589226061 ≤ wins F P ∧ 8528985430060 ≤ starts F P := by
  have t := (Tight.square_bound F (order P)).1
  obtain ⟨x,y⟩ := via_pairs F P h (q := 8592) (by omega)
  omega

theorem steiner (h : Estimate F P)
    (small : (blocks F (P none)).card = 176) :
    584660839444749934 ≤ wins F P ∧ 1328774635101705 ≤ starts F P := by
  have t := (Tight.square_bound F (order P)).1
  obtain ⟨x,y⟩ := via_pairs F P h (q := 1338592) (by omega)
  omega

theorem eight_changes (h : Estimate F P)
    (G : Factorization V C) (old : (blocks G (P none)).card = 176)
    (S : Finset C) (few : S.card ≤ 8) (keep : ∀ c ∉ S, F.mate c = G.mate c) :
    39742848532455510 ≤ wins F P ∧ 90324655755581 ≤ starts F P := by
  have t := (Tight.square_bound F (order P)).1
  have changed := redraw G (P none) F (order P) old S keep
  dsimp only at changed
  have bound : S.card * (S.card-1) ≤ 56 := Nat.mul_le_mul few (by omega : S.card-1 ≤ 7)
  obtain ⟨x,y⟩ := via_pairs F P h (q := 90992) (by omega)
  omega

include P in
/-- Choose the singleton if the full factorization has many squares.
Integrality of the number of blocks matters at the endpoint. -/
theorem free_root (large : 2610 ≤ allSquares F)
    (h : ∀ L : Layout V, Estimate F L) :
    ∃ L : Layout V, 965268323113315 ≤ wins F L ∧ 2193791643440 ≤ starts F L := by
  obtain ⟨z,hz,_⟩ := choose_root F (order P)
  let L := Equiv.swap (P none) z
  let Q : Layout V := P.trans L
  have eq : Q none = z := by simp [Q,L]
  have histo := histogram F z (order P)
  dsimp only at histo
  have cap := block_bounds F z (order P)
  have margin : 2210 + 10000*(blocks F (Q none)).card + 165*allSquares F ≤
      3655500 + 450*hist F (Q none) 2 := by
    rw [eq]
    by_cases e : 322 ≤ (blocks F z).card
    · have top : (blocks F z).card ≤ 322 := by omega
      have lim : allSquares F ≤ 2626 := by omega
      omega
    · omega
  obtain ⟨x,y⟩ := via_squares F Q (h Q) margin
  exact ⟨Q,by omega,by omega⟩

end WildExchange.Double.Density.Support

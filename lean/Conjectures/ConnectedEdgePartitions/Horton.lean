import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Tauto

/-!
# The Ellingham–Horton graph with 54 vertices has no Hamiltonian cycle

The graph is given by the list of its 81 edges. A set of edges is a function `x : ℕ → Bool` on
the edge numbers. `no_hamiltonian` says that no set of edges has exactly two edges at every
vertex except possibly vertex `0`, and at least one edge in every cut. The edge set of a
Hamiltonian cycle would be such a set.

The proof splits the vertices into the three pieces `0`–`15`, `16`–`33` and `34`–`53`, with two
edges between any two of them. Four decision
trees, two for the first piece and one for each of the others, are checked by the kernel.
-/

namespace ConnectedEdgePartitions.Horton

/-- First end of the edge with number `e`. -/
def eu (e : ℕ) : ℕ := 164857231569888841074193639425799313191265840222290210869052678255548668783168489649714877724399006129263236400665591399233920407041326726974275584 / 64 ^ e % 64

/-- Second end of the edge with number `e`. -/
def ev (e : ℕ) : ℕ := 168078095898868495095213174039049020171184411137022248220292845943615101709172913319511220583236912130155643068521456166063714824957822349634761409 / 64 ^ e % 64

/-- The three edges at the vertex `j`. -/
def inc (j k : ℕ) : ℕ := 146977230821899760544186347632393113112108930863938371338390412105404908394774949282375997323055353343971817293709268248583106046347481292901710636421367237082907275289191319028859001442053039990567883067823029582980939348171873470877873485989794034092212407797228805031420043588968609435061566394090050427225346341070415639819730714647101568 / 128 ^ (3 * j + k) % 128

/-- Exactly two edges of `x` at every vertex other than `0`. -/
def DegTwo (x : ℕ → Bool) : Prop :=
  ∀ j < 54, j ≠ 0 → (x (inc j 0)).toNat + (x (inc j 1)).toNat + (x (inc j 2)).toNat = 2

/-- Every cut of the graph contains an edge of `x`. -/
def CutEdge (x : ℕ → Bool) : Prop :=
  ∀ S : ℕ → Prop, (∃ j < 54, S j) → (∃ j < 54, ¬ S j) →
    ∃ e < 81, x e = true ∧ ¬ (S (eu e) ↔ S (ev e))

/-- Decision trees. `b e l r` asks whether the edge `e` is used, `v j` and `s S` are
contradictions at a vertex and at a cut, and `o S` is an outcome. -/
inductive Tree
  | b (e : ℕ) (l r : Tree)
  | v (j : ℕ)
  | s (S : ℕ)
  | o (S : ℕ)

/-- All edges with exactly one end in `S`, except those in `ex`, are in `f`. -/
def closed (ex : List ℕ) (f S : ℕ) : Bool :=
  (List.range 81).all fun e =>
    ex.contains e || (S.testBit (eu e) == S.testBit (ev e)) || f.testBit e

/-- The checker. The masks `t` and `f` record the used and the unused edges. -/
def check (G : ℕ → ℕ → ℕ → Bool) : Tree → ℕ → ℕ → Bool
  | .b e l r, t, f => check G l (t ||| 2 ^ e) f && check G r t (f ||| 2 ^ e)
  | .v j, t, f => decide (j < 54) && decide (j ≠ 0) &&
      ((t.testBit (inc j 0) && t.testBit (inc j 1) && t.testBit (inc j 2)) ||
        (f.testBit (inc j 0) && f.testBit (inc j 1)) ||
        (f.testBit (inc j 0) && f.testBit (inc j 2)) ||
        (f.testBit (inc j 1) && f.testBit (inc j 2)))
  | .s S, _, f => ((List.range 54).any fun j => S.testBit j) &&
      ((List.range 54).any fun j => !S.testBit j) && closed [] f S
  | .o S, t, f => G t f S

/-- `x` agrees with the two masks. -/
def Agree (x : ℕ → Bool) (t f : ℕ) : Prop :=
  (∀ e, t.testBit e = true → x e = true) ∧ ∀ e, f.testBit e = true → x e = false

theorem closed_spec {ex : List ℕ} {f S : ℕ} (h : closed ex f S = true) {e : ℕ} (he : e < 81)
    (hex : e ∉ ex) (hS : S.testBit (eu e) ≠ S.testBit (ev e)) : f.testBit e = true := by
  have := (List.all_eq_true.1 h) e (List.mem_range.2 he)
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at this
  tauto

theorem check_sound {x : ℕ → Bool} (hd : DegTwo x) (hc : CutEdge x) {G : ℕ → ℕ → ℕ → Bool} :
    ∀ (T : Tree) (t f : ℕ), Agree x t f → check G T t f = true →
      ∃ t f S, Agree x t f ∧ G t f S = true
  | .b e l r, t, f, ha, h => by
    simp only [check, Bool.and_eq_true] at h
    cases hx : x e
    · refine check_sound hd hc r t _ ⟨ha.1, fun e' he' => ?_⟩ h.2
      simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at he'
      rcases he' with he' | rfl
      · exact ha.2 e' he'
      · exact hx
    · refine check_sound hd hc l _ f ⟨fun e' he' => ?_, ha.2⟩ h.1
      simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at he'
      rcases he' with he' | rfl
      · exact ha.1 e' he'
      · exact hx
  | .v j, t, f, ha, h => by
    simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hj, h0⟩, h⟩ := h
    have := hd j hj h0
    rcases h with ((⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · rw [ha.1 _ h1, ha.1 _ h2, ha.1 _ h3] at this
      simp at this
    all_goals
      rw [ha.2 _ h1, ha.2 _ h2] at this
      have h3 := Bool.toNat_le (x (inc j 0))
      have h4 := Bool.toNat_le (x (inc j 1))
      have h5 := Bool.toNat_le (x (inc j 2))
      simp only [Bool.toNat_false] at this
      omega
  | .s S, t, f, ha, h => by
    simp only [check, Bool.and_eq_true, List.any_eq_true, List.mem_range] at h
    obtain ⟨⟨h1, j, hj, h2⟩, h3⟩ := h
    obtain ⟨e, he, hxe, hS⟩ := hc (fun j => S.testBit j = true) h1 ⟨j, hj, by simpa using h2⟩
    have := ha.2 e (closed_spec h3 he (by simp) fun h => hS (by rw [h]))
    simp [hxe] at this
  | .o S, t, f, ha, h => ⟨t, f, S, ha, h⟩

/-- The outcomes for a piece with outer edges `a b c d` and outer vertices `p q` of `a b`. If
all four edges are used, there is a set that contains `p` and `q`, no end of `c` or `d`, and
is left by no used edge other than `a` and `b`. -/
def outcome (a b c d p q t f S : ℕ) : Bool :=
  (f.testBit a && f.testBit b && f.testBit c && f.testBit d) ||
  (f.testBit a && f.testBit b && t.testBit c && t.testBit d) ||
  (f.testBit a && t.testBit b && t.testBit c && f.testBit d) ||
  (t.testBit a && f.testBit b && f.testBit c && t.testBit d) ||
  (t.testBit a && t.testBit b && t.testBit c && t.testBit d &&
    S.testBit p && S.testBit q && !S.testBit 32 && !S.testBit 33 && !S.testBit 52 &&
    !S.testBit 53 && closed [a, b] f S)

/-- The first middle piece may also have exactly its edges `a` and `b`. -/
def outcome' (a b c d p q t f S : ℕ) : Bool :=
  (t.testBit a && t.testBit b && f.testBit c && f.testBit d) || outcome a b c d p q t f S

section
open Tree

def tree0a : Tree :=
  (b 17 (b 18 (b 23 (b 25 (b 11 (b 13 (v 6) (b 15 (b 16 (b 8 (v 8) (b 5 (b 7 (b 0 (b 3 (v 1) (b 6
  (b 22 (v 13) (b 21 (b 1 (b 20 (v 11) (b 12 (b 9 (v 5) (b 10 (b 2 (v 15) (s 57372)) (v 4))) (v
  10))) (b 20 (b 12 (v 10) (s 8064)) (v 11))) (v 12))) (v 2))) (b 3 (b 6 (v 2) (b 22 (b 21 (v 12)
  (b 1 (b 20 (b 12 (v 10) (b 9 (b 10 (v 4) (s 65409)) (v 5))) (v 11)) (v 11))) (v 13))) (v 1))) (v
  3)) (v 3))) (v 7)) (v 7))) (b 9 (b 12 (b 13 (b 20 (v 10) (b 1 (b 21 (b 6 (b 22 (v 13) (b 16 (b
  15 (v 7) (b 8 (b 0 (b 3 (v 1) (b 5 (b 7 (v 3) (b 10 (b 2 (v 15) (s 59196)) (v 4))) (v 2))) (b 3
  (b 5 (v 2) (b 7 (b 10 (v 4) (s 1848)) (v 3))) (v 1))) (v 8))) (v 12))) (b 3 (b 0 (v 1) (b 5 (b
  22 (b 16 (v 12) (b 15 (b 8 (v 8) (b 7 (b 10 (v 4) (s 63489)) (v 3))) (v 7))) (v 13)) (v 2))) (v
  2))) (v 11)) (v 11))) (v 6)) (v 5)) (v 5))) (v 14)) (v 14)) (v 9)) (v 9))

def tree0b : Tree :=
  (b 0 (b 3 (b 11 (b 13 (b 17 (b 18 (v 9) (b 12 (b 9 (v 5) (b 7 (b 10 (b 20 (b 5 (b 6 (v 2) (b 8
  (v 3) (b 15 (b 16 (v 7) (b 21 (b 1 (v 11) (b 22 (b 23 (b 25 (v 14) (s 32799)) (v 13)) (v 12)))
  (v 12))) (v 8)))) (b 6 (b 8 (b 15 (v 8) (b 16 (b 1 (b 21 (v 11) (b 22 (b 23 (v 13) (b 25 (b 2 (v
  15) (s 15591)) (v 14))) (v 12))) (b 21 (b 22 (v 12) (s 7392)) (v 11))) (v 7))) (v 3)) (v 2))) (v
  10)) (v 4)) (v 4))) (v 10))) (b 8 (b 15 (b 16 (v 7) (b 18 (b 21 (b 22 (b 5 (b 6 (v 2) (b 7 (v 3)
  (b 9 (b 10 (b 12 (v 5) (b 20 (b 1 (v 11) (b 23 (b 25 (v 14) (s 33279)) (v 13))) (v 10))) (v 4))
  (v 4)))) (b 6 (b 7 (b 23 (v 13) (b 25 (b 1 (b 20 (v 11) (b 12 (b 9 (v 5) (b 10 (b 2 (v 15) (s
  14343)) (v 4))) (v 10))) (b 20 (b 12 (v 10) (b 9 (b 10 (v 4) (s 504)) (v 5))) (v 11))) (v 14)))
  (v 3)) (v 2))) (v 12)) (v 12)) (v 9))) (v 8)) (v 8))) (v 6)) (v 6)) (v 1)) (v 1))

set_option maxRecDepth 4000 in
def tree1 : Tree :=
  (b 14 (b 19 (b 51 (b 52 (b 30 (b 42 (v 29) (b 32 (b 39 (b 38 (b 49 (v 33) (b 40 (b 41 (v 22) (b
  48 (b 28 (b 50 (b 26 (b 27 (v 16) (b 29 (v 17) (b 37 (b 43 (b 44 (b 33 (v 30) (b 31 (b 34 (b 35
  (v 19) (b 36 (v 20) (b 46 (b 45 (v 25) (o 4077060096)) (v 31)))) (b 35 (b 36 (b 46 (v 31) (b 45
  (b 47 (v 26) (o 4291756032)) (v 25))) (v 20)) (v 19))) (v 18))) (v 24)) (v 24)) (v 21)))) (b 27
  (b 29 (b 37 (v 21) (b 34 (b 36 (b 47 (v 32) (b 45 (b 31 (b 33 (v 18) (b 35 (v 19) (b 44 (b 43 (v
  24) (o 1627521024)) (v 30)))) (b 33 (b 35 (b 44 (v 30) (b 43 (b 46 (v 25) (o 1875247104)) (v
  24))) (v 19)) (v 18))) (v 26))) (v 20)) (v 20))) (v 17)) (v 16))) (v 28)) (v 28)) (v 27))) (v
  27))) (b 27 (b 37 (b 49 (b 26 (b 28 (v 16) (b 29 (v 17) (b 43 (b 44 (b 41 (b 40 (v 22) (b 48 (b
  50 (b 33 (v 30) (b 31 (b 34 (b 35 (v 19) (b 36 (v 20) (b 46 (b 45 (v 25) (o 4093575168)) (v
  31)))) (b 35 (b 36 (b 46 (v 31) (s 2429288448)) (v 20)) (v 19))) (v 18))) (v 28)) (v 27))) (v
  28)) (v 24)) (v 24)))) (b 28 (b 29 (b 31 (b 33 (v 18) (b 44 (b 43 (v 24) (o 1627521024)) (v
  30))) (b 33 (b 34 (b 35 (b 36 (v 20) (b 44 (v 30) (b 43 (b 47 (b 40 (b 41 (v 22) (b 48 (v 27) (b
  45 (b 46 (v 25) (s 2419654656)) (v 26)))) (b 41 (b 48 (b 45 (v 26) (o 4093575168)) (v 27)) (v
  22))) (v 32)) (v 24)))) (v 19)) (v 19)) (v 18))) (v 17)) (v 16))) (v 33)) (v 21)) (v 21))) (v
  23)) (v 23))) (b 26 (b 29 (b 42 (b 27 (b 28 (v 16) (b 41 (b 50 (b 35 (b 46 (v 31) (b 43 (b 44 (v
  24) (b 45 (b 33 (b 31 (b 32 (v 18) (b 34 (v 19) (b 36 (b 37 (b 38 (v 21) (b 39 (b 40 (v 22) (o
  4039901184)) (v 23))) (v 20)) (v 20)))) (b 32 (b 34 (b 39 (v 23) (o 1619263488)) (v 19)) (v
  18))) (v 30)) (v 25))) (v 25))) (b 31 (b 34 (b 46 (b 32 (b 33 (v 18) (b 39 (v 23) (b 40 (b 44 (b
  43 (v 24) (b 45 (b 36 (b 37 (v 20) (b 38 (b 47 (v 32) (b 48 (b 49 (v 27) (s 2654994432)) (v
  26))) (v 21))) (b 37 (b 38 (v 21) (o 1639907328)) (v 20))) (v 25))) (v 30)) (v 22)))) (b 33 (b
  39 (b 40 (v 22) (b 48 (b 49 (b 44 (v 30) (b 43 (b 45 (v 25) (b 47 (b 36 (v 32) (b 37 (b 38 (v
  21) (o 4093575168)) (v 20))) (v 26))) (v 24))) (v 27)) (v 27))) (v 23)) (v 18))) (v 31)) (v 19))
  (v 19))) (v 28)) (v 28))) (b 28 (b 37 (b 38 (b 49 (v 33) (b 40 (b 48 (b 34 (b 36 (v 20) (b 47 (b
  45 (v 26) (b 43 (b 44 (v 24) (b 46 (b 33 (b 31 (b 32 (v 18) (b 35 (v 19) (b 39 (b 41 (v 22) (s
  2466447360)) (v 23)))) (b 32 (b 35 (b 39 (v 23) (o 1619263488)) (v 19)) (v 18))) (v 30)) (v
  25))) (v 25))) (v 32))) (b 31 (b 35 (b 36 (b 47 (v 32) (o 4291756032)) (v 20)) (v 19)) (v 19)))
  (v 27)) (v 27))) (v 21)) (v 21)) (v 16))) (v 29)) (v 17)) (v 17))) (b 38 (b 49 (b 36 (b 47 (v
  32) (b 45 (b 48 (b 40 (v 27) (b 39 (b 41 (b 43 (b 46 (v 25) (b 35 (b 50 (b 28 (v 28) (b 26 (b 27
  (b 37 (v 21) (b 34 (b 31 (v 19) (b 32 (b 33 (b 42 (v 23) (b 30 (b 29 (v 17) (b 44 (v 30) (v
  24))) (v 29))) (v 18)) (v 18))) (v 20))) (v 16)) (v 16))) (v 31)) (v 31))) (b 29 (b 44 (b 46 (b
  33 (v 30) (b 31 (b 32 (b 42 (v 23) (b 30 (b 26 (v 17) (b 27 (b 28 (b 37 (v 21) (b 34 (b 35 (v
  19) (b 50 (v 28) (v 31))) (v 20))) (v 16)) (v 16))) (v 29))) (v 18)) (v 18))) (v 25)) (v 24)) (v
  24))) (v 22)) (v 22))) (v 26)) (v 26))) (b 34 (b 37 (b 27 (v 21) (b 26 (b 28 (b 47 (b 31 (b 35
  (v 19) (b 46 (b 50 (b 41 (v 28) (b 39 (b 40 (b 48 (v 27) (b 45 (b 43 (v 25) (b 29 (b 30 (v 17)
  (b 44 (b 42 (b 32 (v 23) (b 33 (v 30) (v 18))) (v 29)) (v 24))) (v 24))) (v 26))) (v 22)) (v
  22))) (v 31)) (v 31))) (b 32 (b 33 (b 35 (b 44 (v 30) (b 29 (b 30 (v 17) (b 43 (b 42 (b 39 (v
  23) (b 40 (b 41 (b 48 (v 27) (b 45 (b 46 (v 25) (b 50 (v 28) (v 31))) (v 26))) (v 22)) (v 22)))
  (v 29)) (v 24))) (v 24))) (v 19)) (v 18)) (v 18))) (v 32)) (v 16)) (v 16))) (v 20)) (v 20))) (v
  33)) (v 33))) (b 36 (b 47 (b 52 (b 38 (b 49 (v 33) (b 40 (b 48 (b 45 (v 26) (b 43 (b 46 (b 39 (b
  41 (v 22) (b 28 (b 50 (b 35 (v 31) (b 31 (b 34 (b 37 (v 20) (b 27 (b 26 (v 16) (b 29 (b 30 (b 44
  (v 24) (b 42 (v 29) (b 32 (b 33 (v 18) (v 30)) (v 23)))) (v 17)) (v 17))) (v 21))) (v 19)) (v
  19))) (v 28)) (v 28))) (b 41 (b 32 (b 42 (b 30 (v 29) (b 26 (b 29 (b 44 (v 24) (b 33 (b 31 (v
  18) (b 34 (b 35 (b 37 (v 20) (b 27 (b 28 (v 16) (b 50 (v 31) (v 28))) (v 21))) (v 19)) (v 19)))
  (v 30))) (v 17)) (v 17))) (v 23)) (v 23)) (v 22))) (v 25)) (v 25))) (v 27)) (v 27))) (b 27 (b 37
  (b 34 (v 20) (b 31 (b 35 (b 49 (b 26 (b 28 (v 16) (b 41 (b 50 (b 46 (v 31) (b 43 (b 45 (b 48 (v
  26) (b 40 (b 39 (v 22) (b 32 (b 33 (v 18) (b 42 (b 30 (v 29) (b 29 (b 44 (v 24) (v 30)) (v 17)))
  (v 23))) (v 23))) (v 27))) (v 25)) (v 25))) (v 28)) (v 28))) (b 28 (b 29 (b 30 (b 42 (v 29) (b
  32 (b 33 (v 18) (b 39 (b 44 (b 43 (v 24) (b 45 (b 46 (b 48 (v 26) (b 40 (b 41 (v 22) (b 50 (v
  31) (v 28))) (v 27))) (v 25)) (v 25))) (v 30)) (v 23))) (v 23))) (v 17)) (v 17)) (v 16))) (v
  33)) (v 19)) (v 19))) (v 21)) (v 21))) (o 0)) (v 32)) (v 32))) (b 30 (b 42 (b 51 (b 52 (b 33 (b
  44 (v 30) (b 29 (b 26 (v 17) (b 27 (b 28 (b 43 (b 45 (b 46 (v 25) (b 35 (b 50 (b 41 (v 28) (b 39
  (b 40 (b 32 (v 23) (b 31 (b 34 (v 19) (b 36 (b 37 (b 38 (v 21) (b 47 (v 32) (b 48 (b 49 (v 27)
  (v 33)) (v 26)))) (v 20)) (v 20))) (v 18))) (v 22)) (v 22))) (v 31)) (v 31))) (b 46 (b 47 (b 48
  (b 36 (v 32) (b 34 (b 37 (b 38 (v 21) (b 49 (b 40 (v 27) (b 39 (b 41 (b 32 (v 23) (b 31 (b 35 (v
  19) (b 50 (v 28) (v 31))) (v 18))) (v 22)) (v 22))) (v 33))) (v 20)) (v 20))) (v 26)) (v 26)) (v
  25))) (v 24)) (v 16)) (v 16))) (v 24))) (b 31 (b 32 (b 39 (v 23) (b 40 (b 41 (b 44 (b 34 (b 35
  (v 19) (b 46 (b 50 (b 28 (v 28) (b 26 (b 27 (b 29 (v 17) (b 43 (b 45 (v 25) (b 47 (b 48 (b 49 (v
  27) (b 36 (v 32) (b 37 (b 38 (v 21) (v 33)) (v 20)))) (v 26)) (v 26))) (v 24))) (v 16)) (v 16)))
  (v 31)) (v 31))) (b 35 (b 36 (b 37 (b 47 (v 32) (b 45 (b 48 (b 49 (v 27) (b 38 (b 27 (v 21) (b
  26 (b 28 (b 29 (v 17) (b 43 (b 46 (v 25) (b 50 (v 28) (v 31))) (v 24))) (v 16)) (v 16))) (v
  33))) (v 26)) (v 26))) (v 20)) (v 20)) (v 19))) (v 30)) (v 22)) (v 22))) (v 18)) (v 18))) (b 38
  (b 49 (b 26 (b 29 (v 17) (b 43 (b 44 (b 33 (v 30) (b 31 (b 32 (b 39 (v 23) (b 40 (b 41 (b 48 (v
  27) (b 45 (b 46 (v 25) (b 47 (b 35 (b 34 (v 19) (b 36 (v 32) (v 20))) (v 31)) (v 26))) (v 26)))
  (v 22)) (v 22))) (v 18)) (v 18))) (v 24)) (v 24))) (b 27 (b 28 (b 29 (b 37 (v 21) (b 34 (b 36 (b
  47 (v 32) (b 45 (b 48 (b 40 (v 27) (b 39 (b 41 (b 32 (v 23) (b 31 (b 33 (b 35 (v 19) (b 50 (v
  28) (v 31))) (v 18)) (v 18))) (v 22)) (v 22))) (v 26)) (v 26))) (v 20)) (v 20))) (v 17)) (v 16))
  (v 16))) (v 33)) (v 33))) (b 36 (b 47 (b 52 (o 0) (b 38 (b 49 (b 33 (b 44 (v 30) (b 29 (b 26 (v
  17) (b 27 (b 28 (b 37 (v 21) (b 34 (b 43 (b 31 (b 32 (v 18) (b 35 (v 19) (b 39 (b 46 (b 45 (v
  25) (b 48 (b 40 (v 27) (b 41 (b 50 (v 28) (v 31)) (v 22))) (v 26))) (v 31)) (v 23)))) (b 32 (b
  35 (b 39 (v 23) (b 40 (b 41 (b 48 (v 27) (b 45 (b 46 (v 25) (b 50 (v 28) (v 31))) (v 26))) (v
  22)) (v 22))) (v 19)) (v 18))) (v 24)) (v 20))) (v 16)) (v 16))) (v 24))) (b 31 (b 32 (b 39 (v
  23) (b 40 (b 41 (b 48 (v 27) (b 45 (b 44 (b 26 (b 29 (v 17) (b 43 (b 46 (v 25) (b 35 (b 34 (v
  19) (b 37 (b 27 (v 21) (b 28 (b 50 (v 28) (v 31)) (v 16))) (v 20))) (v 31))) (v 24))) (b 27 (b
  28 (b 29 (b 37 (v 21) (b 34 (b 35 (v 19) (b 43 (v 24) (b 46 (b 50 (v 28) (v 31)) (v 25)))) (v
  20))) (v 17)) (v 16)) (v 16))) (v 30)) (v 26))) (v 22)) (v 22))) (v 18)) (v 18))) (v 33)) (v
  33))) (v 32)) (v 32))) (v 29)) (v 29))) (b 33 (b 44 (b 19 (b 51 (b 52 (b 30 (b 42 (v 29) (b 32
  (b 31 (v 18) (b 34 (b 35 (b 39 (b 40 (b 41 (v 22) (b 28 (b 50 (b 46 (v 31) (b 43 (b 29 (v 24) (b
  26 (b 27 (v 16) (b 37 (b 36 (v 20) (b 38 (b 45 (b 47 (b 48 (v 26) (b 49 (v 33) (v 27))) (v 32))
  (v 25)) (v 21))) (v 21))) (v 17))) (v 25))) (v 28)) (v 28))) (b 41 (b 48 (b 49 (b 38 (v 33) (b
  27 (b 37 (b 36 (v 20) (b 47 (b 45 (v 26) (b 43 (b 29 (v 24) (b 26 (b 28 (v 16) (b 46 (b 50 (v
  31) (v 28)) (v 25))) (v 17))) (v 25))) (v 32))) (v 21)) (v 21))) (v 27)) (v 27)) (v 22))) (v
  23)) (v 19)) (v 19))) (v 23))) (b 26 (b 29 (b 43 (v 24) (b 45 (b 46 (b 42 (b 27 (b 28 (v 16) (b
  41 (b 50 (b 35 (v 31) (b 31 (b 32 (v 18) (b 34 (b 39 (b 40 (v 22) (b 48 (b 47 (v 26) (b 49 (b 36
  (b 37 (v 20) (b 38 (v 33) (v 21))) (v 32)) (v 27))) (v 27))) (v 23)) (v 19))) (v 19))) (v 28))
  (v 28))) (b 28 (b 37 (b 38 (b 49 (v 33) (b 40 (b 48 (b 47 (v 26) (b 36 (b 34 (v 20) (b 31 (b 32
  (v 18) (b 35 (b 39 (b 41 (v 22) (b 50 (v 31) (v 28))) (v 23)) (v 19))) (v 19))) (v 32))) (v 27))
  (v 27))) (v 21)) (v 21)) (v 16))) (v 29)) (v 25)) (v 25))) (v 17)) (v 17))) (o 0)) (b 36 (b 47
  (b 52 (b 29 (b 43 (v 24) (b 45 (b 46 (b 48 (v 26) (b 40 (b 49 (b 38 (v 33) (b 27 (b 37 (b 34 (v
  20) (b 31 (b 32 (v 18) (b 35 (b 39 (b 41 (v 22) (b 42 (b 28 (b 26 (v 16) (b 30 (v 29) (v 17)))
  (v 28)) (v 23))) (v 23)) (v 19))) (v 19))) (v 21)) (v 21))) (v 27)) (v 27))) (v 25)) (v 25))) (b
  26 (b 30 (b 43 (b 42 (v 29) (b 32 (b 31 (v 18) (b 34 (b 35 (b 37 (v 20) (b 27 (b 28 (v 16) (b 38
  (b 39 (b 41 (b 40 (v 22) (b 48 (b 45 (v 26) (b 46 (b 49 (v 33) (v 27)) (v 25))) (v 27))) (v 28))
  (v 23)) (v 21))) (v 21))) (v 19)) (v 19))) (v 23))) (v 24)) (v 17)) (v 17))) (b 38 (b 49 (b 30
  (b 42 (v 29) (b 32 (b 31 (v 18) (b 34 (b 35 (b 37 (v 20) (b 27 (b 39 (b 26 (b 28 (v 16) (b 29 (v
  17) (b 43 (b 41 (b 40 (v 22) (b 48 (b 45 (v 26) (b 46 (b 50 (v 31) (v 28)) (v 25))) (v 27))) (v
  28)) (v 24)))) (b 28 (b 29 (b 43 (v 24) (b 45 (b 46 (b 48 (v 26) (b 40 (b 41 (v 22) (b 50 (v 31)
  (v 28))) (v 27))) (v 25)) (v 25))) (v 17)) (v 16))) (v 23)) (v 21))) (v 19)) (v 19))) (v 23)))
  (b 26 (b 29 (b 43 (v 24) (b 45 (b 46 (b 48 (v 26) (b 40 (b 42 (b 27 (b 28 (v 16) (b 37 (v 21) (b
  34 (b 41 (b 39 (v 22) (b 32 (b 31 (v 18) (b 35 (b 50 (v 31) (v 28)) (v 19))) (v 23))) (v 28)) (v
  20)))) (b 28 (b 37 (b 34 (v 20) (b 31 (b 32 (v 18) (b 35 (b 39 (b 41 (v 22) (b 50 (v 31) (v
  28))) (v 23)) (v 19))) (v 19))) (v 21)) (v 16))) (v 29)) (v 27))) (v 25)) (v 25))) (v 17)) (v
  17))) (v 33)) (v 33))) (v 32)) (v 32))) (b 30 (b 42 (b 51 (b 52 (o 0) (b 38 (b 49 (b 36 (b 47 (v
  32) (b 45 (b 48 (b 40 (v 27) (b 39 (b 41 (b 32 (v 23) (b 31 (b 26 (b 29 (v 17) (b 43 (b 46 (v
  25) (b 35 (b 34 (v 19) (b 37 (b 27 (v 21) (b 28 (b 50 (v 28) (v 31)) (v 16))) (v 20))) (v 31)))
  (v 24))) (b 27 (b 28 (b 29 (b 37 (v 21) (b 34 (b 35 (v 19) (b 43 (v 24) (b 46 (b 50 (v 28) (v
  31)) (v 25)))) (v 20))) (v 17)) (v 16)) (v 16))) (v 18))) (v 22)) (v 22))) (v 26)) (v 26))) (b
  34 (b 37 (b 27 (v 21) (b 26 (b 28 (b 29 (v 17) (b 43 (b 47 (b 31 (b 32 (v 18) (b 35 (v 19) (b 39
  (b 46 (b 45 (v 25) (b 48 (b 40 (v 27) (b 41 (b 50 (v 28) (v 31)) (v 22))) (v 26))) (v 31)) (v
  23)))) (b 32 (b 35 (b 39 (v 23) (b 40 (b 41 (b 48 (v 27) (b 45 (b 46 (v 25) (b 50 (v 28) (v
  31))) (v 26))) (v 22)) (v 22))) (v 19)) (v 18))) (v 32)) (v 24))) (v 16)) (v 16))) (v 20)) (v
  20))) (v 33)) (v 33))) (b 36 (b 47 (b 52 (b 38 (b 49 (v 33) (b 40 (b 48 (b 45 (v 26) (b 43 (b 29
  (v 24) (b 26 (b 46 (b 27 (b 28 (v 16) (b 37 (v 21) (b 34 (b 41 (b 39 (v 22) (b 32 (b 31 (v 18)
  (b 35 (b 50 (v 31) (v 28)) (v 19))) (v 23))) (v 28)) (v 20)))) (b 28 (b 37 (b 34 (v 20) (b 31 (b
  32 (v 18) (b 35 (b 39 (b 41 (v 22) (b 50 (v 31) (v 28))) (v 23)) (v 19))) (v 19))) (v 21)) (v
  16))) (v 25)) (v 17))) (v 25))) (v 27)) (v 27))) (b 27 (b 37 (b 34 (v 20) (b 31 (b 32 (v 18) (b
  35 (b 39 (b 49 (b 26 (b 28 (v 16) (b 29 (v 17) (b 43 (b 41 (b 40 (v 22) (b 48 (b 45 (v 26) (b 46
  (b 50 (v 31) (v 28)) (v 25))) (v 27))) (v 28)) (v 24)))) (b 28 (b 29 (b 43 (v 24) (b 45 (b 46 (b
  48 (v 26) (b 40 (b 41 (v 22) (b 50 (v 31) (v 28))) (v 27))) (v 25)) (v 25))) (v 17)) (v 16))) (v
  33)) (v 23)) (v 19))) (v 19))) (v 21)) (v 21))) (o 0)) (v 32)) (v 32))) (v 29)) (v 29))) (v 30))
  (v 30)))

set_option maxRecDepth 4000 in
def tree2 : Tree :=
  (b 4 (b 24 (b 51 (b 52 (b 57 (b 69 (v 47) (b 60 (b 66 (b 53 (b 56 (v 35) (b 70 (b 71 (b 58 (v
  48) (b 59 (b 54 (b 55 (v 34) (b 68 (b 67 (v 40) (b 75 (b 76 (b 77 (b 61 (b 62 (v 37) (b 63 (b 64
  (b 65 (v 39) (b 72 (v 49) (s 636823390912512))) (v 38)) (v 38))) (b 62 (b 72 (b 73 (v 43) (b 74
  (b 63 (b 64 (v 38) (b 65 (b 78 (v 50) (b 79 (v 51) (o 4503582447501312))) (v 39))) (b 64 (b 65
  (v 39) (o 1073106168840192)) (v 38))) (v 44))) (v 49)) (v 37))) (v 46)) (v 45)) (v 45))) (v
  46))) (b 55 (b 64 (b 65 (b 76 (b 79 (v 51) (b 80 (b 78 (v 52) (o 4503582447501312)) (v 53))) (b
  67 (b 68 (v 40) (b 75 (b 77 (b 79 (b 80 (v 53) (b 78 (b 61 (b 62 (v 37) (b 63 (b 72 (v 49) (b 73
  (b 74 (v 44) (o 1125058093252608)) (v 43))) (v 38))) (b 62 (b 63 (v 38) (b 72 (b 73 (v 43) (o
  1068776841805824)) (v 49))) (v 37))) (v 52))) (v 51)) (v 46)) (v 45))) (v 45))) (v 39)) (v 39))
  (v 34))) (v 36))) (v 42)) (v 42))) (b 54 (b 55 (b 56 (b 58 (b 59 (v 36) (b 61 (b 62 (b 70 (v 48)
  (b 71 (b 67 (b 68 (v 40) (b 77 (b 72 (v 49) (b 73 (b 63 (b 64 (v 38) (b 65 (b 74 (b 75 (v 44) (b
  76 (b 78 (v 50) (b 79 (v 51) (o 4503582447501312))) (v 45))) (b 75 (b 76 (v 45) (o
  491584776830976)) (v 44))) (v 39))) (b 64 (b 65 (v 39) (s 634297950142464)) (v 38))) (v 43))) (v
  46))) (b 68 (b 75 (b 76 (b 77 (v 46) (b 72 (b 73 (v 43) (b 74 (b 63 (b 64 (v 38) (b 65 (b 78 (v
  50) (b 79 (v 51) (o 4503582447501312))) (v 39))) (b 64 (b 65 (v 39) (o 1073106168840192)) (v
  38))) (v 44))) (v 49))) (v 45)) (v 45)) (v 40))) (v 42))) (v 37)) (v 37))) (b 59 (b 70 (b 71 (v
  42) (o 426644871315456)) (v 48)) (v 36))) (v 35)) (v 34)) (v 34))) (v 41)) (v 41))) (b 53 (b 56
  (b 69 (b 60 (b 66 (v 41) (b 67 (b 68 (b 58 (b 59 (v 36) (b 61 (b 62 (b 70 (v 48) (o
  424480207798272)) (v 37)) (v 37))) (b 59 (b 70 (b 71 (v 42) (b 72 (b 73 (b 54 (b 55 (v 34) (b 77
  (b 61 (v 49) (b 62 (b 63 (b 64 (v 38) (b 65 (b 74 (b 75 (v 44) (b 76 (b 78 (v 50) (b 79 (v 51)
  (o 4503582447501312))) (v 45))) (b 75 (b 76 (v 45) (s 695990860382208)) (v 44))) (v 39))) (b 64
  (b 65 (v 39) (o 429891866591232)) (v 38))) (v 37))) (v 46))) (b 55 (b 64 (b 65 (b 77 (v 46) (b
  61 (b 62 (v 37) (b 63 (b 74 (b 75 (v 44) (b 76 (b 78 (v 50) (b 79 (v 51) (o 4503582447501312)))
  (v 45))) (b 75 (b 76 (v 45) (o 1125058093252608)) (v 44))) (v 38))) (v 49))) (v 39)) (v 39)) (v
  34))) (v 43)) (v 43))) (v 48)) (v 36))) (v 40)) (v 40))) (b 58 (b 59 (b 66 (b 70 (v 48) (b 71 (b
  54 (b 55 (v 34) (b 68 (b 67 (v 40) (b 75 (b 76 (b 77 (b 61 (b 62 (v 37) (b 63 (b 64 (b 65 (v 39)
  (b 72 (v 49) (o 1059035855978496))) (v 38)) (v 38))) (b 62 (b 72 (b 73 (v 43) (b 74 (b 63 (b 64
  (v 38) (b 65 (b 78 (v 50) (b 79 (v 51) (o 4503582447501312))) (v 39))) (b 64 (b 65 (v 39) (o
  1073106168840192)) (v 38))) (v 44))) (v 49)) (v 37))) (v 46)) (v 45)) (v 45))) (v 46))) (b 55 (b
  64 (b 65 (b 76 (b 79 (v 51) (b 80 (b 78 (v 52) (o 4503582447501312)) (v 53))) (b 67 (b 68 (v 40)
  (b 75 (b 77 (b 79 (b 80 (v 53) (b 78 (b 61 (b 62 (v 37) (b 63 (b 72 (v 49) (b 73 (b 74 (v 44) (o
  1125058093252608)) (v 43))) (v 38))) (b 62 (b 63 (v 38) (b 72 (b 73 (v 43) (s 646564376739840))
  (v 49))) (v 37))) (v 52))) (v 51)) (v 46)) (v 45))) (v 45))) (v 39)) (v 39)) (v 34))) (v 42)))
  (v 41)) (v 36)) (v 36))) (v 47)) (v 35)) (v 35))) (b 79 (b 80 (b 78 (v 52) (b 63 (b 74 (b 65 (b
  76 (v 51) (b 67 (b 75 (b 73 (v 44) (b 71 (b 72 (b 66 (b 68 (v 40) (b 55 (b 77 (b 61 (v 49) (b 59
  (b 62 (b 64 (v 38) (b 54 (b 53 (v 34) (b 56 (b 57 (b 70 (v 42) (b 69 (v 47) (b 60 (b 58 (v 36)
  (v 48)) (v 41)))) (v 35)) (v 35))) (v 39))) (v 37)) (v 37))) (v 46)) (v 46))) (b 68 (b 60 (b 69
  (b 57 (v 47) (b 53 (b 56 (b 70 (v 42) (b 58 (b 59 (v 36) (b 61 (b 62 (b 64 (v 38) (b 54 (b 55 (v
  34) (b 77 (v 49) (v 46))) (v 39))) (v 37)) (v 37))) (v 48))) (v 35)) (v 35))) (v 41)) (v 41)) (v
  40))) (v 43)) (v 43))) (v 45)) (v 45))) (b 54 (b 64 (b 62 (v 38) (b 59 (b 61 (b 76 (b 53 (b 55
  (v 34) (b 68 (b 77 (b 72 (v 49) (b 71 (b 73 (b 75 (v 44) (b 67 (b 66 (v 40) (b 60 (b 58 (v 36)
  (b 69 (b 57 (v 47) (b 56 (b 70 (v 42) (v 48)) (v 35))) (v 41))) (v 41))) (v 45))) (v 43)) (v
  43))) (v 46)) (v 46))) (b 55 (b 56 (b 57 (b 69 (v 47) (b 60 (b 58 (v 36) (b 66 (b 70 (b 71 (v
  42) (b 72 (b 73 (b 75 (v 44) (b 67 (b 68 (v 40) (b 77 (v 49) (v 46))) (v 45))) (v 43)) (v 43)))
  (v 48)) (v 41))) (v 41))) (v 35)) (v 35)) (v 34))) (v 51)) (v 37)) (v 37))) (v 39)) (v 39))) (v
  50)) (v 50))) (v 53)) (v 53))) (b 78 (b 80 (b 52 (b 79 (v 53) (b 65 (b 76 (b 63 (b 74 (v 50) (b
  73 (b 75 (b 67 (v 45) (b 66 (b 68 (b 71 (b 72 (v 43) (b 61 (b 77 (b 55 (v 46) (b 53 (b 54 (b 64
  (v 39) (b 62 (b 59 (v 37) (b 58 (b 60 (b 69 (v 41) (b 57 (b 56 (v 35) (b 70 (v 48) (v 42))) (v
  47))) (v 36)) (v 36))) (v 38))) (v 34)) (v 34))) (v 49)) (v 49))) (b 56 (b 70 (b 72 (b 58 (v 48)
  (b 59 (b 60 (b 69 (v 41) (b 57 (b 53 (v 35) (b 54 (b 55 (b 64 (v 39) (b 62 (b 61 (v 37) (b 77 (v
  46) (v 49))) (v 38))) (v 34)) (v 34))) (v 47))) (v 36)) (v 36))) (v 43)) (v 42)) (v 42))) (v
  40)) (v 40))) (v 44)) (v 44))) (b 62 (b 64 (b 54 (v 39) (b 53 (b 55 (b 74 (b 59 (b 61 (v 37) (b
  72 (b 77 (b 68 (v 46) (b 66 (b 67 (b 75 (v 45) (b 73 (b 71 (v 43) (b 56 (b 57 (v 35) (b 70 (b 69
  (b 60 (v 41) (b 58 (v 48) (v 36))) (v 47)) (v 42))) (v 42))) (v 44))) (v 40)) (v 40))) (v 49))
  (v 49))) (b 58 (b 60 (b 61 (b 70 (v 48) (b 56 (b 57 (v 35) (b 71 (b 69 (b 66 (v 41) (b 67 (b 68
  (b 75 (v 45) (b 73 (b 72 (v 43) (b 77 (v 46) (v 49))) (v 44))) (v 40)) (v 40))) (v 47)) (v 42)))
  (v 42))) (v 37)) (v 36)) (v 36))) (v 50)) (v 34)) (v 34))) (v 38)) (v 38))) (v 51)) (v 51))) (b
  79 (b 57 (b 69 (v 47) (b 60 (b 66 (b 65 (b 76 (v 51) (b 67 (b 68 (v 40) (b 75 (b 55 (b 77 (b 53
  (b 54 (v 34) (b 56 (v 35) (b 64 (b 70 (b 71 (b 58 (v 48) (b 59 (b 61 (b 62 (v 37) (b 63 (b 72 (v
  49) (b 73 (b 74 (v 44) (s 16889323236360192)) (v 43))) (v 38))) (b 62 (b 63 (v 38) (b 72 (b 73
  (v 43) (s 16945604487806976)) (v 49))) (v 37))) (v 36))) (v 42)) (v 42)) (v 39)))) (b 54 (b 56
  (b 64 (v 39) (b 62 (b 63 (b 74 (v 50) (b 73 (b 58 (b 59 (v 36) (b 61 (b 70 (v 48) (b 71 (b 72 (v
  43) (s 17522796552781824)) (v 42))) (v 37))) (b 59 (b 61 (v 37) (b 70 (b 71 (v 42) (s
  17587736458297344)) (v 48))) (v 36))) (v 44))) (v 38)) (v 38))) (v 35)) (v 34))) (v 46)) (v 46))
  (v 45))) (v 45))) (b 54 (b 64 (b 76 (b 53 (b 55 (v 34) (b 56 (v 35) (b 70 (b 71 (b 68 (b 67 (v
  40) (b 75 (b 77 (b 58 (v 48) (b 59 (b 61 (b 62 (v 37) (b 63 (b 72 (v 49) (s 636823390912512)) (v
  38))) (b 62 (b 63 (v 38) (b 72 (b 73 (v 43) (s 16941275160772608)) (v 49))) (v 37))) (v 36))) (v
  46)) (v 45))) (v 46)) (v 42)) (v 42)))) (b 55 (b 56 (b 58 (b 59 (v 36) (b 61 (b 62 (b 63 (v 38)
  (b 70 (v 48) (b 71 (b 74 (b 67 (b 68 (v 40) (b 75 (v 45) (b 73 (b 72 (v 43) (s 634297950142464))
  (v 44)))) (b 68 (b 75 (b 73 (v 44) (s 16941275160772608)) (v 45)) (v 40))) (v 50)) (v 42)))) (v
  37)) (v 37))) (b 59 (b 70 (b 71 (v 42) (s 17587736458297344)) (v 48)) (v 36))) (v 35)) (v 34)))
  (v 51)) (v 39)) (v 39))) (v 41)) (v 41))) (b 53 (b 56 (b 69 (b 54 (b 55 (v 34) (b 68 (b 77 (b 61
  (b 72 (v 49) (b 71 (b 70 (v 42) (b 73 (b 58 (b 59 (b 60 (v 36) (b 62 (v 37) (b 63 (b 64 (b 65 (v
  39) (b 66 (b 67 (v 40) (s 16955345473634304)) (v 41))) (v 38)) (v 38)))) (b 60 (b 62 (b 66 (v
  41) (s 17589901121814528)) (v 37)) (v 36))) (v 48)) (v 43))) (v 43))) (b 59 (b 62 (b 72 (b 58 (b
  60 (v 36) (b 66 (b 67 (v 40) (b 75 (b 76 (b 70 (v 48) (b 71 (b 73 (v 43) (b 74 (b 63 (v 50) (b
  64 (b 65 (v 39) (s 16941275160772608)) (v 38))) (v 44))) (v 42))) (v 45)) (v 45))) (v 41))) (b
  60 (b 66 (v 41) (b 67 (b 70 (b 71 (v 42) (b 73 (b 63 (b 64 (v 38) (b 65 (b 74 (v 50) (b 75 (b 76
  (v 45) (s 695990860382208)) (v 44))) (v 39))) (b 64 (b 65 (v 39) (s 17584489463021568)) (v 38)))
  (v 43))) (v 48)) (v 40))) (v 36))) (v 49)) (v 37)) (v 37))) (v 46)) (v 46))) (b 55 (b 64 (b 65
  (b 76 (v 51) (b 67 (b 75 (b 62 (b 63 (v 38) (b 74 (b 73 (v 44) (b 71 (b 70 (v 42) (b 72 (b 58 (b
  59 (b 60 (v 36) (b 61 (v 37) (b 66 (b 68 (v 40) (s 646564376739840)) (v 41)))) (b 60 (b 61 (b 66
  (v 41) (s 17589901121814528)) (v 37)) (v 36))) (v 48)) (v 43))) (v 43))) (v 50))) (b 59 (b 61 (b
  63 (b 74 (v 50) (s 16889323236360192)) (v 38)) (v 37)) (v 37))) (v 45)) (v 45))) (v 39)) (v 39))
  (v 34))) (v 47)) (v 35)) (v 35))) (v 53))) (v 52)) (v 52))) (b 58 (b 70 (b 51 (b 52 (b 57 (b 69
  (v 47) (b 60 (b 59 (v 36) (b 61 (b 62 (b 66 (b 72 (b 77 (v 49) (b 55 (b 68 (b 67 (v 40) (b 75 (b
  76 (b 53 (b 54 (v 34) (b 56 (v 35) (b 64 (b 63 (v 38) (b 65 (b 71 (b 73 (v 43) (b 74 (b 78 (b 79
  (v 51) (b 80 (v 52) (v 53))) (v 50)) (v 44))) (v 42)) (v 39))) (v 39)))) (b 54 (b 56 (b 71 (v
  42) (b 73 (b 74 (v 44) (b 63 (b 64 (v 38) (b 65 (b 78 (b 79 (v 51) (b 80 (v 52) (v 53))) (v 50))
  (v 39))) (v 50))) (v 43))) (v 35)) (v 34))) (v 45)) (v 45))) (v 46)) (v 46))) (b 71 (b 56 (v 42)
  (b 53 (b 73 (b 77 (b 54 (b 55 (v 34) (b 68 (b 67 (v 40) (b 75 (b 74 (v 44) (b 76 (b 63 (b 64 (v
  38) (b 65 (b 78 (b 79 (v 51) (b 80 (v 52) (v 53))) (v 50)) (v 39))) (v 50)) (v 45))) (v 45))) (v
  46))) (b 55 (b 64 (b 63 (v 38) (b 65 (b 68 (v 46) (b 67 (b 74 (b 75 (v 44) (b 76 (b 78 (b 79 (v
  51) (b 80 (v 52) (v 53))) (v 50)) (v 45))) (v 50)) (v 40))) (v 39))) (v 39)) (v 34))) (v 49)) (v
  43)) (v 35))) (v 43))) (v 41)) (v 37)) (v 37))) (v 41))) (b 53 (b 56 (b 71 (v 42) (b 72 (b 73 (b
  69 (b 61 (b 77 (v 49) (b 55 (b 54 (v 34) (b 64 (b 65 (b 68 (b 59 (b 60 (v 36) (b 62 (v 37) (b 63
  (b 66 (b 67 (v 40) (b 75 (b 74 (v 44) (b 76 (b 78 (b 79 (v 51) (b 80 (v 52) (v 53))) (v 50)) (v
  45))) (v 45))) (v 41)) (v 38)))) (b 60 (b 62 (b 63 (v 38) (b 66 (v 41) (b 67 (b 74 (b 75 (v 44)
  (b 76 (b 78 (b 79 (v 51) (b 80 (v 52) (v 53))) (v 50)) (v 45))) (v 50)) (v 40)))) (v 37)) (v
  36))) (v 46)) (v 39)) (v 39))) (v 46))) (b 59 (b 60 (v 36) (b 62 (b 66 (b 77 (b 54 (b 55 (v 34)
  (b 68 (b 67 (v 40) (b 75 (b 74 (v 44) (b 76 (b 63 (b 64 (v 38) (b 65 (b 78 (b 79 (v 51) (b 80 (v
  52) (v 53))) (v 50)) (v 39))) (v 50)) (v 45))) (v 45))) (v 46))) (b 55 (b 64 (b 63 (v 38) (b 65
  (b 68 (v 46) (b 67 (b 74 (b 75 (v 44) (b 76 (b 78 (b 79 (v 51) (b 80 (v 52) (v 53))) (v 50)) (v
  45))) (v 50)) (v 40))) (v 39))) (v 39)) (v 34))) (v 49)) (v 41)) (v 37))) (v 37))) (v 47)) (v
  43)) (v 43))) (v 35)) (v 35))) (b 79 (b 80 (b 78 (v 52) (b 63 (b 74 (b 56 (b 71 (v 42) (b 72 (b
  73 (b 75 (v 44) (b 67 (b 76 (b 65 (v 51) (b 54 (b 64 (b 62 (v 38) (b 59 (b 60 (v 36) (b 61 (b 66
  (b 68 (v 40) (b 69 (b 55 (b 53 (v 34) (b 57 (v 47) (v 35))) (v 46)) (v 41))) (v 41)) (v 37))) (v
  37))) (v 39)) (v 39))) (v 45)) (v 45))) (v 43)) (v 43))) (b 53 (b 57 (b 71 (b 69 (v 47) (b 60 (b
  59 (v 36) (b 61 (b 62 (b 64 (v 38) (b 54 (b 55 (v 34) (b 65 (b 66 (b 68 (b 67 (v 40) (b 75 (b 73
  (v 44) (b 72 (b 76 (v 51) (v 45)) (v 43))) (v 45))) (v 46)) (v 41)) (v 39))) (v 39))) (v 37)) (v
  37))) (v 41))) (v 42)) (v 35)) (v 35))) (v 50)) (v 50))) (v 53)) (v 53))) (b 78 (b 80 (b 52 (o
  0) (b 79 (b 57 (b 69 (v 47) (b 60 (b 59 (v 36) (b 61 (b 62 (b 66 (b 67 (b 68 (v 40) (b 55 (b 77
  (b 72 (v 49) (b 71 (b 56 (v 42) (b 53 (b 54 (v 34) (b 64 (b 63 (v 38) (b 65 (b 73 (b 74 (b 75 (v
  44) (b 76 (v 51) (v 45))) (v 50)) (v 43)) (v 39))) (v 39))) (v 35))) (v 43))) (v 46)) (v 46)))
  (b 68 (b 75 (b 76 (b 65 (v 51) (b 54 (b 64 (b 63 (v 38) (b 74 (b 73 (v 44) (s
  16941275160772608)) (v 50))) (v 39)) (v 39))) (v 45)) (v 45)) (v 40))) (v 41)) (v 37)) (v 37)))
  (v 41))) (b 53 (b 56 (b 71 (v 42) (b 72 (b 73 (b 69 (b 54 (b 55 (v 34) (b 68 (b 77 (b 61 (v 49)
  (b 59 (b 60 (v 36) (b 62 (b 66 (b 67 (v 40) (b 75 (b 74 (v 44) (b 76 (b 63 (b 64 (v 38) (b 65 (v
  51) (v 39))) (v 50)) (v 45))) (v 45))) (v 41)) (v 37))) (v 37))) (v 46)) (v 46))) (b 55 (b 64 (b
  65 (b 76 (v 51) (b 67 (b 75 (b 74 (v 44) (b 63 (b 62 (v 38) (s 16889323236360192)) (v 50))) (v
  45)) (v 45))) (v 39)) (v 39)) (v 34))) (v 47)) (v 43)) (v 43))) (v 35)) (v 35))) (v 53))) (v
  52)) (v 52))) (v 48)) (v 48))) (b 57 (b 69 (b 24 (b 51 (b 52 (b 58 (b 70 (v 48) (b 56 (b 53 (v
  35) (b 54 (b 55 (b 71 (b 68 (b 77 (v 46) (b 61 (b 72 (b 73 (v 43) (b 74 (b 75 (b 59 (b 60 (v 36)
  (b 62 (v 37) (b 63 (b 64 (b 65 (v 39) (b 66 (b 67 (v 40) (b 76 (b 78 (v 50) (b 79 (b 80 (v 53)
  (v 52)) (v 51))) (v 45))) (v 41))) (v 38)) (v 38)))) (b 60 (b 62 (b 66 (v 41) (b 67 (b 76 (v 45)
  (b 65 (b 64 (v 39) (b 63 (b 78 (v 50) (b 79 (b 80 (v 53) (v 52)) (v 51))) (v 38))) (v 51))) (v
  40))) (v 37)) (v 36))) (v 44)) (v 44))) (v 49)) (v 49))) (b 66 (b 67 (b 60 (v 41) (b 59 (b 77 (b
  61 (b 62 (v 37) (b 63 (b 64 (b 65 (v 39) (b 72 (v 49) (b 73 (b 76 (b 75 (v 45) (b 74 (b 78 (v
  50) (b 79 (b 80 (v 53) (v 52)) (v 51))) (v 44))) (v 51)) (v 43)))) (v 38)) (v 38))) (b 62 (b 72
  (b 73 (v 43) (b 74 (b 75 (b 76 (v 45) (b 65 (b 64 (v 39) (b 63 (b 78 (v 50) (b 79 (b 80 (v 53)
  (v 52)) (v 51))) (v 38))) (v 51))) (v 44)) (v 44))) (v 49)) (v 37))) (v 46)) (v 36))) (v 40)) (v
  40))) (v 42)) (v 34)) (v 34))) (v 42))) (b 59 (b 60 (b 66 (v 41) (b 67 (b 68 (b 70 (b 55 (b 77
  (v 46) (b 61 (b 62 (v 37) (b 63 (b 64 (b 72 (b 53 (b 54 (v 34) (b 56 (v 35) (b 65 (b 71 (b 73 (v
  43) (b 74 (b 75 (b 76 (v 45) (b 78 (v 50) (b 79 (b 80 (v 53) (v 52)) (v 51)))) (v 44)) (v 44)))
  (v 42)) (v 39)))) (b 54 (b 56 (b 65 (v 39) (b 71 (v 42) (b 73 (b 76 (b 75 (v 45) (b 74 (b 78 (v
  50) (b 79 (b 80 (v 53) (v 52)) (v 51))) (v 44))) (v 51)) (v 43)))) (v 35)) (v 34))) (v 49)) (v
  38)) (v 38))) (v 49))) (b 53 (b 54 (b 56 (v 35) (b 71 (b 77 (b 61 (b 62 (v 37) (b 63 (b 64 (b 65
  (v 39) (b 72 (v 49) (b 73 (b 76 (b 75 (v 45) (b 74 (b 78 (v 50) (b 79 (b 80 (v 53) (v 52)) (v
  51))) (v 44))) (v 51)) (v 43)))) (v 38)) (v 38))) (b 62 (b 72 (b 73 (v 43) (b 74 (b 75 (b 76 (v
  45) (b 65 (b 64 (v 39) (b 63 (b 78 (v 50) (b 79 (b 80 (v 53) (v 52)) (v 51))) (v 38))) (v 51)))
  (v 44)) (v 44))) (v 49)) (v 37))) (v 46)) (v 42))) (v 34)) (v 34))) (v 48)) (v 40)) (v 40))) (v
  36)) (v 36))) (o 0)) (b 78 (b 80 (b 52 (b 79 (v 53) (b 65 (b 76 (b 53 (b 56 (v 35) (b 70 (b 71
  (b 58 (v 48) (b 59 (b 60 (b 66 (v 41) (b 67 (b 68 (b 75 (v 45) (b 73 (b 72 (v 43) (b 74 (b 61 (b
  62 (v 37) (b 63 (v 50) (v 38))) (v 49)) (v 44))) (v 44))) (v 40)) (v 40))) (v 36)) (v 36))) (v
  42)) (v 42))) (b 54 (b 55 (b 56 (b 64 (v 39) (b 62 (b 63 (b 74 (v 50) (b 73 (b 75 (b 67 (v 45)
  (b 66 (b 68 (b 60 (v 41) (b 58 (b 59 (b 61 (v 37) (b 77 (v 46) (v 49))) (v 36)) (v 36))) (v 40))
  (v 40))) (v 44)) (v 44))) (v 38)) (v 38))) (v 35)) (v 34)) (v 34))) (v 51)) (v 51))) (b 79 (b 58
  (b 70 (v 48) (b 56 (b 53 (v 35) (b 54 (b 55 (b 71 (b 72 (b 73 (v 43) (b 74 (b 75 (b 63 (v 50) (b
  62 (b 64 (b 65 (v 39) (b 76 (b 67 (v 45) (s 16941275160772608)) (v 51))) (v 38)) (v 38))) (v
  44)) (v 44))) (b 73 (b 61 (b 77 (b 68 (v 46) (b 66 (b 67 (b 60 (v 41) (b 59 (b 62 (v 37) (b 63
  (b 64 (b 65 (v 39) (b 74 (v 50) (b 75 (b 76 (v 45) (v 51)) (v 44)))) (v 38)) (v 38))) (v 36)))
  (v 40)) (v 40))) (v 49)) (v 49)) (v 43))) (v 42)) (v 34)) (v 34))) (v 42))) (b 59 (b 60 (b 66 (v
  41) (b 67 (b 68 (b 70 (b 61 (b 62 (v 37) (b 63 (b 64 (b 74 (v 50) (b 73 (b 75 (b 76 (v 45) (b 65
  (b 54 (v 39) (s 16889323236360192)) (v 51))) (v 44)) (v 44))) (v 38)) (v 38))) (b 62 (b 72 (b 77
  (b 55 (v 46) (b 53 (b 54 (b 56 (v 35) (b 71 (b 73 (v 43) (b 74 (b 75 (b 76 (v 45) (b 63 (v 50)
  (b 64 (b 65 (v 39) (v 51)) (v 38)))) (v 44)) (v 44))) (v 42))) (v 34)) (v 34))) (v 49)) (v 49))
  (v 37))) (v 48)) (v 40)) (v 40))) (v 36)) (v 36))) (v 53))) (v 52)) (v 52))) (b 58 (b 70 (b 51
  (b 52 (o 0) (b 79 (b 80 (b 78 (v 52) (b 63 (b 74 (b 65 (b 76 (v 51) (b 67 (b 75 (b 73 (v 44) (b
  71 (b 56 (v 42) (b 53 (b 72 (b 54 (b 55 (v 34) (b 64 (v 39) (b 62 (b 68 (b 66 (v 40) (b 60 (b 59
  (v 36) (b 61 (b 77 (v 49) (v 46)) (v 37))) (v 41))) (v 46)) (v 38)))) (b 55 (b 64 (b 62 (v 38)
  (b 59 (b 60 (v 36) (b 61 (b 66 (b 68 (v 40) (b 77 (v 49) (v 46))) (v 41)) (v 37))) (v 37))) (v
  39)) (v 34))) (v 43)) (v 35))) (v 43))) (v 45)) (v 45))) (b 54 (b 64 (b 62 (v 38) (b 59 (b 60 (v
  36) (b 61 (b 66 (b 76 (b 53 (b 55 (v 34) (b 56 (v 35) (b 71 (b 68 (b 67 (v 40) (b 75 (b 73 (v
  44) (b 72 (b 77 (v 49) (v 46)) (v 43))) (v 45))) (v 46)) (v 42)))) (b 55 (b 56 (b 71 (v 42) (b
  72 (b 73 (b 75 (v 44) (b 67 (b 68 (v 40) (b 77 (v 49) (v 46))) (v 45))) (v 43)) (v 43))) (v 35))
  (v 34))) (v 51)) (v 41)) (v 37))) (v 37))) (v 39)) (v 39))) (v 50)) (v 50))) (v 53)) (v 53))) (b
  78 (b 80 (b 52 (b 79 (v 53) (b 65 (b 76 (b 63 (b 74 (v 50) (b 73 (b 75 (b 67 (v 45) (b 66 (b 68
  (b 60 (v 41) (b 59 (b 53 (b 56 (v 35) (b 71 (b 72 (v 43) (b 61 (b 62 (v 37) (b 64 (b 54 (v 39)
  (b 55 (b 77 (v 46) (v 49)) (v 34))) (v 38))) (v 49))) (v 42))) (b 54 (b 55 (b 56 (b 64 (v 39) (b
  62 (b 61 (v 37) (b 71 (v 42) (b 72 (b 77 (v 46) (v 49)) (v 43)))) (v 38))) (v 35)) (v 34)) (v
  34))) (v 36))) (v 40)) (v 40))) (v 44)) (v 44))) (b 62 (b 64 (b 54 (v 39) (b 53 (b 55 (b 56 (v
  35) (b 71 (b 74 (b 59 (b 60 (v 36) (b 61 (v 37) (b 66 (b 72 (b 73 (v 43) (b 75 (b 67 (v 45) (b
  68 (b 77 (v 46) (v 49)) (v 40))) (v 44))) (v 49)) (v 41)))) (b 60 (b 61 (b 66 (v 41) (b 67 (b 68
  (b 75 (v 45) (b 73 (b 72 (v 43) (b 77 (v 46) (v 49))) (v 44))) (v 40)) (v 40))) (v 37)) (v 36)))
  (v 50)) (v 42))) (v 34)) (v 34))) (v 38)) (v 38))) (v 51)) (v 51))) (o 0)) (v 52)) (v 52))) (v
  48)) (v 48))) (v 47)) (v 47)))

end

theorem check0a : check (fun _ _ _ => false) tree0a (2 ^ 4 + 2 ^ 14) (2 ^ 19 + 2 ^ 24) = true := by
  decide +kernel

theorem check0b : check (fun _ _ _ => false) tree0b (2 ^ 19 + 2 ^ 24) (2 ^ 4 + 2 ^ 14) = true := by
  decide +kernel

theorem check1 : check (outcome' 14 19 51 52 30 29) tree1 0 0 = true := by decide +kernel

theorem check2 : check (outcome 4 24 51 52 47 48) tree2 0 0 = true := by decide +kernel

theorem agree_zero (x : ℕ → Bool) : Agree x 0 0 := by
  constructor <;> intro e he <;> simp at he

theorem agree_two {x : ℕ → Bool} {a b c d : ℕ} (ha : x a = true) (hb : x b = true)
    (hc : x c = false) (hd : x d = false) (hab : (2 ^ a + 2 ^ b) = 2 ^ a ||| 2 ^ b)
    (hcd : (2 ^ c + 2 ^ d) = 2 ^ c ||| 2 ^ d) : Agree x (2 ^ a + 2 ^ b) (2 ^ c + 2 ^ d) := by
  rw [hab, hcd]
  constructor <;> intro e he <;>
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at he <;>
    rcases he with rfl | rfl <;> assumption

/-- The conclusion of `outcome` for the edge set `x`. -/
def Outcome (x : ℕ → Bool) (a b c d p q : ℕ) : Prop :=
  (x a = false ∧ x b = false ∧ x c = false ∧ x d = false) ∨
  (x a = false ∧ x b = false ∧ x c = true ∧ x d = true) ∨
  (x a = false ∧ x b = true ∧ x c = true ∧ x d = false) ∨
  (x a = true ∧ x b = false ∧ x c = false ∧ x d = true) ∨
  (x a = true ∧ x b = true ∧ x c = true ∧ x d = true ∧ ∃ S : ℕ → Prop,
    S p ∧ S q ∧ ¬ S 32 ∧ ¬ S 33 ∧ ¬ S 52 ∧ ¬ S 53 ∧
      ∀ e < 81, e ≠ a → e ≠ b → ¬ (S (eu e) ↔ S (ev e)) → x e = false)

theorem outcome_spec {x : ℕ → Bool} {a b c d p q t f S : ℕ} (ha : Agree x t f)
    (h : outcome a b c d p q t f S = true) : Outcome x a b c d p q := by
  simp only [outcome, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with (((h | h) | h) | h) | h
  · exact .inl ⟨ha.2 _ h.1.1.1, ha.2 _ h.1.1.2, ha.2 _ h.1.2, ha.2 _ h.2⟩
  · exact .inr (.inl ⟨ha.2 _ h.1.1.1, ha.2 _ h.1.1.2, ha.1 _ h.1.2, ha.1 _ h.2⟩)
  · exact .inr (.inr (.inl ⟨ha.2 _ h.1.1.1, ha.1 _ h.1.1.2, ha.1 _ h.1.2, ha.2 _ h.2⟩))
  · exact .inr (.inr (.inr (.inl ⟨ha.1 _ h.1.1.1, ha.2 _ h.1.1.2, ha.2 _ h.1.2, ha.1 _ h.2⟩)))
  · obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
    refine .inr (.inr (.inr (.inr ⟨ha.1 _ h1, ha.1 _ h2, ha.1 _ h3, ha.1 _ h4,
      fun j => S.testBit j = true, h5, h6, by simp [h7], by simp [h8], by simp [h9],
      by simp [h10], fun e he hea heb hS => ?_⟩)))
    exact ha.2 e (closed_spec h11 he (by simp [hea, heb]) fun h => hS (by simp [h]))

/-- The position of the 81 edges with respect to the three pieces. -/
theorem edge_cases : ∀ e < 81, (eu e < 16 ∧ ev e < 16) ∨
    (16 ≤ eu e ∧ eu e < 34 ∧ 16 ≤ ev e ∧ ev e < 34) ∨ (34 ≤ eu e ∧ 34 ≤ ev e) ∨
    e = 4 ∨ e = 14 ∨ e = 19 ∨ e = 24 ∨ e = 51 ∨ e = 52 := by
  decide +kernel

theorem ends_cross : (eu 4 = 1 ∧ ev 4 = 47) ∧ (eu 14 = 6 ∧ ev 14 = 30) ∧
    (eu 19 = 9 ∧ ev 19 = 29) ∧ (eu 24 = 14 ∧ ev 24 = 48) ∧ (eu 51 = 32 ∧ ev 51 = 52) ∧
    (eu 52 = 33 ∧ ev 52 = 53) := by
  decide +kernel

/-- **The Ellingham–Horton graph has no Hamiltonian cycle.** No set of edges has exactly two
edges at every vertex other than `0` and at least one edge in every cut. -/
theorem no_hamiltonian (x : ℕ → Bool) (hd : DegTwo x) (hc : CutEdge x) : False := by
  have key : ∀ S1 S2 : ℕ → Prop, ∀ P : Prop,
      (∃ j < 54, (j < 16 ∧ P) ∨ (16 ≤ j ∧ j < 34 ∧ S1 j) ∨ (34 ≤ j ∧ S2 j)) →
      (∃ j < 54, ¬ ((j < 16 ∧ P) ∨ (16 ≤ j ∧ j < 34 ∧ S1 j) ∨ (34 ≤ j ∧ S2 j))) →
      (∀ e < 81, e ≠ 14 → e ≠ 19 → e ≠ 51 → e ≠ 52 → ¬ (S1 (eu e) ↔ S1 (ev e)) → x e = false) →
      (∀ e < 81, e ≠ 4 → e ≠ 24 → e ≠ 51 → e ≠ 52 → ¬ (S2 (eu e) ↔ S2 (ev e)) → x e = false) →
      (x 4 = true → (P ↔ S2 47)) → (x 14 = true → (P ↔ S1 30)) → (x 19 = true → (P ↔ S1 29)) →
      (x 24 = true → (P ↔ S2 48)) → (x 51 = true → (S1 32 ↔ S2 52)) →
      (x 52 = true → (S1 33 ↔ S2 53)) → False := by
    intro S1 S2 P h1 h2 hS1 hS2 h4 h14 h19 h24 h51 h52
    obtain ⟨e, he, hxe, hS⟩ := hc _ h1 h2
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩, ⟨a9, a10⟩, ⟨a11, a12⟩⟩ := ends_cross
    by_cases c4 : e = 4
    · subst c4; rw [a1, a2] at hS; have := h4 hxe; simp at hS; tauto
    by_cases c14 : e = 14
    · subst c14; rw [a3, a4] at hS; have := h14 hxe; simp at hS; tauto
    by_cases c19 : e = 19
    · subst c19; rw [a5, a6] at hS; have := h19 hxe; simp at hS; tauto
    by_cases c24 : e = 24
    · subst c24; rw [a7, a8] at hS; have := h24 hxe; simp at hS; tauto
    by_cases c51 : e = 51
    · subst c51; rw [a9, a10] at hS; have := h51 hxe; simp at hS; tauto
    by_cases c52 : e = 52
    · subst c52; rw [a11, a12] at hS; have := h52 hxe; simp at hS; tauto
    rcases edge_cases e he with h | h | h | h
    · apply hS
      have b1 : ¬ 16 ≤ eu e := by omega
      have b2 : ¬ 16 ≤ ev e := by omega
      have b3 : ¬ 34 ≤ eu e := by omega
      have b4 : ¬ 34 ≤ ev e := by omega
      simp [h, b1, b2, b3, b4]
    · have b1 : ¬ eu e < 16 := by omega
      have b2 : ¬ ev e < 16 := by omega
      have b3 : ¬ 34 ≤ eu e := by omega
      have b4 : ¬ 34 ≤ ev e := by omega
      have : x e = false := hS1 e he c14 c19 c51 c52 (by simpa [h, b1, b2, b3, b4] using hS)
      simp [hxe] at this
    · have b1 : ¬ eu e < 16 := by omega
      have b2 : ¬ ev e < 16 := by omega
      have b3 : ¬ eu e < 34 := by omega
      have b4 : ¬ ev e < 34 := by omega
      have : x e = false := hS2 e he c4 c24 c51 c52 (by simpa [h, b1, b2, b3, b4] using hS)
      simp [hxe] at this
    · omega
  have p0a : ¬ (x 4 = true ∧ x 14 = true ∧ x 19 = false ∧ x 24 = false) := by
    rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨_, _, _, _, h⟩ := check_sound hd hc tree0a (2 ^ 4 + 2 ^ 14) (2 ^ 19 + 2 ^ 24)
      (agree_two h1 h2 h3 h4 (by decide) (by decide)) check0a
    simp at h
  have p0b : ¬ (x 4 = false ∧ x 14 = false ∧ x 19 = true ∧ x 24 = true) := by
    rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨_, _, _, _, h⟩ := check_sound hd hc tree0b (2 ^ 19 + 2 ^ 24) (2 ^ 4 + 2 ^ 14)
      (agree_two h3 h4 h1 h2 (by decide) (by decide)) check0b
    simp at h
  have p1 : (x 14 = true ∧ x 19 = true ∧ x 51 = false ∧ x 52 = false) ∨
      Outcome x 14 19 51 52 30 29 := by
    obtain ⟨t, f, S, ha, h⟩ := check_sound hd hc tree1 0 0 (agree_zero x) check1
    simp only [outcome', Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · exact .inl ⟨ha.1 _ h.1.1.1, ha.1 _ h.1.1.2, ha.2 _ h.1.2, ha.2 _ h.2⟩
    · exact .inr (outcome_spec ha h)
  have p2 : Outcome x 4 24 51 52 47 48 := by
    obtain ⟨t, f, S, ha, h⟩ := check_sound hd hc tree2 0 0 (agree_zero x) check2
    exact outcome_spec ha h
  -- the second middle piece alone
  have q2 : x 4 = false → x 24 = false → x 51 = false → x 52 = false → False := by
    intro h1 h2 h3 h4
    refine key (fun _ => False) (fun _ => True) False ⟨40, by simp⟩ ⟨0, by simp⟩ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ <;> simp [h1, h2, h3, h4]
  -- the first piece alone
  have q0 : x 4 = false → x 14 = false → x 19 = false → x 24 = false → False := by
    intro h1 h2 h3 h4
    refine key (fun _ => False) (fun _ => False) True ⟨0, by simp⟩ ⟨40, by simp⟩ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ <;> simp [h1, h2, h3, h4]
  -- the first two pieces
  have q01 : x 4 = false → x 24 = false → x 51 = true → x 52 = true → x 14 = true → x 19 = true →
      Outcome x 14 19 51 52 30 29 → False := by
    intro h1 h2 h3 h4 h5 h6 h
    simp only [Outcome, h3, h4, h5, h6] at h
    simp only [Bool.true_eq_false, false_and, and_false, true_and, false_or] at h
    obtain ⟨S, s1, s2, s3, s4, s5, s6, s7⟩ := h
    exact key S (fun _ => False) True ⟨0, by simp⟩ ⟨40, by simp⟩
      (fun e he h14 h19 _ _ => s7 e he h14 h19) (by simp) (by simp [h1]) (by simp [s1])
      (by simp [s2]) (by simp [h2]) (by simp [s3]) (by simp [s4])
  rcases p2 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
    ⟨h1, h2, h3, h4, S2, s1, s2, s3, s4, s5, s6, s7⟩
  · exact q2 h1 h2 h3 h4
  · rcases p1 with h | h
    · simp [h3] at h
    · have h' := h
      simp only [Outcome, h3, h4] at h'
      rcases h' with h' | h' | h' | h' | h'
      · simp at h'
      · exact q0 h1 h'.1 h'.2.1 h2
      · simp at h'
      · simp at h'
      · exact q01 h1 h2 h3 h4 h'.1 h'.2.1 h
  · simp only [Outcome, h3, h4] at p1
    simp at p1
    exact p0b ⟨h1, p1.1, p1.2, h2⟩
  · simp only [Outcome, h3, h4] at p1
    simp at p1
    exact p0a ⟨h1, p1.1, p1.2, h2⟩
  · have s7' : ∀ e < 81, e ≠ 4 → e ≠ 24 → e ≠ 51 → e ≠ 52 →
        ¬ (S2 (eu e) ↔ S2 (ev e)) → x e = false := fun e he h4 h24 _ _ => s7 e he h4 h24
    simp only [Outcome, h3, h4] at p1
    simp only [Bool.true_eq_false, and_false, true_and, false_or, and_true] at p1
    rcases p1 with ⟨h5, h6⟩ | ⟨h5, h6, S, r1, r2, r3, r4, r5, r6, r7⟩
    · exact key (fun _ => False) S2 True ⟨0, by simp⟩ ⟨20, by simp⟩ (by simp) s7'
        (by simp [s1]) (by simp [h5]) (by simp [h6]) (by simp [s2]) (by simp [s5]) (by simp [s6])
    · exact key S S2 True ⟨0, by simp⟩ ⟨32, by simp [r3]⟩
        (fun e he h14 h19 _ _ => r7 e he h14 h19) s7'
        (by simp [s1]) (by simp [r1]) (by simp [r2]) (by simp [s2]) (by simp [r3, s5])
        (by simp [r4, s6])

end ConnectedEdgePartitions.Horton

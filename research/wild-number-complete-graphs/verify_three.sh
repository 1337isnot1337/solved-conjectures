#!/usr/bin/env bash
# From lean/ run lake env bash ../research/wild-number-complete-graphs/verify_three.sh
# Includes the ordinary colouring statements and both cut lower bounds.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
export LEAN_PATH="$work:$LEAN_PATH"
export LEAN_NUM_THREADS=1

modules=(WildFourDefs WildFourMass WildFourBase
         WildThreeDefs WildThreeIncidence WildThreeSeed WildThreeBudget WildThreeRuns
         WildThreePartition WildThreeFills WildThreeSides WildThreeBad WildThree
         WildEighteenIncidence WildEighteenSeed WildEighteen
         WildProjectionDefs WildProjectionSeed WildProjectionRoles WildProjectionPrice
         WildProjectionSides WildProjectionWords WildProjectionCount WildProjectionRegular
         WildProjectionNonhome WildProjectionHome WildProjectionFormula WildProjectionBudget
         WildProjectionPlan WildProjectionCasesA WildProjectionCasesB WildProjectionCasesC
         WildProjectionCertificate WildProjection
         WildComplete WildThreeLower WildTeamColours WildColourCuts WildThreeExact)
for module in "${modules[@]}"; do
    cp "$here/$module.lean" .
    lean -j1 -M5000 -DwarningAsError=true -o "$module.olean" "$module.lean"
done

# Check the principal statements independently of the proofs.
cat > Audit.lean <<'LEAN'
import WildThreeExact

section
open Finset WildFour WildFour.Factorization
open scoped Classical

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C]
    {F : Factorization V C} {z : V} {A B D : Finset V}

omit [Fintype V] in
example (t : ThreeTeams z A B D)
    (hm : (univ.filter (fun c => ¬F.RegularThree z A B D c)).card ≤ 2) :
    ∃ L : Finset (Finset (Finset V)), 228096 ≤ L.card ∧
      ∀ P ∈ L, SevenTriples z P ∧
        ∃ T ∈ P, ∀ c, ¬ ∃ U ⊆ P.erase T, U.Nonempty ∧ F.ThreeClosed z c (U.biUnion id) :=
  t.many hm

example (t : ThreeTeams z A B D)
    (hm : (univ.filter (fun c => ¬F.RegularThree z A B D c)).card ≤ 2) :
    (∃ E : Finset (Finset V), E.card = 14 ∧
      (∀ e ∈ E, e.card = 2 ∧ z ∉ e) ∧
      ∀ c : C, ∀ A : Finset V, z ∉ A → A.Nonempty → (univ.erase z \ A).Nonempty →
        ∃ x ∈ A, ∃ y ∈ univ.erase z \ A, F.mate c x = y ∨ ({x,y} : Finset V) ∈ E) ∧
    (∃ E : Finset (Finset V), E.card = 14 ∧ (∀ e ∈ E, e.card = 2) ∧
      ∀ c : C, ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty →
        ∃ x ∈ A, ∃ y ∈ Aᶜ, F.mate c x = y ∨ ({x,y} : Finset V) ∈ E) :=
  t.fourteen hm

omit [Fintype V] in
example (t : ThreeTeams z A B D)
    (rd : ∀ c, F.mate c z ∈ D → F.RegularThree z A B D c)
    (hm : (univ.filter (fun c => ¬F.RegularThree z A B D c)).card ≤ 3) :
    ∃ L : Finset (Finset (Finset V)), 8451 ≤ L.card ∧
      ∀ P ∈ L, SevenTriples z P ∧
        ∃ T ∈ P, ∀ c, ¬ ∃ U ⊆ P.erase T, U.Nonempty ∧ F.ThreeClosed z c (U.biUnion id) :=
  t.many18 rd hm

example (t : ThreeTeams z A B D)
    (rd : ∀ c, F.mate c z ∈ D → F.RegularThree z A B D c)
    (hm : (univ.filter (fun c => ¬F.RegularThree z A B D c)).card ≤ 3) :
    (∃ E : Finset (Finset V), E.card = 14 ∧
      (∀ e ∈ E, e.card = 2 ∧ z ∉ e) ∧
      ∀ c : C, ∀ A : Finset V, z ∉ A → A.Nonempty → (univ.erase z \ A).Nonempty →
        ∃ x ∈ A, ∃ y ∈ univ.erase z \ A, F.mate c x = y ∨ ({x,y} : Finset V) ∈ E) ∧
    (∃ E : Finset (Finset V), E.card = 14 ∧ (∀ e ∈ E, e.card = 2) ∧
      ∀ c : C, ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty →
        ∃ x ∈ A, ∃ y ∈ Aᶜ, F.mate c x = y ∨ ({x,y} : Finset V) ∈ E) :=
  t.fourteen18 rd hm

omit [Fintype V] in
example (t : ThreeTeams z A B D)
    (hm : (univ.filter (fun c => ¬F.RegularThree z A B D c)).card ≤ 3) :
    ∃ L : Finset (Finset (Finset V)), 1008 ≤ L.card ∧
      ∀ P ∈ L, SevenTriples z P ∧
        ∃ T ∈ P, ∀ c, ¬ ∃ U ⊆ P.erase T, U.Nonempty ∧ F.ThreeClosed z c (U.biUnion id) :=
  t.many_projection hm

example (t : ThreeTeams z A B D)
    (hm : (univ.filter (fun c => ¬F.RegularThree z A B D c)).card ≤ 3) :
    (∃ E : Finset (Finset V), E.card = 14 ∧
      (∀ e ∈ E, e.card = 2 ∧ z ∉ e) ∧
      ∀ c : C, ∀ A : Finset V, z ∉ A → A.Nonempty → (univ.erase z \ A).Nonempty →
        ∃ x ∈ A, ∃ y ∈ univ.erase z \ A, F.mate c x = y ∨ ({x,y} : Finset V) ∈ E) ∧
    (∃ E : Finset (Finset V), E.card = 14 ∧ (∀ e ∈ E, e.card = 2) ∧
      ∀ c : C, ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty →
        ∃ x ∈ A, ∃ y ∈ Aᶜ, F.mate c x = y ∨ ({x,y} : Finset V) ∈ E) :=
  t.fourteen_projection hm

omit [Fintype V] in
example {M : Fin 3 → Finset V} {E : Fin 3 → C}
    (h : F.ThreeHomes z M E) : F.ManySeven z 1008 := h.many
end

namespace WildFour
open Finset Factorization

variable {V C : Type*} [DecidableEq V] [Fintype V] (E : Finset (Finset V))

example (edges : ∀ e ∈ E, e.card = 2)
    (pairs : ∀ P : Finset V, P.card = 2 → ∃ u ∈ P, ∃ v ∉ P, ({u,v} : Finset V) ∈ E) :
    2 * (Fintype.card V - 1) ≤ 3 * E.card := pair_cut_lower edges pairs

section
variable (F : Factorization V C) (z : V)

example (hv : 3 ≤ Fintype.card V) (edges : ∀ e ∈ E, e.card = 2)
    (win : ∀ c : C, ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty →
      ∃ x ∈ A, ∃ y ∈ Aᶜ, F.mate c x = y ∨ ({x,y} : Finset V) ∈ E) :
    2 * (Fintype.card V - 1) ≤ 3 * E.card := F.full_lower hv edges win

example (hv : 4 ≤ Fintype.card V) (edges : ∀ e ∈ E, e.card = 2 ∧ z ∉ e)
    (win : ∀ c : C, ∀ A : Finset V, z ∉ A → A.Nonempty → (univ.erase z \ A).Nonempty →
      ∃ x ∈ A, ∃ y ∈ univ.erase z \ A, F.mate c x = y ∨ ({x,y} : Finset V) ∈ E) :
    2 * (Fintype.card V - 1) ≤ 3 * E.card := F.deleted_lower z hv edges win

example (hv : Fintype.card V = 22) (win : F.Winning14 z) :
    F.Winning14 z ∧ ∀ E : Finset (Finset V), (∀ e ∈ E, e.card = 2 ∧ z ∉ e) →
      (∀ c : C, ∀ A : Finset V, z ∉ A → A.Nonempty → (univ.erase z \ A).Nonempty →
        ∃ x ∈ A, ∃ y ∈ univ.erase z \ A, F.mate c x = y ∨ ({x,y} : Finset V) ∈ E) →
      14 ≤ E.card := win.exact hv

example (hv : Fintype.card V = 22) (win : F.Winning14 z) :
    F.FullWinning14 ∧ ∀ E : Finset (Finset V), (∀ e ∈ E, e.card = 2) →
      (∀ c : C, ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty →
        ∃ x ∈ A, ∃ y ∈ Aᶜ, F.mate c x = y ∨ ({x,y} : Finset V) ∈ E) →
      14 ≤ E.card := win.restore.exact hv
end

section
variable [Fintype C] (col : V → V → C) (sym : ∀ x y, col x y = col y x)
    (inj : ∀ x y w, x ≠ y → x ≠ w → col x y = col x w → y = w)
    (edges : ∀ e ∈ E, e.card = 2)
    (win : ∀ c : C, ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty →
      ∃ x ∈ A, ∃ y ∈ Aᶜ, col x y = c ∨ ({x,y} : Finset V) ∈ E)

include sym inj edges win

example (nv : 3 ≤ Fintype.card V) (nc : Fintype.card V ≤ Fintype.card C) :
    2 * Fintype.card V ≤ 3 * E.card := colour_lower col nv nc sym inj edges win

example (nv : Fintype.card V = 21) (nc : Fintype.card C = 21) :
    14 ≤ E.card := colour_lower21 col nv nc sym inj edges win

example (nv : Fintype.card V = 22) (nc : Fintype.card C = 21) :
    14 ≤ E.card := colour_lower22 col nv nc sym inj edges win
end

end WildFour

namespace CheckColours
open WildFour Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C]
variable (col : V → V → C)

/-- The hypotheses expressed on the original edges, independent of the
completion, regular-colour predicate and partition definitions. -/
private def rawTeams (U A B D : Finset V) (X : Finset C) : Prop :=
  let misses (c : C) (T : Finset V) :=
    ∃ x ∈ T, ∀ y ∈ U, x ≠ y → col x y ≠ c
  let across (c : C) (S T : Finset V) := ∀ x ∈ S, ∃ y ∈ T, col x y = c
  (∀ c ∉ X, (misses c A → across c B D) ∧ (misses c B → across c D A) ∧
    (misses c D → across c A B)) ∧
  X.card ≤ 3

private def exact14 : Prop :=
  let wins (E : Finset (Finset V)) :=
    (∀ e ∈ E, e.card = 2) ∧ ∀ c : C, ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty →
      ∃ x ∈ S, ∃ y ∈ Sᶜ, col x y = c ∨ ({x,y} : Finset V) ∈ E
  (∃ E : Finset (Finset V), E.card = 14 ∧ wins E) ∧
    ∀ E : Finset (Finset V), wins E → 14 ≤ E.card

example (nv : Fintype.card V = 21) (nc : Fintype.card C = 21)
    (sym : ∀ x y, col x y = col y x)
    (inj : ∀ x y w, x ≠ y → x ≠ w → col x y = col x w → y = w)
    (A B D : Finset V) (X : Finset C) (sa : A.card = 7) (sb : B.card = 7) (sd : D.card = 7)
    (ab : Disjoint A B) (ad : Disjoint A D) (bd : Disjoint B D) (all : A ∪ B ∪ D = univ)
    (good : rawTeams col univ A B D X) : exact14 col :=
  wild21 col nv nc sym inj (A := A) (B := B) (D := D) ⟨sa,sb,sd,ab,ad,bd,all⟩ ⟨X,good⟩

example (nv : Fintype.card V = 22) (nc : Fintype.card C = 21)
    (sym : ∀ x y, col x y = col y x)
    (inj : ∀ x y w, x ≠ y → x ≠ w → col x y = col x w → y = w)
    (z : V) (A B D : Finset V) (X : Finset C) (sa : A.card = 7) (sb : B.card = 7)
    (sd : D.card = 7) (ab : Disjoint A B) (ad : Disjoint A D) (bd : Disjoint B D)
    (all : A ∪ B ∪ D = univ.erase z)
    (good : rawTeams col (univ.erase z) A B D X) : exact14 col :=
  wild22 col nv nc sym inj z (A := A) (B := B) (D := D) ⟨sa,sb,sd,ab,ad,bd,all⟩ ⟨X,good⟩

end CheckColours
LEAN

# Audit all public theorems in the 39 modules, including the three dependencies.
for module in "${modules[@]}"; do
    awk '
        /^namespace / { depth++; ns[depth]=ns[depth-1] $2 "." }
        /^section( |$)/ { depth++; ns[depth]=ns[depth-1] }
        /^end( |$)/    { depth-- }
        { sub(/^@\[simp\][[:space:]]+/, "") }
        /^(theorem|lemma) / { print "#print axioms " ns[depth] $2 }
    ' "$module.lean" >> Audit.lean
done
test "$(grep -c '^example ' Audit.lean)" -eq 17
test "$(grep -c '^#print axioms ' Audit.lean)" -eq 330
lean -j1 -M5000 -DwarningAsError=true Audit.lean | tee audit.txt
allowed='does not depend on any axioms$|depends on axioms: \[propext(, Classical\.choice)?(, Quot\.sound)?\]$'
test "$(grep -Ec "$allowed" audit.txt)" -eq 330
leanchecker -v "${modules[@]}"

import WildTeamsCounts

/-!
# Relative permutations of a regular split

Read a crossing colour at row f and find its column in row e. The
resulting permutation is P e f. The matching M e f on columns uses
the internal colour of the pair of rows.
-/

namespace WildFour.Factorization
open Finset

variable {X Y : Type*}

/-- The matching is only used at pairs of distinct rows. -/
structure LatinPairs (X Y : Type*) where
  P : Y → Y → Equiv.Perm X
  M : Y → Y → X → X
  self : ∀ e x, P e e x = x
  comp : ∀ e f g x, P e f (P f g x) = P e g x
  inj : ∀ e x, Function.Injective fun f => P e f x
  invol : ∀ e f, e ≠ f → Function.Involutive (M e f)
  free : ∀ e f, e ≠ f → ∀ x, M e f x ≠ x
  swap : ∀ e f, e ≠ f → ∀ x, M e f x = M f e x
  distinct : ∀ e f g, f ≠ e → g ≠ e → f ≠ g → ∀ x, M e f x ≠ M e g x

/-- An independent set for both the permutation and the matching. -/
def Avoids (P : Equiv.Perm X) (M : X → X) (I : Finset X) : Prop :=
  ∀ x ∈ I, P x ∉ I ∧ M x ∉ I

/-- Each point is on a four-cycle. -/
def Fours (P : Equiv.Perm X) : Prop :=
  (∀ x, P (P (P (P x))) = x) ∧ (∀ x, P (P x) ≠ x)

/-- Squares have no common matching edge. -/
def Apart (P Q : Equiv.Perm X) : Prop :=
  ∀ x, P (P x) ≠ Q (Q x)

end WildFour.Factorization

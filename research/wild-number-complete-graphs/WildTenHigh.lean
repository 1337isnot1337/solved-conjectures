import WildTenCounts
import WildTenTwoSeven

/-!
# Exterior stars on the seven prescribed vertices

For each threshold, the exterior stars with increments below that
threshold carry a specified total deficit. The same family pays the
deficits at all smaller thresholds.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C]
    (F : Factorization V C) {O : Finset V}

/-- A threshold family records just the centres with small increments.
Natural subtraction makes every larger increment contribute zero. -/
def TenQuota (O L : Finset V) (b : ℕ) : Prop :=
  L ⊆ Oᶜ ∧
  (∀ x ∈ L, (F.collisions (insert x O)).card < b + (F.collisions O).card) ∧
  ∀ a ≤ b, 9 * a + 4 * (F.collisions O).card ≤
    105 + ∑ x ∈ L, (a + (F.collisions O).card - (F.collisions (insert x O)).card)

theorem ten_quota (nv : Fintype.card V = 16) (size : O.card = 7) (b : ℕ) :
    ∃ L, F.TenQuota O L b := by
  let D := (F.collisions O).card
  let w (x : V) := (F.collisions (insert x O)).card
  let L := Oᶜ.filter fun x => w x < b + D
  refine ⟨L, filter_subset _ _, fun _ hx => (mem_filter.mp hx).2, ?_⟩
  intro a ha
  have same : (∑ x ∈ L, (a + D - w x)) = ∑ x ∈ Oᶜ, (a + D - w x) := by
    apply sum_subset (filter_subset _ _)
    intro x hx out
    have large : ¬ w x < b + D := fun lt => out (mem_filter.mpr ⟨hx, lt⟩)
    omega
  have total : (∑ _ ∈ Oᶜ, (a + D)) ≤ ∑ x ∈ Oᶜ, (w x + (a + D - w x)) :=
    sum_le_sum fun x _ => by omega
  rw [sum_const, nsmul_eq_mul, card_compl, nv, size, sum_add_distrib, ← same] at total
  have ext : (∑ x ∈ Oᶜ, w x) = 105 + 5 * D := F.extension_seven_sum nv size
  rw [ext] at total
  change 9 * a + 4 * D ≤ 105 + ∑ x ∈ L, (a + D - w x)
  omega

/-- The finite test excludes actual families meeting the two consecutive
thresholds. It also checks the local winning tests at ordinary roots. -/
def TenHighTest : Prop :=
  Fintype.card V = 16 → Fintype.card C = 15 →
  ∀ O : Finset V, F.TenStrong O → 10 ≤ (F.collisions O).card →
    ((∀ X ⊆ O, X.card = 5 → 2 ≤ (F.collisions X).card) → 14 ≤ (F.collisions O).card) →
    (F.collisions O).card < 21 →
    ∀ L, F.TenQuota O L ((105 - 4 * (F.collisions O).card) / 9 + 2) → False

/-- The five-set lower bound starts the high case at fourteen. At weight
twenty-one equality already forces all internal colours to be tripled. -/
theorem ten_high (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (test : F.TenHighTest) (strong : F.TenStrong O) : F.TenFull O := by
  have high (five : ∀ X ⊆ O, X.card = 5 → 2 ≤ (F.collisions X).card) :
      14 ≤ (F.collisions O).card := by
    have total : (∑ _ ∈ O.powersetCard 5, 2) ≤
        ∑ X ∈ O.powersetCard 5, (F.collisions X).card :=
      sum_le_sum fun X h => five X (mem_powersetCard.mp h).1 (mem_powersetCard.mp h).2
    rw [sum_const, nsmul_eq_mul, card_powersetCard, F.collision_sum _ _ (by decide),
      strong.size, show Nat.choose 7 5 = 21 by decide,
      show Nat.choose (7 - 4) (5 - 4) = 3 by decide] at total
    omega
  apply F.ten_full strong.size
  by_contra! small
  obtain ⟨L, quota⟩ := F.ten_quota nv strong.size ((105 - 4 * (F.collisions O).card) / 9 + 2)
  exact test nv nc O strong (F.ten_start nv strong.toTenBounds) high small L quota

end WildFour.Factorization

import WildTeamsFees

/-!
# Averaging over the second seed

The index set G consists of good second seeds. Each of the special
colours gives a marking for each seed. Only upper bounds on their
multiplicities are needed. The two assignments need not be independent.
-/

namespace WildExchange.Teams
open Finset

deriving instance DecidableEq for Marking

private theorem nodup : markings.Nodup := by decide +kernel

structure Special where
  r : Fin 6
  t : Fin 2
  u : Fin 2
  rev : Bool
  ok : possible r.val (t.val+1) u.val

def Special.model (q : Special) : Model := ⟨q.r.val,q.t.val+1,q.u.val,q.rev⟩

variable {S : Type*} (G : Finset S)

structure Distribution (q : Special) (p : S → Marking) : Prop where
  valid : ∀ s ∈ G, p s ∈ markings
  count : ∀ y ∈ markings, (G.filter fun s => p s = y).card ≤ q.model.ways y

variable {G} {p q : S → Marking} {a b : Special}

theorem sum_special (h : Distribution G a p) :
    unitCost * (∑ s ∈ G, cost a.model (p s)) ≤
      (∑ s ∈ G, (p s).allowance)*fillings + 9900000*fillings := by
  let f (y : Marking) := unitCost * cost a.model y - y.allowance * fillings
  have total : (∑ s ∈ G, f (p s)) ≤ excess a.model := by
    have maps : ∀ s ∈ G, p s ∈ markings.toFinset :=
      fun s hs => List.mem_toFinset.mpr (h.valid s hs)
    rw [← sum_fiberwise_of_maps_to' maps f]
    unfold excess
    rw [← List.sum_toFinset _ nodup]
    apply sum_le_sum
    intro y hy
    rw [sum_const,Nat.nsmul_eq_mul]
    have le := Nat.mul_le_mul_right (f y) (h.count y (List.mem_toFinset.mp hy))
    refine le.trans ?_
    dsimp only [f]
    split
    · rw [‹a.model.ways y = 0›,zero_mul]
    exact le_rfl
  have lim : excess a.model ≤ 9900000*fillings :=
    (exceptional a.r a.t a.u a.rev a.ok).2
  have t (s : S) (_ : s ∈ G) :
      unitCost * cost a.model (p s) ≤ (p s).allowance*fillings + f (p s) := by
    unfold f
    omega
  have all := sum_le_sum t
  rw [← mul_sum,sum_add_distrib,← sum_mul] at all
  exact all.trans (Nat.add_le_add_left (total.trans lim) _)

def chargeAt (R : Family) (m n : Model) (u v : Marking) :=
  (∑ c, (R c).cost) + cost m u + cost n v

theorem sum_bound {R : S → Family} (balanced : ∀ s ∈ G, Balanced (R s) (p s) (q s))
    (rare : Rare G R) (left : Distribution G a p) (right : Distribution G b q) :
    unitCost * (∑ s ∈ G, chargeAt (R s) a.model b.model (p s) (q s)) ≤
      (G.card*865077 + 51591600)*fillings := by
  have total := sum_le_sum fun s hs => balance (balanced s hs)
  rw [sum_add_distrib,← mul_sum,← sum_mul,← sum_mul,sum_add_distrib,
    sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at total
  have c := Nat.mul_le_mul_right fillings (charges_le rare)
  have l := sum_special left
  have r := sum_special right
  simp only [chargeAt,sum_add_distrib,Nat.mul_add]
  rw [Nat.add_mul,Nat.add_mul] at total
  rw [Nat.add_mul]
  unfold fillings at *
  simp only [show Nat.factorial 9 = 362880 by decide] at *
  omega

/-- Convert the upper bound on closed sides into a total for all the
good seeds and a proportion at one of them. Each filling with any failure
must be counted by at least one of the closed-side costs. -/
theorem enough {R : S → Family} (balanced : ∀ s ∈ G, Balanced (R s) (p s) (q s))
    (rare : Rare G R) (left : Distribution G a p) (right : Distribution G b q)
    (many : 643 ≤ G.card) (wins : S → ℕ)
    (cover : ∀ s ∈ G, fillings ≤ wins s + chargeAt (R s) a.model b.model (p s) (q s)) :
    35000000 * fillings ≤ unitCost * (∑ s ∈ G, wins s) ∧
    ∃ s ∈ G, 54000 * fillings ≤ unitCost * wins s := by
  have bound := sum_bound balanced rare left right
  have all := sum_le_sum cover
  rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib] at all
  have h : (35000000*fillings ≤ unitCost * (∑ s ∈ G, wins s)) ∧
      G.card*(54000*fillings) ≤ unitCost * (∑ s ∈ G, wins s) := by
    unfold unitCost fillings at *
    simp only [show Nat.factorial 9 = 362880 by decide] at *
    omega
  refine ⟨h.1,?_⟩
  by_contra! bad
  have ne : G.Nonempty := card_pos.mp (by omega)
  have small := sum_lt_sum_of_nonempty ne bad
  rw [← mul_sum,sum_const,Nat.nsmul_eq_mul] at small
  exact (not_lt_of_ge h.2) small
end WildExchange.Teams

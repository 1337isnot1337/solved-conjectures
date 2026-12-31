import WildThirdChoice
import WildTeamsOrbits

/-! # From per-colour counts to surviving ordered layouts -/

namespace WildExchange.Teams.Third
open Finset WildFour Cyclic

variable {S C : Type*} [Fintype C] (F : Factorization Point C)
    (G : Finset S) (L : S → Finset Line)

structure Index (C : Type*) (b : Mode) where
  old : Fin (Third.old b) → C
  special : Fin (exceptions b) → C
  covers : ∀ c, (∃ j, c = old j) ∨ ∃ j, c = special j

/-- Inputs for one orientation, one choice of fixed marks and
one labelling of the special colours. -/
structure Allocation (mode : Mode) (p : ListOfJobs mode) where
  ids : Index C mode
  R : S → Old mode
  E : S → New mode
  sizeG : G.card = minimum mode
  saving : ∀ s ∈ G, Saved mode (R s)
  marked : ∀ s ∈ G, Marks (R s) (E s)
  extra : Surcharges G mode R
  distribution : ∀ j, Assigned G (work mode p j) fun s => E s j
  size : ∀ s ∈ G, (L s).card = fillings
  regular : ∀ s ∈ G, ∀ j, (loss F (L s) (ids.old j)).card ≤ exactCost (R s j)
  special : ∀ s ∈ G, ∀ j, (loss F (L s) (ids.special j)).card ≤ (E s j).cost

variable {mode : Mode} {p : ListOfJobs mode}

private theorem cover (a : Allocation F G L mode p) (s : S) (hs : s ∈ G) :
    fillings ≤ (wins F (L s)).card + expense (a.R s) (a.E s) := by
  classical
  let U := univ.biUnion fun i => loss F (L s) (a.ids.old i)
  let V := univ.biUnion fun i => loss F (L s) (a.ids.special i)
  have incl : L s ⊆ wins F (L s) ∪ (U ∪ V) := by
    intro P hp
    by_cases eq : bad F P = ∅
    · exact mem_union_left _ ((mem_wins F _ _).mpr ⟨hp,eq⟩)
    obtain ⟨c,hc⟩ := nonempty_iff_ne_empty.mpr eq
    have h : P ∈ loss F (L s) c := mem_filter.mpr ⟨hp,hc⟩
    apply mem_union_right
    rcases a.ids.covers c with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)
  rw [← a.size s hs]
  refine (card_le_card incl).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  exact (card_union_le U V).trans (Nat.add_le_add
    (card_biUnion_le.trans (sum_le_sum fun i _ => a.regular s hs i))
    (card_biUnion_le.trans (sum_le_sum fun i _ => a.special s hs i)))

def creditTotal (a : Mode) := (margin a + minimum a * cap a) * fillings

private theorem net {n w u z : ℕ} (size : n = minimum mode)
    (cov : n*fillings ≤ w + u)
    (pay : unitCost * u ≤ (n * (base mode + z) + extraCost mode) * fillings) :
    creditTotal mode ≤ unitCost * w + minimum mode * z * fillings := by
  have f : fillings = 47784725839872000 := by decide
  subst n
  cases mode <;> simp only [minimum,cap,extraCost,margin,unitCost,f,creditTotal,base,credit,
    old] at cov pay ⊢ <;> omega

theorem average (r : Rates) (a : Allocation F G L mode p) :
    creditTotal mode ≤ unitCost * (∑ s ∈ G, (wins F (L s)).card) +
      minimum mode * invoice (b := mode) p * fillings := by
  have h := sum_le_sum (cover F G L a)
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at h
  exact net a.sizeG h (total_charge a.marked a.extra a.saving _ _
    a.distribution a.sizeG.ge (compare_all r _ _))

end WildExchange.Teams.Third

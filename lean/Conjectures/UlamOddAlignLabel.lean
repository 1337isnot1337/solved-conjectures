import Conjectures.UlamOddAlignHit

namespace Ulam.Odd.Align
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {d : ℕ} {R : System V}
    {l : Finset V → Finset V} {L : ℝ}

structure Labels (d : ℕ) (R : System V) (l : Finset V → Finset V) (L : ℝ) : Prop where
  light : ∀ e ∈ R, ((l e).card:ℝ) ≤ L
  bound : ∀ s : Finset V, ∀ i, s.card = d →
    ((R.filter fun e => s ⊆ e ∧ i ∈ l e).card:ℝ) ≤ L

def forbidden (R : System V) (l : Finset V → Finset V) (s I : Finset V) :=
  R.filter (fun e => s ⊆ e ∧ ¬ Disjoint I (l e))

theorem Labels.cost (h : Labels d R l L) {s I : Finset V} (hs : s.card = d) :
    ((forbidden R l s I).card:ℝ) ≤ I.card * L := by
  let E (i : V) := R.filter fun e => s ⊆ e ∧ i ∈ l e
  have sub : forbidden R l s I ⊆ I.biUnion E := by
    intro e m
    obtain ⟨a,b,c⟩ := mem_filter.mp m
    obtain ⟨i,p,q⟩ := not_disjoint_iff.mp c
    exact mem_biUnion.mpr ⟨i,p,mem_filter.mpr ⟨a,b,q⟩⟩
  refine le_trans (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)) ?_
  rw [Nat.cast_sum]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=I) fun i _ => h.bound s i hs

theorem Labels.mono {T : System V} (h : Labels d R l L) (sub : T ⊆ R) :
    Labels d T l L := by
  exact ⟨fun _ m => h.light _ (sub m),fun s i hs => le_trans
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sub))) (h.bound s i hs)⟩

variable [Fintype V]

def badPoint (R : System V) (l : Finset V → Finset V) (s I : Finset V) :=
  univ.filter fun x => x ∉ s ∧ insert x s ∈ R ∧ ¬ Disjoint I (l (insert x s))

theorem Labels.bad (h : Labels d R l L) {s I : Finset V} (hs : s.card = d) :
    ((badPoint R l s I).card:ℝ) ≤ I.card*L := by
  refine le_trans (Nat.cast_le.mpr ?_) (h.cost hs)
  apply card_le_card_of_injOn (fun x => insert x s)
  · intro x m
    obtain ⟨_,_,a,b⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨a,subset_insert _ _,b⟩
  intro x m y _ e
  change insert x s = insert y s at e
  have k : x ∈ insert y s := e ▸ mem_insert_self x s
  exact (mem_insert.mp k).resolve_right (mem_filter.mp m).2.1

end
end Ulam.Odd.Align

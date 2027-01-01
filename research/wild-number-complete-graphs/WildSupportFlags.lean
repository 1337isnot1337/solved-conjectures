import WildSupportSquares
import WildFourBase

/-!
# Root mates and ordinary edges inside a triple

The two bits used for mixed products with the support indicator
record an ordinary internal edge and the presence of the root mate.
-/

namespace WildFour.Factorization.Rooted.Design
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C]
  (F : Factorization V C) (z : V)

def internal (T : Finset V) (c : C) : ℕ := (F.ends T c).card / 2

def rootBit (T : Finset V) (c : C) : ℕ := if F.mate c z ∈ T then 1 else 0

omit [Fintype V] [Fintype C] in
theorem edge_count {T : Finset V} (ht : T.card = 3) (c : C) :
    (F.ends T c).card = 2 * internal F T c ∧ internal F T c ≤ 1 := by
  have h : (F.ends T c).card ≤ 3 := (card_filter_le _ _).trans_eq ht
  obtain ⟨a,b,d,ab,ad,bd,rfl⟩ := card_eq_three.mp ht
  unfold internal
  rw [F.insert_count (by simp [ab,ad]), F.insert_count (by simp [bd])] at h ⊢
  have e : (F.ends {d} c).card = 0 := by simp [ends,F.ne]
  rw [e] at h ⊢
  split_ifs at h ⊢ <;> omega

private theorem root_total {T : Finset V} (sub : T ⊆ pool z) :
    (∑ c, rootBit F z T c) = T.card := by
  unfold rootBit
  rw [← card_filter]
  refine card_bij (fun c _ => F.mate c z) (fun _ hc => (mem_filter.mp hc).2)
    (fun _ _ _ _ eq => F.colour_mate_inj z eq) ?_
  intro x hx
  have e := (F.edge (F.colour z x) z x (mem_erase.mp (sub hx)).1.symm).mp rfl
  exact ⟨F.colour z x,mem_filter.mpr ⟨mem_univ _,e.symm ▸ hx⟩,e⟩

private theorem totals {T : Finset V} (ht : T ∈ blocks F z) :
    (∑ c, internal F T c) = 3 ∧ (∑ c, rootBit F z T c) = 3 ∧
      (∑ c, internal F T c * rootBit F z T c) = wt F z T := by
  obtain ⟨sub,three,_⟩ := block F z ht
  refine ⟨?_, (root_total F z sub).trans three, ?_⟩
  · have h := F.mass T
    rw [sum_congr rfl (fun c _ => (edge_count F three c).1), ← mul_sum, three] at h
    omega
  rw [wt,doubles,card_filter]
  refine sum_congr rfl fun c _ => ?_
  have out : z ∉ T := fun hz => notMem_erase z _ (sub hz)
  rw [F.insert_count out, (edge_count F three c).1, rootBit]
  have := (edge_count F three c).2
  split_ifs <;> omega

variable [DecidableEq C]

/-- Integrate any function of the two flags over all supported triples
and all colours. The order in each argument pair is internal, root. -/
theorem flag_sum (nv : Fintype.card V = 34) (w : ℕ → ℕ → ℕ) :
    (∑ T ∈ blocks F z, ∑ c, w (internal F T c) (rootBit F z T c)) =
      (27 * (blocks F z).card + 528) * w 0 0 +
      (3 * (blocks F z).card - 528) * (w 1 0 + w 0 1) + 528 * w 1 1 := by
  have h (T) (ht : T ∈ blocks F z) (c) (_ : c ∈ (univ : Finset C)) :
      let i := internal F T c
      let r := rootBit F z T c
      w i r + (i+r) * w 0 0 + i*r*(w 1 0 + w 0 1) =
        w 0 0 + i*w 1 0 + r*w 0 1 + i*r*(w 0 0 + w 1 1) := by
    have hi := (edge_count F (block F z ht).2.1 c).2
    have hi' : internal F T c = 0 ∨ internal F T c = 1 := by omega
    dsimp only [rootBit]
    rcases hi' with e|e <;> rw [e] <;> split <;> ring
  have eq := sum_congr (s₁ := blocks F z) rfl fun T ht =>
    sum_congr (s₁ := univ) rfl (h T ht)
  simp only [sum_add_distrib, ← sum_mul, sum_const, Nat.nsmul_eq_mul, card_univ,
    colour_count F z nv] at eq
  have a := sum_congr (s₁ := blocks F z) rfl fun T ht => (totals F z ht).1
  have b := sum_congr (s₁ := blocks F z) rfl fun T ht => (totals F z ht).2.1
  have d := sum_congr (s₁ := blocks F z) rfl fun T ht => (totals F z ht).2.2
  rw [a,b,d,labels F z nv,sum_const_nat (fun _ _ => rfl)] at eq
  have ge := (block_bounds F z nv).1
  have recover : 3 * (blocks F z).card - 528 + 528 = 3 * (blocks F z).card := by omega
  nlinarith only [eq, congrArg (· * (w 1 0 + w 0 1)) recover]

end WildFour.Factorization.Rooted.Design

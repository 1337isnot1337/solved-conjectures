import Conjectures.JointWordExchanges

/-! A merger transports all old residue exchanges to the image slots.
A split transports them to the old slots and adds the exchange between
the two children. The new slot can be relabelled after the split. -/

namespace FerayNonpower.Joint

open Finset Equiv
open scoped Classical
noncomputable section

variable {P Ω G : Type*} [Fintype Ω] [AddCommGroup G]
  {X : Ω → P → G} {i j k l : P}

def joinedSlot (i j k : P) := if k = j then i else k

def pool (i j : P) (x : P → G) (t : P) :=
  if t = i then x i + x j else if t = j then 0 else x t

theorem pool_spike (h : i ≠ j) (k : P) (a : G) :
    pool i j (spike k a) = spike (joinedSlot i j k) a := by
  funext t
  by_cases hkj : k = j
  · subst k
    by_cases ht : t = i
    · simp [ht,pool,spike,h,joinedSlot]
    by_cases htj : t = j
    · simp [pool,spike,htj,h.symm,joinedSlot]
    simp [pool,spike,ht,htj,joinedSlot]
  by_cases ht : t = i
  · simp [ht,pool,spike,Ne.symm hkj,hkj,joinedSlot]
  by_cases htj : t = j
  · simp [htj,pool,spike,h.symm,Ne.symm hkj,hkj,joinedSlot]
  simp [pool,spike,ht,htj,hkj,joinedSlot]

theorem pool_exchange (h : i ≠ j) (k l : P) (a : G) (x : P → G) :
    pool i j (exchange k l a x) =
      exchange (joinedSlot i j k) (joinedSlot i j l) a (pool i j x) := by
  unfold exchange
  rw [← pool_spike h,← pool_spike h]
  funext t
  simp only [pool,Pi.sub_apply,Pi.add_apply]
  split
  · abel
  · split <;> simp

theorem Shares.pool (h : Shares X k l) (hij : i ≠ j) :
    Shares (fun w => Joint.pool i j (X w)) (joinedSlot i j k) (joinedSlot i j l) :=
  h.transport _ (fun x a => pool_exchange hij k l a x)

def branch (i : P) (a : G) (x : P → G) : Option P → G
  | none => a
  | some t => x t - spike i a t

theorem branch_exchange (i k l : P) (a b : G) (x : P → G) :
    branch i b (exchange k l a x) =
      exchange (some k) (some l) a (branch i b x) := by
  funext t
  cases t with
  | none => simp [branch,exchange,spike]
  | some t =>
    simp [branch,exchange,spike]
    abel

theorem branch_fresh (i : P) (a b : G) (x : P → G) :
    branch i (a+b) x = exchange none (some i) a (branch i b x) := by
  funext t
  cases t with
  | none => simp [branch,exchange,spike,add_comm]
  | some t =>
    by_cases ht : t = i
    · simp [branch,exchange,spike,ht]
      abel
    simp [branch,exchange,spike,ht]

variable [Fintype G]

def branched (i : P) (X : Ω → P → G) (w : Ω × G) := branch i w.2 (X w.1)

theorem Shares.branch (h : Shares X k l) (i : P) :
    Shares (branched i X) (some k) (some l) := by
  intro a f
  rw [mean_product,mean_product,mean_comm,mean_comm (f := fun w b => f (branched i X (w,b)))]
  apply congrArg uniformMean
  funext b
  simpa only [branched,branch_exchange] using h a (fun x => f (Joint.branch i b x))

theorem new_exchange (i : P) (X : Ω → P → G) : Shares (branched i X) none (some i) := by
  intro a f
  rw [mean_product,mean_product]
  apply congrArg uniformMean
  funext w
  simp only [branched,← branch_fresh]
  exact mean_equiv (Equiv.addLeft a) (fun b => f (branch i b (X w)))

omit [Fintype G] in
theorem Shares.relabel {Q : Type*} (h : Shares X i j) (e : P ≃ Q) :
    Shares (fun w => X w ∘ e.symm) (e i) (e j) := by
  apply h.transport (fun x => x ∘ e.symm)
  intro x a
  funext t
  obtain ⟨z,rfl⟩ := e.surjective t
  simp [exchange,spike]

end
end FerayNonpower.Joint

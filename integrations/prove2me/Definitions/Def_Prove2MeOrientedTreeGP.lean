import Mathlib

namespace Prove2MeOrientedTreeGP

def Walk {V : Type*} (E : V → V → Prop) (u v : V) (n : ℕ) : Prop :=
  ∃ w : Fin (n+1) → V, w 0=u ∧ w (Fin.last n)=v ∧ ∀ i : Fin n, E (w i.castSucc) (w i.succ)

def Reach {V : Type*} (E : V → V → Prop) (u v : V) : Prop := ∃ n, Walk E u v n

def IsGP {V : Type*} (E : V → V → Prop) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, u≠v → u≠w → v≠w →
    ¬ ∃ m n, Walk E u v m ∧ Walk E v w n ∧ ∀ l, Walk E u w l → m+n ≤ l

noncomputable def gp {V : Type*} [Fintype V] (E : V → V → Prop) : ℕ :=
  sSup {n | ∃ S : Finset V, IsGP E S ∧ n=S.card}

def Orientation {V : Type*} (G : SimpleGraph V) (E : V → V → Prop) : Prop :=
  ∀ u v, (G.Adj u v ↔ E u v ∨ E v u) ∧ ¬ (E u v ∧ E v u)


def ChainPartition {V : Type*} (E : V → V → Prop) (P : Finset (Finset V)) : Prop :=
  (∀ v : V, ∃! B : Finset V, B ∈ P ∧ v ∈ B) ∧
  ∀ B ∈ P, B.Nonempty ∧ ∀ u ∈ B, ∀ v ∈ B, Reach E u v ∨ Reach E v u

def PathCapacity {V : Type*} (E : V → V → Prop) (k : ℕ) (S : Finset V) : Prop :=
  ∀ (n : ℕ) (p : Fin (n+1) → V), Function.Injective p →
    (∀ i : Fin n, E (p i.castSucc) (p i.succ)) →
    (∀ I : Finset (Fin (n+1)), (∀ i ∈ I, p i ∈ S) → I.card ≤ k)

def EdgeLabels {V : Type*} (E : V → V → Prop) (k : ℕ) (a b : V → ℕ) : Prop :=
  (∀ v, a v ≤ b v ∧ b v ≤ k ∧ b v-a v ≤ 1) ∧ ∀ u v, E u v → b u ≤ a v

end Prove2MeOrientedTreeGP

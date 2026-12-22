import Conjectures.Erdos1032TableRows

namespace Erdos1032.Table
open Finset Function
open scoped Classical

/-- Each batch occupies its own rows. Only the sum of batch sizes and the
space for one extra row per batch enter the capacity estimate. -/
theorem place {H R m : ℕ} {B : Type} [Fintype B] (P : B → Type)
    [∀ b, Fintype (P b)] (_hH : 0 < H) (hR : 0 < R) (hm : 0 < m)
    (bound : Fintype.card B * (R*m) + (∑ b, Fintype.card (P b)) ≤ H*(R*m)) :
    ∃ e : (Σ b, P b) ↪ Fin H × Fin R × Fin m,
      ∀ b (i : P b) c (j : P c), (e ⟨b,i⟩).1 = (e ⟨c,j⟩).1 → b = c := by
  obtain ⟨r⟩ := rows P (Nat.mul_pos hR hm) bound
  let w (b) := (fit P hR hm b).some
  let idx (u : Σ b, P b) : Σ b, Fin (chunks P (R*m) b) := ⟨u.1,(w u.1 u.2).1⟩
  let f (u : Σ b, P b) := (r (idx u),(w u.1 u.2).2)
  have share (b : B) (i : P b) (c : B) (j : P c) (eq : (f ⟨b,i⟩).1 = (f ⟨c,j⟩).1) :
      b = c := congrArg Sigma.fst (r.injective eq)
  have inj : Injective f := by
    rintro ⟨b,i⟩ ⟨c,j⟩ eq
    obtain rfl := share b i c j (congrArg Prod.fst eq)
    have q : idx ⟨b,i⟩ = idx ⟨b,j⟩ := r.injective (congrArg Prod.fst eq)
    have g : (w b i).1 = (w b j).1 := eq_of_heq (Sigma.mk.inj q).2
    have h := congrArg Prod.snd eq
    have e : i = j := (w b).injective (Prod.ext g h)
    exact congrArg (Sigma.mk b) e
  exact ⟨⟨f,inj⟩,share⟩

end Erdos1032.Table

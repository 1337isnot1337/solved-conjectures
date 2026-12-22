import Conjectures.PathPairCopies

namespace PathPair
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {I V W X : Type} {G H : SimpleGraph V} {x y a c : I → V} {r J : ℕ}

namespace Reserve

def label (f : Fin 7 × W ↪ V) (v : V) : Fin 7 :=
  if h : ∃ u, f u = v then h.choose.1 else 0

@[simp] theorem label_apply (f : Fin 7 × W ↪ V) (u : Fin 7 × W) :
    label f (f u) = u.1 := by
  have h : ∃ y, f y = f u := ⟨u,rfl⟩
  unfold label
  rw [dite_eq_left h,f.injective h.choose_spec]

theorem label_adj {f : Fin 7 × W ↪ V} {G : SimpleGraph W} {v u : V}
    (h : ((copies G).map f).Adj v u) : label f v = label f u := by
  obtain ⟨w,z,a,rfl,rfl⟩ := (map_adj _ _ _ _).mp h
  rw [label_apply,label_apply]
  exact a.1

end Reserve
end
end PathPair

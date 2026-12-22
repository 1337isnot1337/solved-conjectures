import Conjectures.UlamOddPackFlower

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}
open Duo

namespace Low
variable [DecidableEq V] {C T U : Finset V} {G M : System V} {p i j : ℕ} {u : Equiv.Perm V}

theorem grow (a : Uniform r A) (b : Uniform r B) (hp : 2*r ≤ p)
    (fs : F ⊆ B) (into : Carries u F A) (thin : Thin F C)
    (cap : p*C.card ≤ 2*r*F.card) (dis : Disjoint U C) (lt : U.card < r)
    (av : Available (avoid A ((supp F).map u.toEmbedding)) U.card p)
    (sub : M ⊆ avoid (around B U) (supp F)) (mat : Matching M) (many : p ≤ M.card) :
    ∃ L, Pack A B r p L ∧ F.card < L.card := by
  let E := avoid F U
  have es : E ⊆ F := avoid_sub _ _
  have small : (supp E).map u.toEmbedding ⊆ (supp F).map u.toEmbedding :=
    map_subset_map.mpr (support_sub es)
  obtain ⟨G,g,v,into',large⟩ := bloom_hit (fun e he => a e (avoid_sub _ _ he)) b lt av sub mat many
  have l : p ≤ G.card := by exact_mod_cast large
  have fresh : G ⊆ avoid B (supp E) := g.trans (bloom_avoid sub)
  have sep : Disjoint E G := by
    apply disjoint_left.mpr
    intro e he hg
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by rw [b _ (fs (es he))]; omega)
    exact disjoint_left.mp (mem_avoid.mp (fresh hg)).2 hx (cover he hx)
  obtain ⟨w,ok⟩ := merge (F := E) (fun e he => into _ (es he)) fresh
    (q := v) (fun e he => avoid_small small (into' _ he))
  have loss : F.card ≤ E.card + U.card := thin.loss dis
  have eq := card_union_of_disjoint sep
  have gain : p ≤ 2*((E ∪ G).card-F.card) := by omega
  refine ⟨E ∪ G,⟨union_subset (es.trans fs) (fresh.trans (avoid_sub _ _)),⟨w,ok⟩,
    C ∪ U,(thin.sub es).join ((bloom_thin mat U).sub g) fresh,?_⟩,by omega⟩
  calc
    _ ≤ p*(C.card+r) := Nat.mul_le_mul_left _ ((card_union_le _ _).trans (by omega))
    _ ≤ 2*r*F.card + (2*((E ∪ G).card-F.card))*r := by
      rw [mul_add]
      exact Nat.add_le_add cap (Nat.mul_le_mul_right _ gain)
    _ = _ := by
      have u : (E ∪ G).card-F.card+F.card = (E ∪ G).card := by omega
      conv => rhs; rw [← u]
      ring

end Low

end
end Ulam.Odd

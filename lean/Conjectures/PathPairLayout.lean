import Conjectures.PathPairWord
import Conjectures.PathPairDefs

namespace PathPair
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {I W : Type} [Fintype W] {b d n Q m : ℕ} {N : ℕ → W → W}

def row (N : ℕ → W → W) (j : ℕ) : Finset (ℕ × W) :=
  univ.image fun w => (j,N j w)

def groups (n : ℕ) (N : ℕ → W → W) : Finset (ℕ × W) :=
  (range (n+1)).biUnion (row N)

abbrev Rack (n : ℕ) (N : ℕ → W → W) (b : ℕ) := ↥(groups n N) × Fin b

def emit (n : ℕ) (N : ℕ → W → W) (j : ℕ) (w : W) (c : Fin b) : Rack n N b :=
  (⟨(min j n,N (min j n) w),mem_biUnion.mpr ⟨min j n,mem_range.mpr
    (Nat.lt_succ_of_le (min_le_right _ _)),mem_image_of_mem _ (mem_univ _)⟩⟩,c)

def level (v : Rack n N b) : ℕ := v.1.val.1

def nameAt (v : Rack n N b) : W := v.1.val.2

theorem emit_level (w : W) (c : Fin b) {j : ℕ} (hj : j ≤ n) :
    level (emit n N j w c) = j := min_eq_left hj

theorem emit_name (w : W) (c : Fin b) {j : ℕ} (hj : j ≤ n) :
    nameAt (emit n N j w c) = N j w := by
  change N (min j n) w = N j w
  rw [min_eq_left hj]

theorem emit_eq {v w : W} {j : ℕ} (hj : j ≤ n) (h : N j v = N j w) (c : Fin b) :
    emit n N j v c = emit n N j w c := by
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  change (min j n, N (min j n) v) = (min j n, N (min j n) w)
  rw [min_eq_left hj,h]

def Forward (v w : Rack n N b) : Prop :=
  ∃ j < n, ∃ x : W, ∃ a c : Fin b, v = emit n N j x a ∧ w = emit n N (j+1) x c

theorem Forward.level_eq {v w : Rack n N b} (h : Forward v w) :
    level w = level v + 1 := by
  obtain ⟨_,hj,x,a,c,rfl,rfl⟩ := h
  rw [emit_level x c hj, emit_level x a hj.le]

def network (n : ℕ) (N : ℕ → W → W) (b : ℕ) : SimpleGraph (Rack n N b) where
  Adj v w := Forward v w ∨ Forward w v
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨by
    intro v h
    have a := (h.elim id id : Forward v v).level_eq
    omega⟩
end
end PathPair

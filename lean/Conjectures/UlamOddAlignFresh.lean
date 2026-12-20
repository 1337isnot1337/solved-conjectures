import Conjectures.UlamOddAlignLabel

namespace Ulam.Odd.Align
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V] [Nonempty V]
    {d : ℕ} {R : System V} {l : Finset V → Finset V} {L : ℝ}
    {S T e a : Finset V} {x : V}

theorem expose {E F : (V → V) → Prop} (r : Reads e E) (out : x ∉ e)
    (p : ∀ f, E f → ∃ U : Finset V, (U.card:ℝ) ≤ L ∧
      ∀ g, F (mix {x} f g) → g x ∈ U) :
    prob (fun f => E f ∧ F f) ≤ L / Fintype.card V * prob E := by
  apply conditional_estimate {x}
  · exact fun f g h => r f g fun y m => h y (by
      simp only [mem_singleton]; exact fun eq => out (eq ▸ m))
  intro f a
  obtain ⟨U,b,t⟩ := p f a
  refine (prob_mono (F:=fun g => g x ∈ U) t).trans ?_
  rw [prob_coord x (fun y => y ∈ U),Embed.prob_mem]
  exact div_le_div_of_nonneg_right b (Nat.cast_nonneg _)

def conflict (R : System V) (l : Finset V → Finset V) (S e T a : Finset V)
    (f : V → V) := hit R T a f ∧ ¬ Disjoint (l (S ∪ e.image f)) (l (T ∪ a.image f))

omit [Fintype V] [Nonempty V] in
theorem image_mix (f g : V → V) (h : x ∉ a) : a.image (mix {x} f g) = a.image f :=
  image_congr fun y m => by
    have n : y ≠ x := fun eq => h (eq ▸ m)
    simp [mix,n]

theorem conflict_bound (r : Uniform (d+1) R) (labels : Labels d R l L)
    (sz : T.card + a.card = d+1) (out : x ∉ e) (into : x ∈ a) :
    prob (fun f => hit R S e f ∧ conflict R l S e T a f) ≤
      L^2/Fintype.card V * prob (hit R S e) := by
  refine expose (hit.read _ _ _) out ?_
  intro f hf
  let I := l (S ∪ e.image f)
  let B := T ∪ (a.erase x).image f
  by_cases possible : ∃ g, conflict R l S e T a (mix {x} f g)
  · obtain ⟨g,hg,_⟩ := possible
    have u := (hit.necessary r sz hg into).1
    rw [image_mix _ _ (notMem_erase _ _),Nat.add_sub_cancel] at u
    have hi : (I.card:ℝ) ≤ L := labels.light _ hf
    refine ⟨badPoint R l B I,(labels.bad u).trans ?_,?_⟩
    · rw [sq]
      exact mul_le_mul_of_nonneg_right hi ((Nat.cast_nonneg _).trans hi)
    rintro v ⟨hv,k⟩
    have ne := (hit.necessary r sz hv into).2
    rw [image_mix _ _ (notMem_erase _ _),show mix {x} f v x = v x by simp [mix]] at ne
    have eq : T ∪ a.image (mix {x} f v) = insert (v x) B := by
      unfold B
      conv_lhs => rw [← insert_erase into]
      rw [image_insert,image_mix _ _ (notMem_erase _ _),union_insert]
      simp [mix]
    unfold hit at hv
    rw [eq] at hv
    rw [eq,image_mix _ _ out] at k
    exact mem_filter.mpr ⟨mem_univ _,ne,hv,k⟩
  exact ⟨∅,by simp [sq_nonneg],fun g h => False.elim (possible ⟨g,h⟩)⟩

end
end Ulam.Odd.Align

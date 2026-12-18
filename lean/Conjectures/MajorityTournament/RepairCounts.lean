module

public import Conjectures.MajorityTournament.RepairRows

/-!
# Counting wins inside and outside the display

A change of the displayed rows leaves the exterior counts fixed. This
gives an exact expression for each new count and a second bound for a
move away from the original colour.
-/

@[expose] public section

noncomputable section
namespace MajorityTournament.Repair
open Finset
open scoped Classical

variable {α : Type*} {V : Finset α} {G : α → α → Prop} {c g : α → Color}
  {f : ℕ → α} {z : ℕ} {b : Board} {a : ℕ}

theorem two_hits (V : Finset α) (G : α → α → Prop) (c : α → Color)
    (v : α) {i j : Color} (h : i ≠ j) :
    hits V G c v i + hits V G c v j ≤ deg V G v := by
  unfold hits deg
  rw [← card_union_of_disjoint (disjoint_filter.mpr (fun _ _ e e' => h (e.symm.trans e')))]
  exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))

theorem three_hits (V : Finset α) (G : α → α → Prop) (c : α → Color)
    (v : α) {i j k : Color} (h : i ≠ j) (u : i ≠ k) (w : j ≠ k) :
    hits V G c v i + hits V G c v j + hits V G c v k ≤ deg V G v := by
  unfold hits deg
  rw [← card_union_of_disjoint (disjoint_filter.mpr (fun _ _ e e' => h (e.symm.trans e')))]
  rw [← card_union_of_disjoint (disjoint_union_left.mpr
    ⟨disjoint_filter.mpr (fun _ _ e e' => u (e.symm.trans e')),
     disjoint_filter.mpr (fun _ _ e e' => w (e.symm.trans e'))⟩)]
  exact card_le_card (union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
    (filter_subset _ _))

theorem mem_shown {v : α} : v ∈ shown b f ↔ ∃ x ∈ b.cells, vertex f x = v := by
  simp [shown]

theorem Sound.subset (hb : Sound V G c f z b) : shown b f ⊆ V := by
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_shown.mp hv
  exact hb.mem x hx

theorem count_congr {p q : Row → Bool} {v : α} (h : ∀ x ∈ b.cells, p x = q x) :
    count b G f v p = count b G f v q := by
  unfold count tally
  exact congrArg List.length (List.filter_congr fun x hx => by rw [h x hx])

theorem Sound.interior (hb : Sound V G c f z b) (v : α) (P : α → Prop) [DecidablePred P] :
    #((wins (shown b f) G v).filter P) =
      count b G f v (fun y => decide (P (vertex f y))) := by
  unfold wins shown count tally sees
  rw [filter_filter, List.filter_toFinset, List.toFinset_card_of_nodup (hb.nd.filter _),
    List.filter_map, List.length_map]
  exact congrArg List.length (List.filter_congr fun _ _ => Bool.eq_iff_iff.mpr (by simp))

theorem Sound.partition (hb : Sound V G c f z b) (v : α) (P : α → Prop) [DecidablePred P] :
    #((wins V G v).filter P) =
      count b G f v (fun y => decide (P (vertex f y))) +
        #((wins (V \ shown b f) G v).filter P) := by
  rw [← hb.interior]
  have h := union_sdiff_of_subset hb.subset
  conv => lhs; rw [← h]
  unfold wins
  rw [filter_union, filter_union, card_union_of_disjoint
    (disjoint_filter_filter (disjoint_filter_filter disjoint_sdiff))]

theorem Sound.degree (hb : Sound V G c f z b) (v : α) (i : Color) :
    deg V G v = count b G f v (fun x => x.old == i) +
      count b G f v (fun x => x.old != i) + deg (V \ shown b f) G v := by
  have he : deg V G v = deg (shown b f) G v + deg (V \ shown b f) G v := by
    have h := union_sdiff_of_subset hb.subset
    conv => lhs; rw [← h]
    unfold deg wins
    rw [filter_union, card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff)]
  rw [he]
  congr 1
  unfold deg
  rw [← card_filter_add_card_filter_not (fun u => c u = i), hb.interior, hb.interior]
  congr 1
  · exact count_congr fun x hx => by apply Bool.eq_iff_iff.mpr; simp [hb.old x hx]
  exact count_congr fun x hx => by apply Bool.eq_iff_iff.mpr; simp [hb.old x hx]

theorem Sound.before (hb : Sound V G c f z b) (v : α) (i : Color) :
    hits V G c v i = count b G f v (fun x => x.old == i) +
      hits (V \ shown b f) G c v i := by
  unfold hits
  rw [hb.partition]
  exact congrArg (· + _) (count_congr fun x hx => by apply Bool.eq_iff_iff.mpr; simp [hb.old x hx])

structure Applies (b : Board) (f : ℕ → α) (c : α → Color) (a : ℕ) (g : α → Color) : Prop where
  row : ∀ x ∈ b.cells, g (vertex f x) = paint a x
  away : ∀ u ∉ shown b f, g u = c u

theorem Sound.apply_exists (hb : Sound V G c f z b) (a : ℕ) :
    ∃ g, Applies b f c a g := by
  let E (v : α) := ∃ x ∈ b.cells, vertex f x = v
  let g (v : α) := if h : E v then paint a h.choose else c v
  refine ⟨g, ?_, ?_⟩
  · intro x hx
    have h : E (vertex f x) := ⟨x,hx,rfl⟩
    have hi := (List.nodup_map_iff_inj_on (List.Nodup.of_map _ hb.nd)).mp hb.nd
    have he := hi _ h.choose_spec.1 x hx h.choose_spec.2
    simp [g,h,he]
  intro u hu
  have : ¬E u := fun h => hu (mem_shown.mpr h)
  simp [g,this]

theorem Sound.after (hb : Sound V G c f z b) (ha : Applies b f c a g)
    (v : α) (i : Color) :
    hits V G g v i = count b G f v (fun x => paint a x == i) +
      hits (V \ shown b f) G c v i := by
  unfold hits
  rw [hb.partition]
  congr 1
  · exact count_congr fun x hx => by apply Bool.eq_iff_iff.mpr; simp [ha.row x hx]
  apply congrArg Finset.card
  apply filter_congr
  intro x hx
  rw [ha.away _ (mem_sdiff.mp (mem_filter.mp hx).1).2]

theorem Sound.exact_count (hb : Sound V G c f z b) (ha : Applies b f c a g)
    (v : α) (j : Color) :
    hits V G g v j + count b G f v (fun x => x.old == j) =
      hits V G c v j + count b G f v (fun x => paint a x == j) := by
  rw [hb.before, hb.after ha]
  omega

theorem Sound.alternative (hb : Sound V G c f z b) (ha : Applies b f c a g)
    (v : α) {i j : Color} (h : i ≠ j) :
    hits V G g v j + count b G f v (fun x => x.old != i) + hits V G c v i ≤
      deg V G v + count b G f v (fun x => paint a x == j) := by
  rw [hb.before, hb.after ha, hb.degree v i]
  have := two_hits (V \ shown b f) G c v h
  omega

end MajorityTournament.Repair

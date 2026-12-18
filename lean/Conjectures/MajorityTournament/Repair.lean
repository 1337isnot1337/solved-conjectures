module

public import Conjectures.MajorityTournament.RepairLayout
public import Conjectures.MajorityTournament.RepairFinite

/-!
# Repairing a tournament colouring of score at most eighteen

Index the displayed vertices by their positions in the sorted list.
At the bit realizing their actual tournament, a successful certificate
constructs a valid colouring of the whole vertex set. Undoing the colour
permutation preserves the set of changed vertices.
-/

@[expose] public section

noncomputable section
namespace MajorityTournament
open Finset
open scoped Classical
variable {α : Type*}

namespace Repair

def index (xs : List α) (v : α) (i : ℕ) : α := xs[i]?.getD v

theorem index_eq (xs : List α) (v : α) {i : ℕ} (hi : i < xs.length) :
    index xs v i = xs[i] := by simp [index,List.getElem?_eq_getElem hi]

theorem map_vertices (p : α → ℕ) (xs : List α) (v : α) :
    (rows (xs.map p)).map (vertex (index xs v)) = xs := by
  apply List.ext_getElem (by simp [rows])
  intro i hi hi'
  simp only [rows,List.getElem_map,List.getElem_zipIdx,vertex,Nat.zero_add,index_eq xs v hi']

theorem read_row {p : α → ℕ} {xs : List α} (v : α)
    {x : Row} (hx : x ∈ rows (xs.map p)) :
    x.old = tint (p (vertex (index xs v) x)) ∧
    x.tier = p (vertex (index xs v) x) / 3 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  have hi' : i < xs.length := by simpa [rows] using hi
  simp only [rows,List.getElem_map,List.getElem_zipIdx,vertex,Nat.zero_add,index_eq xs v hi',
    and_self]

theorem realize_display {V : Finset α} {G : α → α → Prop} {c : α → Color}
    (ht : Tournament V G) (e : Color ≃ Color) {xs : List α}
    (hxs : xs.toFinset = display V G c) (hd : xs.Nodup) (v : α) :
    let ts := xs.map (tag V G c (e.symm ∘ c))
    let f := index xs v
    (∃ z, Sound V G (e.symm ∘ c) f z (initial ts none)) ∧
    Guard V G (e.symm ∘ c) f ts := by
  let p := tag V G c (e.symm ∘ c)
  let ts := xs.map p
  let f := index xs v
  let b := initial ts none
  have hl : ts.length = xs.length := List.length_map _
  have he : b.cells.map (vertex f) = xs := map_vertices p xs v
  have hm (i : ℕ) (hi : i < ts.length) : f i ∈ V := by
    rw [hl] at hi
    have hu : f i ∈ xs.toFinset :=
      List.mem_toFinset.mpr (by rw [show f i = xs[i] from index_eq xs v hi]; exact List.getElem_mem hi)
    rw [hxs] at hu
    exact (mem_filter.mp hu).1
  have hinj (i : ℕ) (hi : i < ts.length) (j : ℕ) (hj : j < ts.length) (h : f i = f j) :
      i = j := by
    rw [hl] at hi hj
    rw [show f i = xs[i] from index_eq xs v hi,show f j = xs[j] from index_eq xs v hj] at h
    exact hd.getElem_inj_iff.mp h
  obtain ⟨z,hz,harc⟩ := realize_edges ht hm hinj
  have hs : shown b f = display V G c := by rw [shown,he,hxs]
  change (∃ z, Sound V G (e.symm ∘ c) f z b) ∧ Guard V G (e.symm ∘ c) f ts
  constructor
  · refine ⟨z,bit_full_of_lt hz,he.symm ▸ hd,fun _ hx => hm _ (idx_lt hx),?_,?_,?_,?_,?_,?_⟩
    · intro x hx
      rw [(read_row (p := p) (xs := xs) v hx).1]
      exact (tint_tag _ _ _ _ _).symm
    · intro x hx
      rw [(read_row (p := p) (xs := xs) v hx).2,perm_slack]
      unfold p
      rw [tier_tag,level,Int.toNat_eq_max,max_comm]
    · intro w hw ho
      rw [hs] at ho
      rw [perm_slack]
      have hn : ¬slack V G c w ≤ 0 := fun h => ho (mem_filter.mpr ⟨hw,.inl h⟩)
      omega
    · exact fun _ hx _ hy _ => (harc _ (idx_lt hx) _ (idx_lt hy)).mp
    · simp [b,initial,assured]
    · simp [b,initial]
  intro ha w hw ho hflag
  have hc := (doubles_iff _ hxs hd).mp ha
  apply ho
  rw [hs]
  exact mem_filter.mpr ⟨hw,.inr ⟨hc,perm_flag hflag⟩⟩

theorem WithinFour.restore {V : Finset α} {G : α → α → Prop} {c : α → Color}
    {e : Color ≃ Color} (h : WithinFour V G (e.symm ∘ c)) : WithinFour V G c := by
  obtain ⟨g,hg,hd⟩ := h
  refine ⟨e ∘ g,?_,?_⟩
  · intro x hx
    change 2 * hits V G (e.symm.symm ∘ g) x (e (g x)) ≤ deg V G x
    rw [perm_hits,e.symm_apply_apply]
    exact hg x hx
  have he : (V.filter fun x => (e ∘ g) x ≠ c x) =
      (V.filter fun x => g x ≠ (e.symm ∘ c) x) :=
    filter_congr (fun _ _ => not_congr e.eq_symm_apply.symm)
  rwa [he]

end Repair

open Repair in
/-- A score at most 18 permits a repair changing at most four vertices. -/
theorem repair_within_four (V : Finset α) (G : α → α → Prop) (c : α → Color)
    (ht : Tournament V G) (hs : score V G c ≤ 18) :
    ∃ g : α → Color, Valid V G g ∧ (V.filter fun x => g x ≠ c x).card ≤ 4 := by
  by_cases hbad : ∃ v ∈ V, slack V G c v < 0
  · obtain ⟨e,xs,hxs,hd,hl⟩ := canonical_layout hs hbad
    obtain ⟨v,_,_⟩ := hbad
    obtain ⟨⟨z,hb⟩,hf⟩ := realize_display ht e hxs hd v
    obtain ⟨cert,hc⟩ := solved_layouts _ hl
    exact (hb.certificate ht hf hc).restore
  refine ⟨c,?_,by simp⟩
  intro x hx
  have h : ¬slack V G c x < 0 := fun h => hbad ⟨x,hx,h⟩
  unfold ValidAt
  unfold slack at h
  omega

theorem repair (V : Finset α) (G : α → α → Prop) (c : α → Color)
    (ht : Tournament V G) (hs : score V G c ≤ 18) : Colorable V G := by
  obtain ⟨g,hg,_⟩ := repair_within_four V G c ht hs
  exact ⟨g,hg⟩

end MajorityTournament

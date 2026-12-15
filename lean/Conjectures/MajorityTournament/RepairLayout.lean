module

public import Conjectures.MajorityTournament.RepairEnumerate
public import Conjectures.MajorityTournament.RepairSound

/-!
# A canonical display from an arbitrary colouring

Use the score excluding the flags to decide whether to display them. The
same number is recovered from the tags as the test for allowing doubles.
The colours are renamed by a permutation that orders their three ranks.
-/

@[expose] public section

noncomputable section
namespace MajorityTournament.Repair
open Finset
open scoped Classical

variable {α : Type*} {V : Finset α} {G : α → α → Prop} {c g : α → Color}
  {D : Finset α} {xs : List α}

def fee (V : Finset α) (G : α → α → Prop) (c : α → Color) (x : α) : ℕ :=
  if slack V G c x ≤ 0 then rowScore V G c x else 0

def display (V : Finset α) (G : α → α → Prop) (c : α → Color) : Finset α :=
  V.filter fun x => slack V G c x ≤ 0 ∨
    (16 ≤ ∑ u ∈ V, fee V G c u) ∧ flagged V G c x

def level (V : Finset α) (G : α → α → Prop) (c : α → Color) (x : α) : ℕ :=
  (slack V G c x + 2).toNat

def tag (V : Finset α) (G : α → α → Prop) (c g : α → Color) (x : α) : ℕ :=
  3 * level V G c x + (g x).val

theorem tint_tag (V : Finset α) (G : α → α → Prop) (c g : α → Color) (x : α) :
    tint (tag V G c g x) = g x := by
  apply Fin.ext
  simp only [tint,tag]
  omega

theorem tier_tag (V : Finset α) (G : α → α → Prop) (c g : α → Color) (x : α) :
    tag V G c g x / 3 = level V G c x := by
  unfold tag
  omega

theorem base_tag (V : Finset α) (G : α → α → Prop) (c g : α → Color) (x : α) :
    baseWeight (tag V G c g x) = fee V G c x := by
  unfold baseWeight weight tag level fee rowScore
  split_ifs <;> omega

theorem display_charge {x : α} (hx : x ∈ display V G c) (g : α → Color) :
    tag V G c g x < 12 ∧ weight (tag V G c g x) = rowScore V G c x := by
  have h : slack V G c x ≤ 0 ∨ flagged V G c x := (mem_filter.mp hx).2.imp_right And.right
  have hs : flagged V G c x → slack V G c x = 1 := And.left
  unfold tag level weight rowScore
  constructor
  · rcases h with h|h
    · omega
    specialize hs h
    omega
  by_cases hf : flagged V G c x
  · specialize hs hf
    split_ifs <;> first | omega | simp_all
  have hzero := h.resolve_right hf
  split_ifs <;> omega

theorem display_cost (g : α → Color) (h : xs.toFinset = display V G c) (hd : xs.Nodup)
    (hs : score V G c ≤ 18) :
    ((xs.map (tag V G c g)).map weight).sum ≤ 18 := by
  rw [List.map_map,← List.sum_toFinset _ hd,h]
  have sub : display V G c ⊆ V := filter_subset _ _
  calc
    _ = ∑ x ∈ display V G c, rowScore V G c x :=
      sum_congr rfl fun x hx => (display_charge hx g).2
    _ ≤ score V G c := by
      unfold score
      rw [← sum_sdiff sub]
      exact Nat.le_add_left ..
    _ ≤ 18 := hs

theorem doubles_iff (g : α → Color) (h : xs.toFinset = display V G c) (hd : xs.Nodup) :
    allowDouble (xs.map (tag V G c g)) = true ↔ 16 ≤ ∑ x ∈ V, fee V G c x := by
  unfold allowDouble
  rw [List.map_map,← List.sum_toFinset _ hd,h,decide_eq_true_eq]
  have he : ∑ x ∈ display V G c, (baseWeight ∘ tag V G c g) x =
      ∑ x ∈ display V G c, fee V G c x := sum_congr rfl (fun x _ => base_tag V G c g x)
  rw [he,sum_subset (show display V G c ⊆ V from filter_subset _ _) ?_]
  intro x hx ho
  exact ite_eq_right (fun hh => ho (mem_filter.mpr ⟨hx,.inl hh⟩))

theorem order_colours (r : Color → ℕ) :
    ∃ e : Color ≃ Color, r (e 0) ≤ r (e 1) ∧ r (e 1) ≤ r (e 2) := by
  rcases le_total (r 0) (r 1) with h|h
  · rcases le_total (r 1) (r 2) with k|k
    · exact ⟨Equiv.refl _,h,k⟩
    rcases le_total (r 0) (r 2) with u|u
    · exact ⟨Equiv.swap 1 2,u,k⟩
    exact ⟨(Equiv.swap 0 1).trans (Equiv.swap 1 2),u,h⟩
  rcases le_total (r 0) (r 2) with k|k
  · exact ⟨Equiv.swap 0 1,h,k⟩
  rcases le_total (r 1) (r 2) with u|u
  · exact ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 1),u,k⟩
  exact ⟨Equiv.swap 0 2,u,h⟩

def colourRank (V : Finset α) (G : α → α → Prop) (c : α → Color) (i : Color) :=
  ∑ x ∈ display V G c, if c x = i then 8^level V G c x else 0

theorem rank_eq (e : Color ≃ Color) (h : xs.toFinset = display V G c)
    (hd : xs.Nodup) (i : Color) :
    rank (xs.map (tag V G c (e.symm ∘ c))) i = colourRank V G c (e i) := by
  unfold rank colourRank
  rw [List.map_map,← List.sum_toFinset _ hd,h]
  apply sum_congr rfl
  intro x _
  simp only [Function.comp_apply,tint_tag,tier_tag,beq_iff_eq,Equiv.symm_apply_eq]

theorem perm_hits (V : Finset α) (G : α → α → Prop) (c : α → Color) (e : Color ≃ Color)
    (v : α) (j : Color) : hits V G (e.symm ∘ c) v j = hits V G c v (e j) := by
  unfold hits
  exact congrArg Finset.card (filter_congr (fun _ _ => e.symm_apply_eq))

theorem perm_slack (V : Finset α) (G : α → α → Prop) (c : α → Color) (e : Color ≃ Color)
    (v : α) : slack V G (e.symm ∘ c) v = slack V G c v := by
  unfold slack
  rw [perm_hits,Function.comp_apply,Equiv.apply_symm_apply]

theorem perm_flag {e : Color ≃ Color} {v : α} (h : flagged V G (e.symm ∘ c) v) :
    flagged V G c v := by
  obtain ⟨hs,j,hj,hh⟩ := h
  rw [perm_slack] at hs
  rw [perm_hits] at hh
  exact ⟨hs,e j,(mt e.eq_symm_apply.mpr hj),hh⟩

theorem ordered_list (D : Finset α) (p : α → ℕ) :
    ∃ xs : List α, xs.toFinset = D ∧ xs.Nodup ∧ (xs.map p).Pairwise (· ≤ ·) := by
  let le (a b : α) := decide (p a ≤ p b)
  have hp := List.mergeSort_perm D.toList le
  refine ⟨_,?_,hp.nodup_iff.mpr D.nodup_toList,?_⟩
  · ext x
    rw [List.mem_toFinset,hp.mem_iff,mem_toList]
  rw [List.pairwise_map]
  have ho := List.pairwise_mergeSort (le := le)
    (by intro a b d; simp only [le,decide_eq_true_eq]; omega)
    (by intro a b; simp [le]; omega) D.toList
  simpa only [le,decide_eq_true_eq] using ho

theorem canonical_layout (hs : score V G c ≤ 18) (hbad : ∃ v ∈ V, slack V G c v < 0) :
    ∃ (e : Color ≃ Color) (xs : List α), xs.toFinset = display V G c ∧ xs.Nodup ∧
      xs.map (tag V G c (e.symm ∘ c)) ∈ layouts := by
  obtain ⟨e,h0,h1⟩ := order_colours (colourRank V G c)
  obtain ⟨xs,hx,hd,ho⟩ := ordered_list (display V G c) (tag V G c (e.symm ∘ c))
  have hm (x) : x ∈ xs ↔ x ∈ display V G c := by rw [← hx,List.mem_toFinset]
  refine ⟨e,xs,hx,hd,in_layouts (display_cost _ hx hd hs) ho ?_ ?_ ?_⟩
  · intro t ht
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp ht
    exact (display_charge ((hm x).mp h) _).1
  · obtain ⟨v,hv,hsl⟩ := hbad
    have hv' : v ∈ xs := (hm v).mpr (mem_filter.mpr ⟨hv,.inl (le_of_lt hsl)⟩)
    refine ⟨_,List.mem_map.mpr ⟨v,hv',rfl⟩,?_⟩
    unfold tag level
    omega
  simp only [canonical,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,rank_eq e hx hd]
  refine ⟨⟨?_,h0⟩,h1⟩
  by_cases hn : 16 ≤ ∑ x ∈ V, fee V G c x
  · exact .inl ((doubles_iff _ hx hd).mpr hn)
  right
  rw [List.all_eq_true]
  intro t ht
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp ht
  have hsl := (mem_filter.mp ((hm x).mp h)).2.resolve_right (fun h => hn h.1)
  rw [decide_eq_true_eq]
  unfold tag level
  omega

end MajorityTournament.Repair

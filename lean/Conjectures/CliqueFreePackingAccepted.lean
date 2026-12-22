import Conjectures.CliqueFreePackingCompetition

/-!
# Advancing the residual boards

Use the accepted cells to extend the old assignments. Their projections
onto the rows and columns are both injective. A surviving cell must
pass its original conflict test, and it may be discarded by further
pruning. This suffices to preserve compatibility with all assignments.
-/

namespace CliqueFreePacking.Drift
open Finset Sampling
open scoped Classical
noncomputable section

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V} {ω : Cell B k V → Bool}
    {t : B} {a : Cell B k V} {i : Fin k} {v : V}

def chosen (G : SimpleGraph V) (D : B → Board k V) (ω : Cell B k V → Bool) (t : B) :=
  (support D t).filter (accepted G D ω)

theorem mem_chosen : a ∈ chosen G D ω t ↔ a.1 = t ∧ accepted G D ω a := by
  constructor
  · intro h
    obtain ⟨hs,ha⟩ := mem_filter.mp h
    exact ⟨(mem_filter.mp hs).2.1,ha⟩
  rintro ⟨he,h⟩
  exact mem_filter.mpr ⟨he ▸ h.1,h⟩

theorem chosen_resources (h : a ∈ chosen G D ω t) :
    row a ∈ (D t).rows ∧ col a ∈ (D t).cols := by
  obtain ⟨_,hr,hc,_⟩ := (mem_filter.mp (mem_filter.mp h).1).2
  exact ⟨hr,hc⟩

theorem chosen_rows (G : SimpleGraph V) (D : B → Board k V) (ω : Cell B k V → Bool) (t : B) :
    Set.InjOn (row : Cell B k V → Fin k) ↑(chosen G D ω t) := by
  intro a ha a' ha' he
  obtain ⟨h₁,h₂⟩ := mem_chosen.mp ha
  obtain ⟨h₃,h₄⟩ := mem_chosen.mp ha'
  exact accepted_unique h₂ h₄ (h₁.trans h₃.symm) (.inl he)

theorem chosen_cols (G : SimpleGraph V) (D : B → Board k V) (ω : Cell B k V → Bool) (t : B) :
    Set.InjOn (col : Cell B k V → V) ↑(chosen G D ω t) := by
  intro a ha a' ha' he
  obtain ⟨h₁,h₂⟩ := mem_chosen.mp ha
  obtain ⟨h₃,h₄⟩ := mem_chosen.mp ha'
  exact accepted_unique h₂ h₄ (h₁.trans h₃.symm) (.inr he)

theorem active_iff : (t,i,v) ∈ support D t ↔
    i ∈ (D t).rows ∧ v ∈ (D t).cols ∧ (D t).retained i v := by
  simp [support]

def leftRows (G : SimpleGraph V) (D : B → Board k V) (ω : Cell B k V → Bool) (t : B) :=
  (D t).rows \ (chosen G D ω t).image row

theorem leftRows_card (G : SimpleGraph V) (D : B → Board k V) (ω : Cell B k V → Bool) (t : B) :
    (leftRows G D ω t).card = (D t).rows.card - (chosen G D ω t).card := by
  have sub : (chosen G D ω t).image row ⊆ (D t).rows := by
    intro u hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    exact (chosen_resources ha).1
  rw [leftRows,card_sdiff_of_subset sub,card_image_of_injOn (chosen_rows G D ω t)]

def assigned (G : SimpleGraph V) (D : B → Board k V) (ω : Cell B k V → Bool)
    (t : B) (i : Fin k) (v : V) :=
  (∃ z : {r // r ∉ (D t).rows}, z.val = i ∧ (D t).old z = v) ∨ accepted G D ω (t,i,v)

theorem assigned_exists (G : SimpleGraph V) (D : B → Board k V) (ω : Cell B k V → Bool)
    (t : B) (j : {i // i ∉ leftRows G D ω t}) : ∃ v, assigned G D ω t j.val v := by
  by_cases hj : j.val ∈ (D t).rows
  · have hd : j.val ∈ (chosen G D ω t).image row :=
      Classical.byContradiction fun h => j.2 (mem_sdiff.mpr ⟨hj,h⟩)
    obtain ⟨a,ha,he⟩ := mem_image.mp hd
    obtain ⟨ht,h⟩ := mem_chosen.mp ha
    have eq : (t,j.val,col a) = a := Prod.ext ht.symm (Prod.ext he.symm rfl)
    refine ⟨col a,.inr ?_⟩
    rw [eq]
    exact h
  exact ⟨(D t).old ⟨_,hj⟩,.inl ⟨⟨_,hj⟩,rfl,rfl⟩⟩

theorem assigned_inj {i' : Fin k} (h : assigned G D ω t i v)
    (h' : assigned G D ω t i' v) : i = i' := by
  rcases h with ⟨z,rfl,rfl⟩|h <;> rcases h' with ⟨z',rfl,hv⟩|h'
  · exact congrArg Subtype.val ((D t).old.injective hv.symm)
  · exact False.elim (((D t).prior z).2 (active_iff.mp h'.1).2.1)
  · exact False.elim (((D t).prior z').2 (hv.symm ▸ (active_iff.mp h.1).2.1))
  exact congrArg row (accepted_unique h h' rfl (.inr rfl))

def extendOld (G : SimpleGraph V) (D : B → Board k V) (ω : Cell B k V → Bool) (t : B) :
    {i // i ∉ leftRows G D ω t} ↪ V where
  toFun j := Classical.choose (assigned_exists G D ω t j)
  inj' := by
    intro j l he
    have h := Classical.choose_spec (assigned_exists G D ω t j)
    have h' := Classical.choose_spec (assigned_exists G D ω t l)
    change Classical.choose (assigned_exists G D ω t j) =
      Classical.choose (assigned_exists G D ω t l) at he
    rw [he] at h
    exact Subtype.ext (assigned_inj h h')

theorem extend_spec (j : {i // i ∉ leftRows G D ω t}) :
    assigned G D ω t j.val (extendOld G D ω t j) :=
  Classical.choose_spec (assigned_exists G D ω t j)


theorem extend_old_entry (G : SimpleGraph V) (D : B → Board k V) (ω : Cell B k V → Bool)
    (t : B) (j : {i // i ∉ (D t).rows}) :
    extendOld G D ω t ⟨j.val,fun h => j.property (mem_sdiff.mp h).1⟩ = (D t).old j := by
  let u : {i // i ∉ leftRows G D ω t} := ⟨j.val,fun h => j.property (mem_sdiff.mp h).1⟩
  rcases extend_spec u with ⟨l,he,hv⟩|ha
  · have h : l = j := Subtype.ext he
    exact hv.symm.trans (congrArg (D t).old h)
  exact False.elim (j.property (active_iff.mp ha.1).1)

theorem extend_accepted_entry (ha : accepted G D ω (t,i,v)) :
    ∃ j : {r // r ∉ leftRows G D ω t}, j.val = i ∧ extendOld G D ω t j = v := by
  have hm : (t,i,v) ∈ chosen G D ω t := mem_chosen.mpr ⟨rfl,ha⟩
  have hn : i ∉ leftRows G D ω t := fun h =>
    (mem_sdiff.mp h).2 (mem_image.mpr ⟨_,hm,rfl⟩)
  let j : {r // r ∉ leftRows G D ω t} := ⟨i,hn⟩
  refine ⟨j,rfl,?_⟩
  rcases extend_spec j with ⟨l,he,_⟩|hb
  · change l.val = i at he
    exact False.elim (l.property (he.symm ▸ (active_iff.mp ha.1).1))
  exact congrArg col (accepted_unique hb ha rfl (.inl rfl))

variable [DecidableEq V]

def leftCols (G : SimpleGraph V) (D : B → Board k V) (ω : Cell B k V → Bool) (t : B) :=
  (D t).cols \ (chosen G D ω t).image col

theorem left_square (G : SimpleGraph V) (D : B → Board k V) (ω : Cell B k V → Bool) (t : B) :
    (leftCols G D ω t).card = (leftRows G D ω t).card := by
  have sub : (chosen G D ω t).image col ⊆ (D t).cols := by
    intro u hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    exact (chosen_resources ha).2
  rw [leftCols,card_sdiff_of_subset sub,card_image_of_injOn (chosen_cols G D ω t),
    (D t).square,leftRows_card]

theorem assigned_prior (h : assigned G D ω t i v) :
    v ∈ (D t).part ∧ v ∉ leftCols G D ω t := by
  rcases h with ⟨j,_,rfl⟩|h
  · exact ⟨((D t).prior j).1,fun hv => ((D t).prior j).2 (mem_sdiff.mp hv).1⟩
  refine ⟨(D t).inside (active_iff.mp h.1).2.1,fun hv => (mem_sdiff.mp hv).2 ?_⟩
  exact mem_image.mpr ⟨(t,i,v),mem_chosen.mpr ⟨rfl,h⟩,rfl⟩

def advance (G : SimpleGraph V) (D : B → Board k V) (ω : Cell B k V → Bool)
    (keep : Cell B k V → Prop) (t : B) : Board k V where
  part := (D t).part
  size := (D t).size
  rows := leftRows G D ω t
  cols := leftCols G D ω t
  inside := (sdiff_subset).trans (D t).inside
  square := left_square G D ω t
  old := extendOld G D ω t
  prior j := assigned_prior (extend_spec j)
  retained i v := (D t).retained i v ∧ quiet (boardNeighbors G D (t,i,v)) ω ∧ keep (t,i,v)

variable {keep : Cell B k V → Prop}

omit [DecidableEq V] in
private theorem active_allowed (hi : (t,i,v) ∈ support D t) : (D t).Allowed i v := by
  obtain ⟨hr,hc,hk⟩ := active_iff.mp hi
  rw [Board.Allowed,dite_eq_left hr]
  exact ⟨hc,hk⟩

private theorem next_cases (h : (advance G D ω keep t).Allowed i v) :
    assigned G D ω t i v ∨ ((t,i,v) ∈ support D t ∧ quiet (boardNeighbors G D (t,i,v)) ω) := by
  unfold Board.Allowed at h
  split at h
  next hi =>
    exact .inr ⟨active_iff.mpr ⟨(mem_sdiff.mp hi).1,(mem_sdiff.mp h.1).1,h.2.1⟩,h.2.2.1⟩
  next hi =>
    rw [h]
    exact .inl (extend_spec ⟨i,hi⟩)

theorem advance_allowed (h : (advance G D ω keep t).Allowed i v) : (D t).Allowed i v := by
  rcases next_cases h with (⟨j,rfl,rfl⟩|ha)|ha
  · rw [Board.Allowed,dite_eq_right j.property]
  · exact active_allowed ha.1
  exact active_allowed ha.1

private theorem assigned_safe (safe : SafeOld G D) {s : B} (hne : s ≠ t) {u : V}
    (h : assigned G D ω s i u) (hv : (advance G D ω keep t).Allowed i v) :
    ¬G.Adj u v := by
  rcases h with ⟨l,rfl,rfl⟩|ha
  · exact safe s t hne l v (advance_allowed hv)
  rcases next_cases hv with (⟨l,rfl,rfl⟩|hb)|⟨hc,hq⟩
  · have hu : (D s).Allowed l.val u := active_allowed (t:=s) (v:=u) (i:=l.val) ha.1
    exact fun he => safe t s hne.symm l u hu he.symm
  · exact accepted_compatible (i:=(s,i,u)) (j:=(t,i,v)) ha hb hne rfl
  intro he
  have hn : (s,i,u) ∈ boardNeighbors G D (t,i,v) :=
    neighbor_of_adj (i:=(t,i,v)) (j:=(s,i,u)) hc ha.1 hne.symm rfl he.symm
  exact Bool.false_ne_true ((hq _ hn).symm.trans ha.2.1)

theorem advance_safe (safe : SafeOld G D) (ω : Cell B k V → Bool)
    (keep : Cell B k V → Prop) : SafeOld G (advance G D ω keep) := by
  intro s t hne j v hv
  exact assigned_safe safe hne (extend_spec (G:=G) (D:=D) (ω:=ω) (t:=s) j) hv

end
end CliqueFreePacking.Drift

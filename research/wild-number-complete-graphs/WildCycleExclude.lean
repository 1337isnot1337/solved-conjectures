import WildCycleGap

/-!
# Exclusion of the one-switch criterion under every relabelling

Add the root to one team. A matching based in that team
has at least five edges in the twelve-set. A matching based
elsewhere has at most one.
-/

namespace WildExchange.Cycles.Obstruction
open Finset WildFour Cyclic Build Pairs

def team (j : Layer) : Finset Point := insert none (univ.image fun i : Block => some (i,j))

@[simp] private theorem home (j : Layer) : none ∈ team j := mem_insert_self _ _

@[simp] private theorem ordinary (i : Block) (j k : Layer) :
    some (i,j) ∈ team k ↔ j = k := by simp [team,eq_comm]

private theorem card_team : ∀ k, (team k).card = 12 := by decide +kernel

private theorem base (v : Vector3) (j k : Layer) (x : Point) (h : x ∈ team k) :
    basic j v x ∈ team k ↔ j = k := by
  match x with
  | none => simp [basic]
  | some (i,l) =>
    obtain rfl := (ordinary _ _ _).mp h
    by_cases w : j = l
    · subst j
      simp only [basic,ite_true]
      split <;> simp
    have off : 2 * j - l ≠ l := by
      have u : ∀ a b : Layer, a ≠ b → 2*a-b ≠ b := by decide
      exact u _ _ w
    simp [basic,Ne.symm w,off,w]

private def special (v : Vector3) (d : Block) (k : Layer) : Finset Point :=
  {some (d + get v k,k),some (-d + get v k,k)}

private theorem limit (v : Vector3) (d : Block) (k : Layer) :
    (special v d k).card ≤ 2 :=
  (card_insert_le _ _).trans (by simp)

private theorem skip (v : Vector3) (d : Block) (j l k : Layer)
    (x : Point) (h : x ∈ team k) (s : x ∉ special v d k) :
    switch j l v d x = basic j v x := by
  match x with
  | none => rfl
  | some (i,q) =>
    obtain rfl := (ordinary _ _ _).mp h
    simp [special] at s
    simp [switch,sub_eq_iff_eq_add,s]

private def Shape (m : Point → Point) : Prop :=
  ∃ j : Layer, ∀ k, (j = k → 10 ≤ (inside m (team k)).card) ∧
    (j ≠ k → (inside m (team k)).card ≤ 2)

private theorem by_two (m : Point → Point) (j : Layer) (v : Vector3) (d : Block)
    (e : ∀ k, ∀ x ∈ team k, x ∉ special v d k → m x = basic j v x) : Shape m := by
  refine ⟨j,fun k => ⟨?_,?_⟩⟩
  · intro h
    have inc : team k ⊆ inside m (team k) ∪ special v d k := by
      intro x hx
      by_cases g : x ∈ special v d k
      · exact mem_union_right _ g
      refine mem_union_left _ (mem_filter.mpr ⟨hx,?_⟩)
      rw [e k x hx g,base v j k x hx]
      exact h
    have z := (card_le_card inc).trans (card_union_le _ _)
    rw [card_team] at z
    have b := limit v d k
    omega
  intro h
  refine le_trans (card_le_card ?_) (limit v d k)
  intro x hx
  obtain ⟨p,q⟩ := mem_filter.mp hx
  by_contra s
  rw [e k x p s,base v j k x p] at q
  exact h q

private theorem column (r : Kind) (j : Layer) (t : Trial) :
    Shape (partner r j t) := by
  cases r
  · exact by_two _ j _ _ (skip t.2 (step t.1) j (j+1))
  · exact by_two _ (j+1) _ _ (skip t.2 (step t.1) (j+1) j)
  exact by_two _ j t.2 0 (fun _ _ _ _ => rfl)

private theorem transport (e : Point ≃ Point) (m : Point → Point) (k : Layer) :
    (inside (fun x => e.symm (m (e x))) (team k)).card =
    (inside m ((team k).map e.toEmbedding)).card := by
  have h : (inside (fun x => e.symm (m (e x))) (team k)).map e.toEmbedding =
      inside m ((team k).map e.toEmbedding) := by
    ext x
    have a (y : Point) (S : Finset Point) : y ∈ S.map e.toEmbedding ↔ e.symm y ∈ S := by
      obtain ⟨p,rfl⟩ := e.surjective y
      simp
    simp only [a,inside,mem_filter,Equiv.apply_symm_apply]
  rw [← h,card_map]

/-- The two-step example fails the individual one-switch hypothesis,
even if the putative relabelling moves the root. -/
theorem excluded (e : Point ≃ Point) :
    ¬ ∀ c : Port, ∃ r j t, (fun x => e.symm (mate both c (e x))) = partner r j t := by
  intro h
  have u (c : Port) : Shape (fun x => e.symm (mate both c (e x))) := by
    obtain ⟨r,j,t,f⟩ := h c
    rw [f]
    exact column r j t
  obtain ⟨j,x⟩ := u anchor
  have big := (x j).1 rfl
  rw [transport] at big
  obtain ⟨c,l,r⟩ := gap _ (by rw [card_map,card_team]) big
  obtain ⟨k,y⟩ := u c
  have v := y j
  rw [transport] at v
  by_cases s : k = j
  · exact (not_le.mpr r) (v.1 s)
  exact (not_le.mpr l) (v.2 s)

end WildExchange.Cycles.Obstruction

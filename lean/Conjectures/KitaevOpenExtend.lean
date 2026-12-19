import Conjectures.KitaevOpenInsert
import Conjectures.KitaevOddTours

/-! Extend a cut tour by all remaining neighbors and matched pairs.
The bound at a partial list only involves the number of letters of
each kind already included. -/

namespace KitaevTours.OpenList
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {S R : Finset V} {F : Costs V}
    {w : V} {xs ys : List V} {mate : V → V}

private theorem count_perm (S : Finset V) (h : xs.Perm ys) :
    countIn S xs = countIn S ys := by
  induction h with
  | nil => rfl
  | cons v _ ih => rw [countIn,countIn,ih]
  | swap => rw [countIn,countIn,countIn,countIn]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem initial (hw : w ∈ S) (hd : ∀ x ∈ xs, x ∉ S) :
    countIn S (xs ++ [w]) = 1 := by
  induction xs with
  | nil => simp [countIn,hw]
  | cons x xs ih =>
    rw [List.cons_append,countIn,ite_eq_right (hd x (by simp)),zero_add]
    exact ih fun v hv => hd v (List.mem_cons_of_mem _ hv)

variable [DecidableEq V]

private theorem fill_vertices (graph : ∀ x y, x ≠ y → (F.c x y + F.c y x = 1 ↔ G.Adj x y))
    (sub : R ⊆ S) (fresh : ∀ x ∈ R, x ∉ xs) (un : xs.Nodup)
    {r : ℕ} (hr : 1 ≤ r) (cost : price G S F xs + 2 ≤ r + countIn S xs) :
    ∃ ys : List V, ys.Nodup ∧ (∀ x, x ∈ ys ↔ x ∈ R ∨ x ∈ xs) ∧
      ys.length = xs.length + R.card ∧ countIn S ys = countIn S xs + R.card ∧
      price G S F ys + 2 ≤ r + countIn S ys := by
  induction R using Finset.induction_on with
  | empty => exact ⟨xs,un,by simp,by simp,by simp,cost⟩
  | @insert v R hv ih =>
    obtain ⟨ys,hy,mem,len,num,budget⟩ := ih ((subset_insert _ _).trans sub)
      (fun x hx => fresh x (mem_insert_of_mem hx))
    obtain ⟨zs,hz,small⟩ := insert_vertex graph v hr budget
    have no : v ∉ ys := fun h => ((mem v).mp h).elim hv (fresh v (mem_insert_self _ _))
    have hnum : countIn S zs = 1 + countIn S ys := by
      rw [count_perm S hz,countIn,ite_eq_left (sub (mem_insert_self _ _))]
    rw [card_insert_of_notMem hv]
    refine ⟨zs,hz.nodup_iff.mpr (List.nodup_cons.mpr ⟨no,hy⟩),?_,?_,by omega,by omega⟩
    · intro x
      rw [hz.mem_iff,List.mem_cons,mem,mem_insert,or_assoc]
    · rw [hz.length_eq,List.length_cons]
      omega

private theorem remaining (h : MatchingOn G R mate) (v : V) (hv : v ∈ R) :
    MatchingOn G (R \ {v,mate v}) mate := by
  intro x hx
  obtain ⟨hr,hn⟩ := mem_sdiff.mp hx
  obtain ⟨hm,hi,he⟩ := h x hr
  refine ⟨mem_sdiff.mpr ⟨hm,?_⟩,hi,he⟩
  simp only [mem_insert,mem_singleton] at hn ⊢
  rintro (eq|eq)
  · exact hn (.inr (hi.symm.trans (congrArg mate eq)))
  · exact hn (.inl (hi.symm.trans ((congrArg mate eq).trans (h v hv).2.1)))

theorem fill_matching (graph : ∀ x y, x ≠ y → (F.c x y + F.c y x = 1 ↔ G.Adj x y))
    (hs : 2 ≤ S.card) (hm : MatchingOn G R mate) (hr : ∀ x ∈ R, x ∉ S ∧ x ∉ xs)
    (un : xs.Nodup) {b : ℕ} (len : xs.length = S.card + b)
    (cost : price G S F xs + 2 ≤ S.card + (b+1)/2) :
    ∃ ys : List V, ys.Nodup ∧ (∀ x, x ∈ ys ↔ x ∈ xs ∨ x ∈ R) ∧
      price G S F ys + 2 ≤ S.card + (b+R.card+1)/2 := by
  induction R using Finset.strongInductionOn generalizing xs b with
  | _ R ih =>
    by_cases he : R.Nonempty
    · obtain ⟨v,hv⟩ := he
      obtain ⟨hu,_,adj⟩ := hm v hv
      have sub : {v,mate v} ⊆ R := insert_subset hv (singleton_subset_iff.mpr hu)
      have card : ({v,mate v} : Finset V).card = 2 := by simp [adj.ne]
      obtain ⟨va,vx⟩ := hr v hv
      obtain ⟨ua,ux⟩ := hr (mate v) hu
      obtain ⟨zs,perm,budget⟩ := insert_matched (r:=S.card + (b+1)/2 - 2) graph
        va ua adj (xs:=xs) (by omega) (by omega)
      have hz : zs.Nodup := perm.nodup_iff.mpr (by simp [adj.ne,vx,ux,un])
      have lz : zs.length = S.card + (b+2) := by
        rw [perm.length_eq,List.length_cons,List.length_cons]
        omega
      have fresh (x : V) (hx : x ∈ R \ {v,mate v}) : x ∉ S ∧ x ∉ zs := by
        obtain ⟨hx,no⟩ := mem_sdiff.mp hx
        refine ⟨(hr x hx).1,?_⟩
        rw [perm.mem_iff]
        simp only [List.mem_cons,mem_insert,mem_singleton] at no ⊢
        exact fun h => h.elim (fun e => no (.inl e))
          (fun q => q.elim (fun e => no (.inr e)) (hr x hx).2)
      obtain ⟨ys,hy,mem,bd⟩ := ih _ (sdiff_ssubset sub ⟨v,mem_insert_self _ _⟩)
        (remaining hm v hv) fresh hz lz (by omega)
      have le := card_le_card sub
      rw [card_sdiff_of_subset sub] at bd
      refine ⟨ys,hy,?_,by omega⟩
      intro x
      rw [mem,perm.mem_iff,List.mem_cons,List.mem_cons,mem_sdiff,mem_insert,mem_singleton]
      have inR : x = v ∨ x = mate v → x ∈ R := fun h =>
        sub (by simpa only [mem_insert,mem_singleton] using h)
      tauto
    · rw [not_nonempty_iff_eq_empty.mp he]
      exact ⟨xs,un,by simp,by simpa using cost⟩

theorem extend (graph : ∀ x y, x ≠ y → (F.c x y + F.c y x = 1 ↔ G.Adj x y))
    (hs : 2 ≤ S.card) (hw : w ∈ S) (unique : xs.Nodup) (hd : ∀ x ∈ xs, x ∉ S)
    (hcost : price G S F (xs ++ [w]) + 1 ≤ (xs.length + 1) / 2)
    (hm : MatchingOn G R mate) (hr : ∀ x ∈ R, x ∉ S ∧ x ∉ xs) :
    ∃ ys : List V, ys.Nodup ∧ (∀ x, x ∈ ys ↔ x ∈ S ∨ x ∈ xs ∨ x ∈ R) ∧
      price G S F ys + 2 ≤ S.card + (xs.length + R.card + 1) / 2 := by
  have notin : w ∉ xs := fun h => hd w h hw
  have un : (xs ++ [w]).Nodup :=
    List.perm_append_comm.nodup_iff.mpr (List.nodup_cons.mpr ⟨notin,unique⟩)
  have fresh (x : V) (h : x ∈ S.erase w) : x ∉ xs ++ [w] := by
    obtain ⟨hn,hx⟩ := mem_erase.mp h
    simp [hn,show x ∉ xs from fun hh => hd x hh hx]
  have init := initial hw hd
  obtain ⟨ys,uy,mem,len,num,bd⟩ := fill_vertices (r:=(xs.length+1)/2) graph
    (erase_subset w S) fresh un (by omega) (by omega)
  have m (x : V) : x ∈ ys ↔ x ∈ S ∨ x ∈ xs := by
    rw [mem,mem_erase,List.mem_append,List.mem_singleton]
    by_cases eq : x = w
    · simp [eq,hw]
    · simp [eq]
  have rest (x : V) (hx : x ∈ R) : x ∉ S ∧ x ∉ ys :=
    ⟨(hr x hx).1,fun h => ((m x).mp h).elim (hr x hx).1 (hr x hx).2⟩
  rw [card_erase_of_mem hw] at len num
  rw [List.length_append,List.length_singleton] at len
  obtain ⟨zs,hz,hmem,hb⟩ := fill_matching graph hs hm rest uy
    (b:=xs.length) (by omega) (by omega)
  exact ⟨zs,hz,fun x => by rw [hmem,m,or_assoc],hb⟩

end
end KitaevTours.OpenList

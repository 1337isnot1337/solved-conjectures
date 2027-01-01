import HookPathRows

/-!
# Two bottom rows and their possible missing length

For rows of lengths c,b with c ≥ b, every gap through b occurs
in both rows except possibly c-b+1. A further row pays the loss,
unless the whole diagram is a rectangle.
-/

namespace HookAudit.Gaps
open Finset Sporadic Formula Cells

variable {t : Shape} {G : Finset ℕ} {p b c d : ℕ}

theorem bottom_bound (sem : Closed G) (bound : ∀ j ∈ G, j ≤ p)
    (pb : p ≤ b) (bc : b ≤ c) :
    2*G.card ≤ tally G [c,b] + (if c-b+1 ∈ G then 1 else 0) := by
  have sub : G.card ≤ tally G [b] := by
    have x := lower (show [b].Pairwise (· ≥ ·) by simp) sem
    rwa [show before G [b].sum = G from
      filter_eq_self.mpr (fun j h => by simpa using ((bound _ h).trans pb))] at x
  let f := fun j => if j ≤ c-b then c-j else c+1-j
  have h : (G.erase (c-b+1)).card ≤ (first G c [b]).card := by
    apply card_le_card_of_injOn f
    · intro j hj
      have ⟨ne,mem⟩ := mem_erase.mp hj
      have ⟨lo,hi⟩ := mem_Icc.mp (bounded_gaps sem bound mem)
      have len : topLength c [b] (f j) = j := by
        rw [topLength,rise,show height [] (f j) = 0 from height_zero _ _ (by simp)]
        unfold f
        split_ifs <;> omega
      exact mem_filter.mpr ⟨mem_range.mpr (by unfold f; split <;> omega),by rwa [len]⟩
    intro j hj k hk eq
    have ⟨nj,mj⟩ := mem_erase.mp hj
    have ⟨nk,hk0⟩ := mem_erase.mp hk
    have x := bound _ mj
    have y := bound _ hk0
    unfold f at eq
    split_ifs at eq <;> omega
  rw [suffix]
  split
  next m =>
    have e := card_erase_add_one m
    omega
  next m =>
    rw [erase_eq_of_notMem m] at h
    omega

private theorem new_corner (shape : (d::c::t).Pairwise (· ≥ ·)) (lt : c < d)
    (one : 1 ∈ G) : tally G (c::t) < tally G (d::c::t) := by
  have h : height (c::t) (d-1) = 0 := by
    apply height_zero
    intro j hj
    rcases List.mem_cons.mp hj with rfl|m
    · omega
    have v : j ≤ c := (List.pairwise_cons.mp (List.pairwise_cons.mp shape).2).1 _ m
    omega
  have z : 0 < (first G d (c::t)).card := by
    refine card_pos.mpr ⟨d-1,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
    rwa [topLength,h,show d-(d-1)+0 = 1 by omega]
  rw [suffix G d (c::t)]
  omega

private theorem recover (lt : b < c) (mem : c-b+1 ∈ G) :
    tally G [c,b] < tally G [c,c,b] := by
  have h : height [c,b] b = 1 := by
    rw [rise,ite_eq_left lt,height_zero _ _ (by simp),add_zero]
  have z : 0 < (first G c [c,b]).card := by
    exact card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_range.mpr lt,by rwa [topLength,h]⟩⟩
  rw [suffix G c [c,b]]
  omega

private theorem flat_or_good (t : Shape) (shape : (t ++ [c,b]).Pairwise (· ≥ ·))
    (sem : Closed G) (mem : p ∈ G) (bound : ∀ j ∈ G, j ≤ p) (pb : p ≤ b)
    (bad : tally G (t ++ [c,b]) < 2*G.card) :
    c-b+1 ∈ G ∧ (t = [] ∨ ∀ j ∈ t ++ [c,b], j = b) := by
  have bc : b ≤ c := (List.pairwise_cons.mp (List.pairwise_append.mp shape).2.1).1 _
    List.mem_cons_self
  have h := bottom_bound sem bound pb bc
  induction t with
  | nil =>
    rw [List.nil_append] at bad
    refine ⟨?_,Or.inl rfl⟩
    split at h <;> first | assumption | omega
  | cons x t ih =>
    rw [List.cons_append] at shape bad
    have small := below G [x] (t ++ [c,b])
    rw [List.cons_append,List.nil_append] at small
    obtain ⟨hit,r⟩ := ih (List.pairwise_cons.mp shape).2 (small.trans_lt bad)
    refine ⟨hit,Or.inr ?_⟩
    have no : ¬tally G (t ++ [c,b]) < tally G (x::(t ++ [c,b])) := by
      have := below G t [c,b]
      rw [ite_eq_left hit] at h
      omega
    have one := contains_one sem mem
    cases t with
    | nil =>
      rw [List.nil_append] at shape no
      have xc : c ≤ x := (List.pairwise_cons.mp shape).1 _ List.mem_cons_self
      have xeq : x = c := by
        by_contra! ne
        exact no (new_corner shape (by omega) one)
      subst x
      have eq : b = c := by
        by_contra! ne
        exact no (recover (by omega) hit)
      subst c
      simp
    | cons d t =>
      have flat := r.resolve_left (by simp)
      have eq := flat d (by simp)
      rw [List.cons_append] at shape no
      have xd : d ≤ x := (List.pairwise_cons.mp shape).1 _ List.mem_cons_self
      have xeq : x = d := by
        by_contra! ne
        exact no (new_corner shape (by omega) one)
      intro j hj
      rcases List.mem_cons.mp hj with rfl|m
      · exact xeq.trans eq
      exact flat _ m

private theorem of_width {k : ℕ} (pos : 0 < width t k) : width t k ∈ t := by
  by_cases h : k < t.length
  · simp [width,h]
  simp [width,List.getElem?_eq_none (not_lt.mp h)] at pos

theorem bottom_three (shape : (d::t ++ [c,b]).Pairwise (· ≥ ·))
    (unequal : Unequal (d::t ++ [c,b]))
    (sem : Closed G) (mem : p ∈ G) (bound : ∀ j ∈ G, j ≤ p) (pb : p ≤ b) :
    2*G.card ≤ tally G (d::t ++ [c,b]) := by
  by_contra! bad
  obtain ⟨-,flat⟩ := flat_or_good (d::t) shape sem mem bound pb bad
  have h := flat.resolve_left (by simp)
  obtain ⟨i,pos,lt⟩ := unequal
  have eq := h _ (of_width pos)
  have z := h d (by simp)
  rw [show width (d::t ++ [c,b]) 0 = d from rfl,eq] at lt
  omega

end HookAudit.Gaps

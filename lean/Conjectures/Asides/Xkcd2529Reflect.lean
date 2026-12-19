import Conjectures.Asides.Xkcd2529Bridges

/-! # Reflecting the part after the last highest vertex -/

namespace MarbleWalk.Bridges
open Finset

def mirror (y : ℕ) (p : Point) : Point := (p.1,2*(y:ℤ)-p.2)

theorem mirror_twice (y : ℕ) (p : Point) : mirror y (mirror y p) = p := by
  apply Prod.ext
  · rfl
  · simp [mirror]

theorem mirror_adj {p q : Point} (h : Adj p q) (y : ℕ) : Adj (mirror y p) (mirror y q) := by
  simp only [Adj,mirror] at h ⊢
  omega

/-- The first vertex in the list is the last vertex visited. -/
def fold (y : ℕ) : Path → Path
  | [] => []
  | p :: w => if p.2 = y then p :: w else mirror y p :: fold y w

theorem fold_twice (y : ℕ) (w : Path) : fold y (fold y w) = w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    by_cases h : p.2 = y
    · rw [fold,ite_eq_left h,fold,ite_eq_left h]
    · have he : (mirror y p).2 ≠ y := by unfold mirror; dsimp; omega
      rw [fold,ite_eq_right h,fold,ite_eq_right he,ih,mirror_twice]

variable {a t w : Path} {y z n : ℕ} {p : Point}

theorem fold_prefix (low : ∀ q ∈ a, q.2 < y) (eq : p.2 = y) :
    fold y (a ++ p :: t) = a.map (mirror y) ++ p :: t := by
  induction a with
  | nil => rw [List.nil_append,fold,ite_eq_left eq]; rfl
  | cons x a ih =>
    rw [List.cons_append,fold,ite_eq_right (low x List.mem_cons_self).ne,
      ih (fun _ h => low _ (List.mem_cons_of_mem _ h))]
    rfl

theorem fold_safe (low : ∀ q ∈ a, q.2 < y) (eq : p.2 = y) (rest : ∀ q ∈ p :: t, q.2 ≤ y)
    (hw : SAW n (a ++ p :: t)) (hh : Half (a ++ p :: t)) :
    SAW n (fold y (a ++ p :: t)) ∧ Half (fold y (a ++ p :: t)) := by
  have he : mirror y p = p := by
    apply Prod.ext
    · rfl
    · simp only [mirror]; omega
  have high {r : Point} (hr : r ∈ a.map (mirror y)) : (y:ℤ) < r.2 := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    have := low _ hq
    unfold mirror
    dsimp
    omega
  rw [fold_prefix low eq]
  refine ⟨saw_iff.mpr ⟨?_,?_,?_,?_⟩,?_⟩
  · simpa only [List.length_append,List.length_map] using hw.1
  · obtain ⟨ha,ht,e⟩ := List.isChain_append.mp hw.chain
    apply List.IsChain.append ((List.isChain_map (mirror y)).mpr
      (ha.imp fun _ _ h => mirror_adj h y)) ht
    simp only [List.getLast?_map,List.head?_cons,Option.mem_def,Option.map_eq_some_iff,Option.some.injEq]
    rintro _ ⟨u,hu,rfl⟩ _ rfl
    simpa only [he] using mirror_adj (e u hu p rfl) y
  · have eq' := hw.last
    rw [List.getLast?_append] at eq' ⊢
    cases t <;> simp at eq' ⊢ <;> assumption
  · obtain ⟨ha,ht,_⟩ := List.nodup_append.mp hw.2.2
    have hi : Function.Injective (mirror y) :=
      (show Function.LeftInverse (mirror y) (mirror y) from mirror_twice y).injective
    refine List.nodup_append.mpr ⟨ha.map hi,ht,?_⟩
    rintro q hq _ hx rfl
    exact (high hq).not_ge (rest _ hx)
  · intro q hq hne
    rcases List.mem_append.mp hq with h|h
    · exact lt_of_le_of_lt (Int.natCast_nonneg _) (high h)
    · exact hh q (List.mem_append_right _ h) hne

theorem first_peak {a : Path} (mx : ∀ q ∈ a, q.2 ≤ y) (att : ∃ q ∈ a, q.2 = y) :
    ∃ (c : Path) (p : Point) (t : Path), a = c ++ p :: t ∧
      (∀ q ∈ c, q.2 < y) ∧ p.2 = y := by
  induction a with
  | nil => simp at att
  | cons x a ih =>
    by_cases he : x.2 = y
    · exact ⟨[],x,a,rfl,by simp,he⟩
    have h : ∃ q ∈ a, q.2 = y := by simpa [he] using att
    obtain ⟨c,p,t,e,hc,hp⟩ := ih (fun _ h => mx _ (List.mem_cons_of_mem _ h)) h
    refine ⟨x::c,p,t,by simp only [e,List.cons_append],?_,hp⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact lt_of_le_of_ne (mx _ List.mem_cons_self) he
    · exact hc _ hq

end MarbleWalk.Bridges

import Conjectures.HHPGapPatterns

/-! # The set of positive integers and its exact restricted sums -/

namespace HHPGap
open Finset

abbrev Letter := ℕ × ℕ

def Valid (p : Letter) : Prop := p.1 < 10 ∧ Word p.1 p.2
def Bundle (w : List Letter) := w.Nodup ∧ ∀ p ∈ w, Valid p
def types (w : List Letter) := w.map Prod.fst
def values (w : List Letter) := (w.map Prod.snd).sum
def code (q : ℕ) (p : Letter) := 1 + q*(tag p.1 + 900*p.2)

def basis (q : ℕ) : Set ℕ := {n |
  (∃ i < q, n = q * val i) ∨ ∃ p, Valid p ∧ n = code q p}

/-- Exactly `r` pairwise distinct elements. -/
def sums (A : Set ℕ) (r : ℕ) : Set ℕ :=
  {n | ∃ l : List ℕ, l.Nodup ∧ (∀ a ∈ l, a ∈ A) ∧ l.length = r ∧ l.sum = n}

def weight (s : Finset ℕ) := ∑ i ∈ s, val i
def total (q : ℕ) := weight (range q)

variable {q n r : ℕ}

theorem positive (hq : 24 ≤ q) : ∀ n ∈ basis q, 0 < n := by
  rintro _ (⟨i,_,rfl⟩|⟨p,_,rfl⟩)
  · exact Nat.mul_pos (by omega) (marker i).1
  · unfold code
    omega

theorem code_inj (hq : 24 ≤ q) {p p' : Letter} (hp : Valid p) (hp' : Valid p')
    (h : code q p = code q p') : p = p' := by
  unfold code at h
  have h' := Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) (Nat.add_left_cancel h)
  have ha := (tag_info hp.1).1
  have hb := (tag_info hp'.1).1
  exact Prod.ext (tag_inj hp.1 hp'.1 (by omega)) (by omega)

theorem infinite (hq : 24 ≤ q) : (basis q).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨x,hx,hw⟩ := Word.large (by decide : 0 < 10) b
  refine ⟨code q (0,x), .inr ⟨_,⟨by norm_num,hw⟩,rfl⟩,?_⟩
  change b < 1+q*(tag 0+900*x)
  nlinarith [Nat.mul_le_mul_right (tag 0 + 900*x) hq]

def assemble (q : ℕ) (m : List ℕ) (w : List Letter) :=
  m.map (fun i => q * val i) ++ w.map (code q)

theorem assembled_sum (q : ℕ) (m : List ℕ) (w : List Letter) :
    (assemble q m w).sum = w.length + q * (markers m + labels (types w) + 900*values w) := by
  have h : (m.map (fun i => q * val i)).sum = q * markers m := by
    induction m with
    | nil => simp [markers]
    | cons a m ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      simp [markers, Nat.mul_add]
  have h' : (w.map (code q)).sum = w.length + q*(labels (types w) + 900*values w) := by
    induction w with
    | nil => simp [types,labels,values]
    | cons p w ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      simp only [types,labels,values,code,List.map_cons,List.sum_cons,List.length_cons]
      ring
  rw [assemble,List.sum_append,h,h']
  ring

theorem separate_terms (l : List ℕ) (h : ∀ a ∈ l, a ∈ basis q) :
    ∃ m w, (∀ i ∈ m, i < q) ∧ (∀ p ∈ w, Valid p) ∧ l.Perm (assemble q m w) := by
  induction l with
  | nil => exact ⟨[],[],by simp,by simp,.nil⟩
  | cons a l ih =>
    obtain ⟨m,w,hm,hw,he⟩ := ih (fun _ ha => h _ (List.mem_cons_of_mem _ ha))
    rcases h a (List.mem_cons_self ..) with ⟨i,hi,rfl⟩|⟨p,hp,rfl⟩
    · exact ⟨i::m,w,by simpa only [List.forall_mem_cons] using And.intro hi hm,hw,he.cons _⟩
    · refine ⟨m,p::w,hm,by simpa only [List.forall_mem_cons] using And.intro hp hw,?_⟩
      exact (he.cons _).trans List.perm_middle.symm

theorem split_sum (h : n ∈ sums (basis q) r) :
    ∃ (s : Finset ℕ) (w : List Letter), s ⊆ range q ∧ Bundle w ∧ s.card + w.length = r ∧
      n = w.length + q*(weight s + labels (types w) + 900*values w) := by
  obtain ⟨l,hnd,ha,rfl,rfl⟩ := h
  obtain ⟨m,w,hm,hw,he⟩ := separate_terms l ha
  obtain ⟨hn,hn',_⟩ := List.nodup_append.mp (he.nodup_iff.mp hnd)
  have hnm := List.Nodup.of_map _ hn
  refine ⟨m.toFinset,w,fun i hi => mem_range.mpr (hm i (List.mem_toFinset.mp hi)),
    ⟨List.Nodup.of_map _ hn',hw⟩,?_,?_⟩
  · rw [List.toFinset_card_of_nodup hnm,he.length_eq]
    simp [assemble]
  · rw [he.sum_eq,assembled_sum,weight,List.sum_toFinset _ hnm]
    rfl

theorem join_sum (hq : 24 ≤ q) {s : Finset ℕ} {w : List Letter} (hs : s ⊆ range q)
    (hw : Bundle w) (hr : s.card + w.length = r)
    (hn : n = w.length + q*(weight s + labels (types w) + 900*values w)) :
    n ∈ sums (basis q) r := by
  refine ⟨assemble q s.toList w,?_,?_,?_,?_⟩
  · have h₁ : Function.Injective (fun i => q * val i) :=
      fun _ _ h => val_inj (Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) h)
    refine List.nodup_append.mpr ⟨s.nodup_toList.map h₁,hw.1.map_on
      (fun p hp p' hp' => code_inj hq (hw.2 p hp) (hw.2 p' hp')),?_⟩
    intro a ha b hb he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hb
    have hmod := congrArg (· % q) he
    simp [code, Nat.mod_eq_of_lt (show 1 < q by omega)] at hmod
  · intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      exact .inl ⟨i,mem_range.mp (hs (mem_toList.mp hi)),rfl⟩
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
      exact .inr ⟨_,hw.2 p hp,rfl⟩
  · simpa [assemble] using hr
  · rw [assembled_sum,markers,Finset.sum_map_toList]
    exact hn.symm

end HHPGap

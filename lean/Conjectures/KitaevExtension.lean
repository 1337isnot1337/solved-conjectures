import Conjectures.KitaevComponents

/-!
# Moving words to and from a vertex deletion

Filtering deletes one letter. An injective change of alphabet preserves
alternation. To extend a uniform word it then suffices to check the new
letter's count and its alternations with the old letters.
-/

namespace KitaevTours
open Finset
open scoped Classical
noncomputable section

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {G : SimpleGraph V}
    {S : Finset V} {x y : V} {w z : List V} {k : ℕ}

theorem alternates_map (f : V → W) (hf : Function.Injective f) :
    Alternates (f x) (f y) (w.map f) ↔ Alternates x y w := by
  constructor
  · intro h p q r eq
    have := h (p.map f) (q.map f) (r.map f) (by rw [eq,List.map_append,List.map_append])
    simpa only [List.count_map_of_injective q f hf] using this
  intro h p q r eq
  obtain ⟨pq,r',hw,hpq,_⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨p',q',hpq',_,hq⟩ := List.map_eq_append_iff.mp hpq
  rw [← hq,List.count_map_of_injective q' f hf,List.count_map_of_injective q' f hf]
  exact h p' q' r' (by rw [hw,hpq'])

theorem OnSet.extend (old : OnSet G S k w) (fresh : x ∉ S)
    (keep : z.filter (fun v => decide (v ≠ x)) = w) (copies : z.count x = k)
    (incident : ∀ y ∈ S, Alternates x y z ↔ G.Adj x y) :
    OnSet G (insert x S) k z := by
  let test := fun v => decide (v ≠ x)
  have yes (v) (hv : v ∈ S) : test v := decide_eq_true (fun e => fresh (e ▸ hv))
  constructor
  · intro v hv
    by_cases eq : v = x
    · exact mem_insert.mpr (.inl eq)
    apply mem_insert_of_mem
    apply old.inside
    rw [← keep]
    exact List.mem_filter.mpr ⟨hv,decide_eq_true eq⟩
  · intro v hv
    rcases mem_insert.mp hv with rfl|h
    · exact copies
    have hc := old.copies _ h
    change z.filter test = w at keep
    rwa [← keep,List.count_filter (yes v h)] at hc
  intro u hu v hv ne
  rcases mem_insert.mp hu with rfl|huS
  · exact incident v ((mem_insert.mp hv).resolve_left ne.symm)
  rcases mem_insert.mp hv with eq|hvS
  · subst x
    have flip : Alternates u v z ↔ Alternates v u z :=
      ⟨fun h a b c e => (h a b c e).symm,fun h a b c e => (h a b c e).symm⟩
    rw [flip,G.adj_comm,incident u huS]
  change z.filter test = w at keep
  rw [← alternates_filter test (yes u huS) (yes v hvS),keep,old.adj u huS v hvS ne]

omit [DecidableEq V] in
private theorem first_occurrence (hy : y ∈ w) :
    ∃ p q, w = p ++ y :: q ∧ y ∉ p := by
  classical
  induction w with
  | nil => exact (List.not_mem_nil hy).elim
  | cons v vs ih =>
    by_cases eq : v = y
    · exact ⟨[],vs,by simp [eq],by simp⟩
    obtain ⟨p,q,h,notin⟩ := ih ((List.mem_cons.mp hy).resolve_left (Ne.symm eq))
    exact ⟨v :: p,q,by simp [h],by simp [notin,Ne.symm eq]⟩

theorem two_occurrences (hy : 2 ≤ w.count y) :
    ∃ p q r, w = p ++ y :: (q ++ y :: r) ∧ y ∉ p ∧ y ∉ q := by
  obtain ⟨p,t,rfl,np⟩ := first_occurrence (List.count_pos_iff.mp (by omega : 0 < w.count y))
  rw [List.count_append,List.count_eq_zero_of_not_mem np,List.count_cons_self] at hy
  obtain ⟨q,r,rfl,nq⟩ := first_occurrence (List.count_pos_iff.mp (by omega : 0 < t.count y))
  exact ⟨p,q,r,rfl,np,nq⟩


namespace CopyLetter

def beforeEach (x y : V) : List V → List V
  | [] => []
  | a :: vs => if a = y then x :: a :: beforeEach x y vs else a :: beforeEach x y vs

theorem keep (ne : x ≠ y) (nx : x ∉ w) :
    (beforeEach x y w).filter (fun a => decide (a ≠ x)) = w := by
  induction w with
  | nil => rfl
  | cons a vs ih =>
    have fresh : a ≠ x := fun h => nx (List.mem_cons.mpr (.inl h.symm))
    have n : x ∉ vs := fun h => nx (List.mem_cons_of_mem _ h)
    by_cases e : a = y
    · subst a
      rw [beforeEach,ite_eq_left (rfl : y = y)]
      simp only [List.filter_cons,ih n]
      simp [ne.symm]
    rw [beforeEach,ite_eq_right e]
    simp only [List.filter_cons,ih n]
    simp [fresh]

theorem count (ne : x ≠ y) (nx : x ∉ w) :
    (beforeEach x y w).count x = w.count y := by
  induction w with
  | nil => rfl
  | cons a vs ih =>
    have fresh : a ≠ x := fun h => nx (List.mem_cons.mpr (.inl h.symm))
    have n : x ∉ vs := fun h => nx (List.mem_cons_of_mem _ h)
    by_cases e : a = y
    · subst a
      simp [beforeEach,ne.symm,ih n]
    simp [beforeEach,e,fresh,ih n]

theorem remove_eq (nx : x ∉ w) : w.filter (fun a => decide (a ≠ x)) = w :=
  List.filter_eq_self.mpr fun _ h => decide_eq_true (fun eq => nx (eq ▸ h))

end CopyLetter

namespace Surplus

def deletion (G : SimpleGraph V) (x : V) : SimpleGraph {v : V // v ≠ x} where
  Adj u v := G.Adj u.val v.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.ne rfl⟩

def Deletions (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ x : V, ∃ w : List {v : V // v ≠ x}, (∀ z, w.count z = k) ∧ Represents (deletion G x) w

theorem Deletions.word [Fintype V] (h : Deletions G k) (x : V) :
    ∃ w, OnSet G (univ.erase x) k w := by
  obtain ⟨w,copies,rep⟩ := h x
  let f : {v : V // v ≠ x} → V := Subtype.val
  have inj : Function.Injective f := Subtype.val_injective
  refine ⟨w.map f,?_,?_,?_⟩
  · intro y hy
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    exact mem_erase.mpr ⟨v.property,mem_univ _⟩
  · intro y hy
    let z : {v : V // v ≠ x} := ⟨y,(mem_erase.mp hy).1⟩
    exact (List.count_map_of_injective w f inj z).trans (copies z)
  intro y hy z hz ne
  let a : {v : V // v ≠ x} := ⟨y,(mem_erase.mp hy).1⟩
  let b : {v : V // v ≠ x} := ⟨z,(mem_erase.mp hz).1⟩
  have ab : a ≠ b := fun e => ne (congrArg f e)
  exact (alternates_map (w := w) (x := a) (y := b) f inj).trans
    ((alternates_iff ab).trans (rep.edges a b ab))

end Surplus

theorem Represents.delete (hw : Represents G w) (x : V) :
    ∃ ys, Represents (Surplus.deletion G x) ys := by
  let p := fun v => decide (v ≠ x)
  let z := w.filter p
  have nz (a) (ha : a ∈ z) : a ≠ x := of_decide_eq_true (List.mem_filter.mp ha).2
  let ys := z.attachWith (· ≠ x) nz
  let f : {v : V // v ≠ x} → V := Subtype.val
  have inj : Function.Injective f := Subtype.val_injective
  have eq : ys.map f = z := List.attachWith_map_subtype_val nz
  refine ⟨ys,?_,?_⟩
  · intro v
    have h : f v ∈ ys.map f := by
      rw [eq]
      exact List.mem_filter.mpr ⟨hw.covers _,decide_eq_true v.property⟩
    obtain ⟨u,hu,he⟩ := List.mem_map.mp h
    exact inj he ▸ hu
  intro u v ne
  rw [← alternates_iff ne,← alternates_map f inj,eq]
  exact (alternates_filter p (decide_eq_true u.property) (decide_eq_true v.property)).trans
    ((alternates_iff (inj.ne ne)).trans (hw.edges _ _ (inj.ne ne)))

end
end KitaevTours

import Conjectures.CompoundTraceBinaryFraction

/-! Select a minimum among the entries that pass a given test. The scan
compares each new entry against the current index, even when that index
still points to the default. Count two table accesses, a branch and the
four Boolean operations on the selection flags at every step. -/

namespace CompoundTrace.RandomTape.Binary
open Finset

structure Choice (I : Type) where
  idx : I
  active : Bool
  work : ℕ

variable {I : Type} {w b p : ℕ} {v : I → Fraction} {f : I → ℚ} {good : I → Test}

def select (v : I → Fraction) (good : I → Test) (i : I) (t : Choice I) : Choice I :=
  let a := good i
  let c := leTest (v i) (v t.idx)
  let take := a.yes && ((!t.active) || c.yes)
  ⟨if take then i else t.idx,a.yes || t.active,t.work+a.work+c.work+7⟩

def scan (v : I → Fraction) (good : I → Test) (seed : I) : List I → Choice I
  | [] => ⟨seed,false,1⟩
  | i::is => select v good i (scan v good seed is)

private structure Valid (f : I → ℚ) (good : I → Test) (xs : List I) (t : Choice I) : Prop where
  mem : t.active = true → t.idx ∈ xs ∧ (good t.idx).yes = true
  best : ∀ j ∈ xs, (good j).yes = true → t.active = true ∧ f t.idx ≤ f j

private theorem Valid.extend {xs : List I} {t : Choice I} (h : Valid f good xs t)
    (hv : ∀ i, Rep w b (v i) (f i)) (hw : b+b ≤ w) (i : I) :
    Valid f good (i::xs) (select v good i t) := by
  have hc := (hv i).le (hv t.idx) hw
  by_cases hi : (good i).yes = true
  · by_cases hh : t.active = true
    · by_cases he : f i ≤ f t.idx
      · simp only [select,hc,hi,hh,he,decide_true,Bool.not_true,Bool.false_or,
          Bool.true_and,Bool.true_or,ite_true]
        refine ⟨fun _ => ⟨List.mem_cons_self,hi⟩,fun j hj hj' => ⟨rfl,?_⟩⟩
        rcases List.mem_cons.mp hj with rfl|hm
        · exact le_rfl
        exact he.trans (h.best j hm hj').2
      simp only [select,hc,hi,hh,he,decide_false,Bool.not_true,Bool.false_or,
        Bool.true_and,Bool.true_or,Bool.false_eq_true,ite_false]
      obtain ⟨hm,hb⟩ := h.mem hh
      refine ⟨fun _ => ⟨List.mem_cons_of_mem _ hm,hb⟩,fun j hj hj' => ⟨rfl,?_⟩⟩
      rcases List.mem_cons.mp hj with rfl|hm'
      · exact le_of_not_ge he
      exact (h.best j hm' hj').2
    have ht := Bool.eq_false_iff.mpr hh
    simp only [select,hi,ht,Bool.not_false,Bool.true_or,Bool.true_and,ite_true]
    refine ⟨fun _ => ⟨List.mem_cons_self,hi⟩,fun j hj hj' => ⟨rfl,?_⟩⟩
    rcases List.mem_cons.mp hj with rfl|hm
    · exact le_rfl
    exact (hh (h.best j hm hj').1).elim
  have ht := Bool.eq_false_iff.mpr hi
  simp only [select,ht,Bool.false_and,Bool.false_or,Bool.false_eq_true,ite_false]
  constructor
  · intro ha
    exact ⟨List.mem_cons_of_mem _ (h.mem ha).1,(h.mem ha).2⟩
  intro j hj hj'
  rcases List.mem_cons.mp hj with rfl|hm
  · exact (hi hj').elim
  exact h.best j hm hj'

private theorem scan_valid (hv : ∀ i, Rep w b (v i) (f i)) (hw : b+b ≤ w)
    (good : I → Test) (seed : I) (xs : List I) : Valid f good xs (scan v good seed xs) := by
  induction xs with
  | nil => exact ⟨by simp [scan],by simp⟩
  | cons i xs ih => exact ih.extend hv hw i

theorem scan_work (hv : ∀ i, Rep w b (v i) (f i)) (hw : b+b ≤ w)
    (hp : ∀ i, (good i).work ≤ p) (seed : I) (xs : List I) :
    (scan v good seed xs).work ≤ 1 + xs.length * (p+crossCost w+7) := by
  induction xs with
  | nil => simp [scan]
  | cons i xs ih =>
    simp only [scan,select,(hv i).le (hv _) hw,List.length_cons,Nat.succ_mul]
    have := hp i
    omega

/-- Scan a complete list of indices. The predicate can depend on all the
values, as in the median computation. -/
theorem scan_eq (hv : ∀ i, Rep w b (v i) (f i)) (hw : b+b ≤ w)
    (seed : I) (xs : List I) (hall : ∀ i, i ∈ xs)
    {s : Finset I} (hs : s.Nonempty) (hp : ∀ i, (good i).yes = true ↔ i ∈ s) :
    Rep w b (v (scan v good seed xs).idx) (s.inf' hs f) := by
  have h := scan_valid hv hw good seed xs
  obtain ⟨i,hi⟩ := id hs
  have hm := (hp _).mp (h.mem (h.best i (hall i) ((hp _).mpr hi)).1).2
  have he : s.inf' hs f = f (scan v good seed xs).idx := le_antisymm (inf'_le f hm)
    (le_inf' hs f fun j hj => (h.best j (hall j) ((hp j).mpr hj)).2)
  rw [he]
  exact hv _

end CompoundTrace.RandomTape.Binary

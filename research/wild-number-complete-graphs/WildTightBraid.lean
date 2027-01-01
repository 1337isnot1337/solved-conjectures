import WildTightHex

/-! # Commutation and the six remaining points -/

namespace WildFour.Factorization.Rooted.Design.Tight
open Finset

variable {V C : Type*}

section Maps
variable [DecidableEq V] {a b : V → V}

/-- Partner involutions of different colours. -/
structure Partners (a b : V → V) : Prop where
  left : ∀ x, a (a x) = x
  right : ∀ x, b (b x) = x
  left_ne : ∀ x, a x ≠ x
  right_ne : ∀ x, b x ≠ x
  diff : ∀ x, a x ≠ b x

/-- On a hexagon the two alternating three-step walks meet. -/
structure Pair (a b : V → V) : Prop extends Partners a b where
  braid : ∀ x, a (b x) ≠ b (a x) → a (b (a x)) = b (a (b x))

def quad (a b : V → V) (x : V) : Finset V := {x,a x,b x,a (b x)}

theorem Partners.four (p : Partners a b) (x : V) : (quad a b x).card = 4 := by
  rcases p with ⟨A,B,A',B',D⟩
  exact card_eq_four.mpr ⟨_,_,_,_,by grind,by grind,by grind,by grind,by grind,by grind,rfl⟩

theorem Partners.braid {x : V} (p : Partners a b) (S : Finset V) (six : S.card = 6)
    (st : ∀ u ∈ S, a u ∈ S ∧ b u ∈ S) (hx : x ∈ S)
    (bad : a (b x) ≠ b (a x)) : a (b (a x)) = b (a (b x)) := by
  by_contra ne
  let W : Finset V := {x,a x,b x,a (b x),b (a x),a (b (a x)),b (a (b x))}
  have ax := (st x hx).1
  have bx := (st x hx).2
  have ab := (st _ bx).1
  have ba := (st _ ax).2
  have sub : W ⊆ S := by
    simp only [W,insert_subset_iff,singleton_subset_iff]
    exact ⟨hx,ax,bx,ab,ba,(st _ ba).1,(st _ ab).2⟩
  have card : W.card = 7 := by
    rcases p with ⟨A,B,A',B',D⟩
    unfold W
    repeat' rw [card_insert_of_notMem]
    all_goals simp only [mem_insert,mem_singleton,card_singleton]
    all_goals grind
  have := card_le_card sub
  omega

end Maps

variable [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  {F : Factorization V C} {i j : C}

omit [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C] in
theorem partners (ne : i ≠ j) : Partners (F.mate i) (F.mate j) :=
  ⟨F.invol i,F.invol j,F.ne i,F.ne j,fun x => (F.colour_mate_inj x).ne ne⟩

theorem quad_piece {x : V} (ne : i ≠ j)
    (eq : F.mate i (F.mate j x) = F.mate j (F.mate i x)) :
    quad (F.mate i) (F.mate j) x ∈ pieces F {i,j} := by
  refine piece_iff.mpr ⟨(partners ne).four x,?_⟩
  intro c hc v hv
  simp only [mem_insert,mem_singleton] at hc
  rcases hc with rfl|rfl
  · simp [quad] at hv ⊢
    grind [WildFour.Factorization.invol]
  · simp [quad,eq] at hv ⊢
    grind [WildFour.Factorization.invol]

theorem misses (ne : i ≠ j) {x : V} :
    x ∈ leftover F {i,j} ↔ F.mate i (F.mate j x) ≠ F.mate j (F.mate i x) := by
  constructor
  · exact fun hx eq => (outside_square.mpr ⟨_,quad_piece ne eq,by simp [quad]⟩) hx
  intro miss
  by_contra out
  obtain ⟨Q,hq,hx⟩ := outside_square.mp out
  obtain ⟨sz,st⟩ := piece_iff.mp hq
  have a := st i (by simp)
  have b := st j (by simp)
  have eq : quad (F.mate i) (F.mate j) x = Q := by
    refine eq_of_subset_of_card_le ?_ ?_
    · simp [quad,insert_subset_iff,hx,a x hx,b x hx,a _ (b x hx)]
    · rw [sz,(partners ne).four]
  have hh := b _ (a _ hx)
  rw [← eq] at hh
  simp only [quad,mem_insert,mem_singleton] at hh
  have p := partners (F := F) ne
  rcases p with ⟨A,B,A',B',D⟩
  grind

theorem pair (nv : Fintype.card V = 34) (ne : i ≠ j) (full : tight F {i,j}) :
    Pair (F.mate i) (F.mate j) := by
  refine ⟨partners ne,fun x h => ?_⟩
  have two := card_pair ne
  have st := leftover_stable (F := F) two
  exact (partners ne).braid _ (leftover_size nv two full)
    (fun u hu => ⟨st i (by simp) u hu,st j (by simp) u hu⟩) ((misses ne).mpr h) h


/-- Any two exceptions to commutation occur on the same hexagon. -/
structure Single {V : Type*} (a b : V → V) : Prop extends Pair a b where
  orbit : ∀ x y, a (b x) ≠ b (a x) → a (b y) ≠ b (a y) →
    y = x ∨ y = a x ∨ y = b x ∨ y = a (b x) ∨ y = b (a x) ∨ y = a (b (a x))

theorem single (nv : Fintype.card V = 34) (ne : i ≠ j) (full : tight F {i,j}) :
    Single (F.mate i) (F.mate j) := by
  refine ⟨pair nv ne full,fun x y bad bad' => ?_⟩
  let a := F.mate i
  let b := F.mate j
  let W : Finset V := {x,a x,b x,a (b x),b (a x),a (b (a x))}
  have card : W.card = 6 := by
    have p : Partners a b := partners ne
    rcases p with ⟨A,B,A',B',D⟩
    change a (b x) ≠ b (a x) at bad
    unfold W
    repeat' rw [card_insert_of_notMem]
    all_goals simp only [mem_insert,mem_singleton,card_singleton]
    all_goals grind
  have two := card_pair ne
  have st := leftover_stable (F := F) two
  have A := st i (by simp)
  have B := st j (by simp)
  have hx := (misses ne).mpr bad
  have sub : W ⊆ leftover F {i,j} := by
    simp only [W,insert_subset_iff,singleton_subset_iff]
    exact ⟨hx,A _ hx,B _ hx,A _ (B _ hx),B _ (A _ hx),A _ (B _ (A _ hx))⟩
  have eq := eq_of_subset_of_card_le sub (by rw [card,leftover_size nv two full])
  have hy := (misses ne).mpr bad'
  rw [← eq] at hy
  simpa only [W,mem_insert,mem_singleton,a,b] using hy

end WildFour.Factorization.Rooted.Design.Tight

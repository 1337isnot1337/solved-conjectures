import WildRepairSquares

/-! # Read the original pair of forcing exchanges, even after further changes -/

namespace WildExchange.Double
attribute [local irreducible] independent
open Finset

def area (e : Token × Token) := rows e.1 ∪ rows e.2

variable {V : Type*} {f : Port → Port} {e : Token × Token} (P Q : Layout V)

theorem act_key {u} (hu : u ∈ moves f) : key (act f u) = u := realizes hu

theorem act_rows {u} (hu : u ∈ moves f) (i : Block) :
    block (act f u) i ↔ i ∈ rows u := by
  have eq : rows u = { (act f u).1.1, (act f u).2.1 } :=
    (congrArg rows (realizes hu)).symm.trans (rows_pair _ _)
  rw [eq,mem_insert,mem_singleton]
  rfl

theorem apart_rows {u v} (h : (u,v) ∈ independent f) {i} (hi : block (act f u) i) :
    ¬ block (act f v) i := by
  obtain ⟨hu,hv,d⟩ := membership h
  exact fun a => disjoint_left.mp d ((act_rows hu _).mp hi) ((act_rows hv _).mp a)

theorem size_area (far : Far f) (h : e ∈ independent f) : (area e).card = 4 := by
  obtain ⟨u,v⟩ := e
  obtain ⟨hu,hv,d⟩ := membership h
  exact (card_union_of_disjoint d).trans (by rw [off far hu,off far hv])

theorem fixed_after (s : Move) (p : Port) (absent : ¬ block s p.1) :
    change P s (some p) = P (some p) := by
  have a : p ≠ s.1 := fun h => absent (Or.inl (congrArg Prod.fst h))
  have b : p ≠ s.2 := fun h => absent (Or.inr (congrArg Prod.fst h))
  simp [change,Equiv.swap_apply_def,a,b]

theorem before {i : Block} (h : e ∈ independent f) (free : i ∉ area e) :
    rests P (start P f e) i := by
  obtain ⟨u,v⟩ := e
  obtain ⟨hu,hv,_⟩ := membership h
  intro p hp
  subst i
  have a : ¬block (act f u) p.1 := fun a => free (mem_union_left _ ((act_rows hu _).mp a))
  have b : ¬block (act f v) p.1 := fun b => free (mem_union_right _ ((act_rows hv _).mp b))
  exact (fixed_after _ _ p b).trans (fixed_after _ _ p a)

theorem still_seen (far : Far f) {u v} (h : (u,v) ∈ independent f)
    (stay : ∀ p : Port, p.1 ∈ rows u → Q (some p) = start P f (u,v) (some p)) :
    Witness P Q (act f u) := by
  apply holds
  refine ⟨(far (origin f u)).symm,?_⟩
  intro p hp
  rw [stay p ((act_rows (membership h).1 _).mp hp)]
  apply (fixed_after (change P (act f u)) (act f v) p (apart_rows h hp)).trans
  simp [change,go,Equiv.swap_apply_def,apply_ite some]

def clean (f : Port → Port) (e : Token × Token) :=
  ∀ p : Port, p.1 ∈ area e → Q (some p) = start P f e (some p)

def reads (f : Port → Port) (e : Token × Token) :=
  ∀ u ∈ moves f, Witness P Q (act f u) ↔ u = e.1 ∨ u = e.2

theorem reads_of (far : Far f) (h : e ∈ independent f)
    (stay : clean P Q f e)
    (exclude : ∀ z ∈ moves f, Witness P Q (act f z) →
      (∀ i, block (act f z) i → i ∉ area e) → False) :
    reads P Q f e := by
  obtain ⟨u,v⟩ := e
  obtain ⟨hu,hv,_⟩ := membership h
  have a := still_seen P Q far h fun p hp => stay p (mem_union_left _ hp)
  have b := still_seen P Q far (apart h) fun p hp => by
    exact (stay p (mem_union_right _ hp)).trans (congrArg (fun R : Layout V => R (some p))
      (commutes P far h))
  intro z hz
  change Witness P Q (act f z) ↔ z = u ∨ z = v
  constructor
  · intro c
    by_contra n
    apply exclude z hz c
    intro i hi used
    apply n
    rcases mem_union.mp used with ra|rb
    · left
      simpa only [act_key hz,act_key hu] using unique_key P Q c a i hi ((act_rows hu _).mpr ra)
    right
    simpa only [act_key hz,act_key hv] using unique_key P Q c b i hi ((act_rows hv _).mpr rb)
  rintro (rfl|rfl)
  · exact a
  exact b
theorem read_recover {R : Layout V} {d}
    (h : e ∈ independent f) (_g : d ∈ independent f)
    (a : reads P Q f e) (b : reads P R f d) (same : together Q = together R) :
    e = d ∨ e = d.swap := by
  obtain ⟨s,t⟩ := e
  obtain ⟨u,v⟩ := d
  obtain ⟨hs,ht,_,ne⟩ := independent_iff.mp h
  have align (z) (hz : z ∈ moves f) : z = s ∨ z = t ↔ z = u ∨ z = v := by
    apply ((a z hz).symm.trans _)
    refine Iff.trans ?_ (b z hz)
    unfold Witness relative
    rw [same]
  have first := (align s hs).mp (Or.inl rfl)
  have second := (align t ht).mp (Or.inr rfl)
  rcases first with x|x <;> rcases second with y|y
  · exact (ne (x.trans y.symm)).elim
  · exact Or.inl (Prod.ext x y)
  · exact Or.inr (Prod.ext x y)
  exact (ne (x.trans y.symm)).elim

end WildExchange.Double

/-!
# A transition to distance exactly two

Keep two already isolated triples fixed. Any winning exchange
must exchange one point of each. If a move on other triples
destroys the last such win, its endpoint has distance exactly two.
-/

namespace WildExchange.Double
attribute [local irreducible] independent
open Finset WildFour

variable {V C : Type*} [Fintype C] (F : Factorization V C)
variable (P Q : Layout V) (A : Finset Block)

def immediate := ∃ s, bad F (change Q s) = ∅

def guarded := ∃ p q : Port, ∃ c d : C, p.1 ∈ A ∧ q.1 ∈ A ∧ p.1 ≠ q.1 ∧
    c ≠ d ∧ frozen F Q p c ∧ frozen F Q q d

def outside (s : Move) := s.1.1 ∉ A ∧ s.2.1 ∉ A

def distance_two :=
  Q none = P none ∧ bad F Q ≠ ∅ ∧ ¬ immediate F Q ∧
    ∃ s t : Move, separated s t ∧
      bad F (change (change Q s) t) = ∅ ∧
      change (change Q s) t = change (change Q t) s

omit [Fintype C] in
theorem keep_guard {s : Move} (h : guarded F Q A) (out : outside A s) :
    guarded F (change Q s) A := by
  obtain ⟨p,q,c,d,a,b,n,m,x,y⟩ := h
  exact ⟨p,q,c,d,a,b,n,m,
    preserves F Q x (fun e => out.1 (e ▸ a)) (fun e => out.2 (e ▸ a)),
    preserves F Q y (fun e => out.1 (e ▸ b)) (fun e => out.2 (e ▸ b))⟩

theorem guard_bad (h : guarded F Q A) : bad F Q ≠ ∅ := by
  obtain ⟨p,_,c,_,_,_,_,_,x,_⟩ := h
  exact nonempty_iff_ne_empty.mp ⟨c,isolates F Q p c x.1 x.2⟩

theorem start_guard (won : bad F P = ∅) {e}
    (h : e ∈ independent (target F P)) :
    guarded F (start P (target F P) e) (area e) := by
  obtain ⟨u,v⟩ := e
  let f := target F P
  let s := act f u
  let t := act f v
  let c := label F P s.1
  let d := label F P t.1
  obtain ⟨hu,hv,_⟩ := membership h
  have sep : separated s t := separated_of (away F P won) h
  have a : s.1.1 ∈ rows u := (act_rows hu _).mp (Or.inl rfl)
  have b : t.1.1 ∈ rows v := (act_rows hv _).mp (Or.inl rfl)
  refine ⟨s.1,t.1,c,d,mem_union_left _ a,mem_union_right _ b,sep.2.2.1,?_,?_,?_⟩
  · intro eq
    have same : s.2 = t.2 := Option.some.inj
      (((target_eq F P s.1).symm.trans (congrArg (fun j => step F P j none) eq)).trans
        (target_eq F P t.1))
    exact sep.2.2.2.2.2 (congrArg Prod.fst same)
  · exact preserves F _ (s := t) (single F P won hu) sep.2.2.1 sep.2.2.2.1
  rw [commutes P (away F P won) h]
  exact preserves F _ (s := s) (single F P won hv) sep.2.2.1.symm sep.2.2.2.2.1.symm

theorem unavoidable {s p c} (h : frozen F Q p c) (win : bad F (change Q s) = ∅) :
    block s p.1 := by
  by_contra n
  obtain ⟨a,b⟩ := not_or.mp n
  have x := preserves F Q h a b
  have hc := isolates F _ _ _ x.1 x.2
  simp [win] at hc

theorem hits {s} (h : guarded F Q A) (win : bad F (change Q s) = ∅) :
    s.1.1 ∈ A ∧ s.2.1 ∈ A ∧ s.1.1 ≠ s.2.1 := by
  obtain ⟨p,q,c,d,a,b,n,_,x,y⟩ := h
  rcases unavoidable F Q x win with i|i <;> rcases unavoidable F Q y win with j|j
  · exact (n (i.trans j.symm)).elim
  · exact ⟨i ▸ a,j ▸ b,fun e => n (i.trans (e.trans j.symm))⟩
  · exact ⟨j ▸ b,i ▸ a,fun e => n (i.trans (e.symm.trans j.symm))⟩
  exact (n (i.trans j.symm)).elim

theorem blocked (h : guarded F Q A) {z c} (out : z.1 ∉ A) (third : frozen F Q z c) :
    ¬immediate F Q := by
  rintro ⟨s,win⟩
  obtain ⟨a,b,_⟩ := hits F Q A h win
  rcases unavoidable F Q third win with i|i
  · exact out (i.symm ▸ a)
  exact out (i.symm ▸ b)
theorem transition {s} (root : Q none = P none) (h : guarded F Q A)
    (out : outside A s) (diff : s.1.1 ≠ s.2.1)
    (yes : immediate F Q) (no : ¬immediate F (change Q s)) :
    distance_two F P (change Q s) := by
  obtain ⟨t,win⟩ := yes
  obtain ⟨a,b,d⟩ := hits F Q A h win
  have sep : separated s t := ⟨diff,d,fun e => out.1 (e.symm ▸ a),
    fun e => out.1 (e.symm ▸ b),fun e => out.2 (e.symm ▸ a),fun e => out.2 (e.symm ▸ b)⟩
  refine ⟨(change_root Q s).trans root,guard_bad F _ A (keep_guard F Q A h out),
    no,s,t,sep,?_,commute _ s t sep⟩
  rw [undo,win]

theorem already (won : bad F P = ∅) {e} (h : e ∈ independent (target F P))
    (no : ¬immediate F (start P (target F P) e)) :
    distance_two F P (start P (target F P) e) := by
  obtain ⟨r,s,t,c,d,sep,_,_,_,a,_,_,_,u,v⟩ := repairs F P won h
  exact ⟨r,nonempty_iff_ne_empty.mp ⟨c,a⟩,no,s,t,sep,by rw [u,won],u.trans v.symm⟩

end WildExchange.Double

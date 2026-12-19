module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max

/-!
# Majority correspondence assignments at the incident degree bound

At an optimum, any bad vertex has no incoming match. The equality case
is handled by changing a bad vertex while avoiding its original label.
-/

@[expose] public section

namespace RegularMajority.Incident
noncomputable section
open Finset
open scoped Classical

abbrev Label := Fin 3
abbrev Paint (V : Type*) := V → Label
abbrev Scheme (V : Type*) := V → V → Equiv.Perm Label

variable {V : Type*} [Fintype V]

def arc (G : V → V → Prop) (p : Scheme V) (x y : V) (a b : Label) : ℕ :=
  if G x y ∧ b = p x y a then 1 else 0

def out (G : V → V → Prop) (p : Scheme V) (c : Paint V) (x : V) (a : Label) :=
  ∑ y, arc G p x y a (c y)

def inc (G : V → V → Prop) (p : Scheme V) (c : Paint V) (x : V) (a : Label) :=
  out G p c x a + ∑ y, arc G p y x (c y) a

def cost (G : V → V → Prop) (p : Scheme V) (c : Paint V) :=
  ∑ x, out G p c x (c x)

def MinCost (G : V → V → Prop) (p : Scheme V) (c : Paint V) :=
  ∀ d, cost G p c ≤ cost G p d

def Bad (G : V → V → Prop) (p : Scheme V) (t : V → ℕ) (c : Paint V) (x : V) :=
  t x ≤ out G p c x (c x)

def put (c : Paint V) (x : V) (a : Label) : Paint V := fun y => if y = x then a else c y

omit [Fintype V] in
@[simp] lemma put_here (c : Paint V) (x : V) (a : Label) : put c x a x = a := by
  simp [put]

omit [Fintype V] in
lemma put_else (c : Paint V) (x : V) (a : Label) {y : V} (h : y ≠ x) :
    put c x a y = c y := by simp [put,h]

variable {G : V → V → Prop} {p : Scheme V} {t : V → ℕ} {c g : Paint V} {x : V}

lemma change_cost (hl : ∀ z, ¬G z z) (p : Scheme V) (c : Paint V) (x : V) (a : Label) :
    cost G p (put c x a) + inc G p c x (c x) = cost G p c + inc G p c x a := by
  have one (z : V) :
      out G p (put c x a) z (put c x a z) +
        (if z = x then out G p c z (c z) else 0) + arc G p z x (c z) (c x) =
      out G p c z (c z) + (if z = x then out G p c z a else 0) + arc G p z x (c z) a := by
    by_cases e : z = x
    · subst z
      have h : out G p (put c x a) x a = out G p c x a := by
        apply sum_congr rfl
        intro y _
        by_cases hy : y = x
        · simp [hy,arc,hl]
        · rw [put_else c x a hy]
      simp [h,arc,hl,add_comm]
    rw [put_else c x a e, ite_eq_right e, ite_eq_right e, add_zero, add_zero]
    have h (y : V) :
        arc G p z y (c z) (put c x a y) + (if y = x then arc G p z y (c z) (c y) else 0) =
        arc G p z y (c z) (c y) + (if y = x then arc G p z y (c z) a else 0) := by
      by_cases hy : y = x
      · simp [hy,add_comm]
      · simp [put_else c x a hy,hy]
    have eq := sum_congr (s₁ := (univ : Finset V)) rfl (fun y _ => h y)
    simpa only [sum_add_distrib, sum_ite_eq',mem_univ, ite_true,out] using eq
  have eq := sum_congr (s₁ := (univ : Finset V)) rfl (fun z _ => one z)
  simpa only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, cost, inc, add_assoc] using eq

lemma sum_inc (G : V → V → Prop) (p : Scheme V) (c : Paint V) (x : V) :
    ∑ a, inc G p c x a =
      (univ.filter (G x)).card + (univ.filter fun y => G y x).card := by
  unfold inc out
  rw [sum_add_distrib, sum_comm, sum_comm (γ := Label)]
  simp only [card_filter]
  congr 1
  · apply sum_congr rfl
    intro y _
    by_cases h : G x y
    · simp [arc,h, ← Equiv.symm_apply_eq]
    · simp [arc,h]
  · apply sum_congr rfl
    intro y _
    by_cases h : G y x <;> simp [arc,h]

lemma labels : ∀ a : Label, a = 0 ∨ a = 1 ∨ a = 2 := by decide

lemma spare : ∀ a b : Label, ∃ z : Label, z ≠ a ∧ z ≠ b := by decide

lemma identify : ∀ a b c d : Label, a ≠ b → a ≠ c → b ≠ c → a ≠ d → b ≠ d → c = d := by decide

lemma neutral (hl : ∀ z, ¬G z z)
    (ht : (univ.filter (G x)).card + (univ.filter fun y => G y x).card ≤ 3 * t x)
    (hc : MinCost G p c) (hx : Bad G p t c x) :
    (∀ a, MinCost G p (put c x a)) ∧
    (∀ y, G y x → c x ≠ p y x (c y)) := by
  have low (a : Label) : inc G p c x (c x) ≤ inc G p c x a := by
    have := change_cost hl p c x a
    have := hc (put c x a)
    omega
  have sum := sum_inc G p c x
  rw [Fin.sum_univ_three] at sum
  have h0 := low 0
  have h1 := low 1
  have h2 := low 2
  have bound : t x ≤ inc G p c x (c x) := hx.trans (Nat.le_add_right _ _)
  have equal (a : Label) : inc G p c x a = t x := by
    have h := labels a
    rcases h with rfl | rfl | rfl <;> omega
  constructor
  · intro a d
    have h := change_cost hl p c x a
    rw [equal,equal] at h
    exact (Nat.add_right_cancel h).le.trans (hc d)
  · intro y hy he
    have h := equal (c x)
    unfold inc at h
    have pos := single_le_sum (f := fun z => arc G p z x (c z) (c x))
      (fun _ _ => Nat.zero_le _) (mem_univ y)
    have one : arc G p y x (c y) (c x) = 1 := ite_eq_left ⟨hy,he⟩
    rw [one] at pos
    unfold Bad at hx
    omega

/-- For a set in which every vertex has an initially matching predecessor,
none of its vertices can be the first one changed. -/
def Locked (G : V → V → Prop) (p : Scheme V) (g c : Paint V) : Prop :=
  ∀ S : Finset V, (∀ y ∈ S, ∃ z ∈ S, G z y ∧ g y = p z y (g z)) →
    ∀ y ∈ S, c y = g y

def Closed (G : V → V → Prop) (p : Scheme V) (t : V → ℕ) (g : Paint V)
    (C : Finset (Paint V)) : Prop :=
  ∀ c ∈ C, ∀ x, Bad G p t c x → ∀ a, a ≠ g x → put c x a ∈ C

structure Basin (G : V → V → Prop) (p : Scheme V) (t : V → ℕ) (g : Paint V)
    (C : Finset (Paint V)) : Prop where
  nonempty : C.Nonempty
  ok : ∀ c ∈ C, MinCost G p c ∧ Locked G p g c
  closed : Closed G p t g C

variable {C : Finset (Paint V)}

structure Terminal (G : V → V → Prop) (p : Scheme V) (t : V → ℕ) (g : Paint V)
    (C : Finset (Paint V)) : Prop extends Basin G p t g C where
  least : ∀ D, Basin G p t g D → C.card ≤ D.card

lemma exists_terminal (hl : ∀ z, ¬G z z)
    (ht : ∀ x, (univ.filter (G x)).card + (univ.filter fun y => G y x).card ≤ 3 * t x)
    (p : Scheme V) : ∃ g C, Terminal G p t g C := by
  obtain ⟨g,_,hg⟩ := exists_min_image univ (cost G p) univ_nonempty
  let C := univ.filter fun c => MinCost G p c ∧ Locked G p g c
  have mem (c) : c ∈ C ↔ MinCost G p c ∧ Locked G p g c := by simp [C]
  have h : Basin G p t g C := by
    refine ⟨⟨g,(mem g).2 ⟨fun d => hg d (mem_univ _),fun _ _ _ _ => rfl⟩⟩,
      fun c hc => (mem c).1 hc,?_⟩
    intro c hc x bad a _
    obtain ⟨low,lock⟩ := (mem c).1 hc
    obtain ⟨next,incoming⟩ := neutral hl (ht x) low bad
    refine (mem _).2 ⟨next a,?_⟩
    intro S pred y hy
    by_cases e : y = x
    · subst y
      obtain ⟨z,hz,hG,hmatch⟩ := pred x hy
      exact (incoming z hG (by rw [lock S pred _ hy,lock S pred _ hz,hmatch])).elim
    rw [put_else _ _ _ e,lock S pred y hy]
  let pool := univ.filter (Basin G p t g)
  have ne : pool.Nonempty := ⟨C,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨D,hD,hmin⟩ := exists_min_image pool card ne
  exact ⟨g,D,(mem_filter.mp hD).2,fun E he => hmin E (mem_filter.mpr ⟨mem_univ _,he⟩)⟩

lemma Terminal.invariant (h : Terminal G p t g C) (x : V) (P : Label → Prop)
    (ne : ∃ c ∈ C, P (c x))
    (step : ∀ c ∈ C, P (c x) → Bad G p t c x → ∀ a, a ≠ g x → P a) :
    ∀ c ∈ C, P (c x) := by
  let D := C.filter fun c => P (c x)
  have basin : Basin G p t g D := by
    refine ⟨?_, fun c hc => h.ok c (mem_filter.mp hc).1,?_⟩
    · obtain ⟨c,hc,hp⟩ := ne
      exact ⟨c,mem_filter.mpr ⟨hc,hp⟩⟩
    · intro c hc y bad a ha
      obtain ⟨hc,hp⟩ := mem_filter.mp hc
      refine mem_filter.mpr ⟨h.closed c hc y bad a ha,?_⟩
      by_cases e : x = y
      · subst y
        rw [put_here]
        exact step c hc hp bad a ha
      rw [put_else _ _ _ e]
      exact hp
  intro c hc
  by_contra hp
  exact (h.least D basin).not_gt (card_lt_card (filter_ssubset.mpr ⟨c,hc,hp⟩))

def Moves (G : V → V → Prop) (p : Scheme V) (t : V → ℕ) (C : Finset (Paint V)) (x : V) :=
  ∃ c ∈ C, Bad G p t c x

lemma Terminal.varies (h : Terminal G p t g C)
    {a b : Paint V} (ha : a ∈ C) (hb : b ∈ C) (ne : a x ≠ b x) : Moves G p t C x := by
  by_contra k
  exact ne ((h.invariant x (· = a x) ⟨a,ha,rfl⟩
    (fun c hc _ bad => (k ⟨c,hc,bad⟩).elim) b hb).symm)

lemma Terminal.avoids (h : Terminal G p t g C) (hx : Moves G p t C x) :
    ∀ c ∈ C, c x ≠ g x := by
  obtain ⟨c,hc,hbad⟩ := hx
  obtain ⟨a,ha⟩ : ∃ a : Label, a ≠ g x := exists_ne _
  apply h.invariant x (· ≠ g x) _ (fun _ _ _ _ _ h => h)
  exact ⟨put c x a,h.closed c hc x hbad a ha,by simpa using ha⟩

lemma Terminal.leaves (h : Terminal G p t g C) (hx : Moves G p t C x) (a : Label)
    (ha : a ≠ g x) : ∃ c ∈ C, c x = a ∧ Bad G p t c x := by
  obtain ⟨c,hc,bad⟩ := hx
  by_contra k
  have fixed := h.invariant x (· = a) ⟨put c x a,h.closed c hc x bad a ha,put_here _ _ _⟩
    (fun d hd e hd' => (k ⟨d,hd,e,hd'⟩).elim)
  obtain ⟨b,hb,hb'⟩ := spare (g x) a
  exact hb' (by simpa using fixed _ (h.closed c hc x bad b hb))

lemma common_arc (ht : (univ.filter (G x)).card < 2 * t x)
    {d : Paint V} (hc : Bad G p t c x) (hd : Bad G p t d x) :
    ∃ y, G x y ∧ c y = p x y (c x) ∧ d y = p x y (d x) := by
  by_contra k
  have hle : out G p c x (c x) + out G p d x (d x) ≤ (univ.filter (G x)).card := by
    unfold out
    rw [← sum_add_distrib,card_filter]
    apply sum_le_sum
    intro y _
    by_cases hG : G x y
    · by_cases e : c y = p x y (c x)
      · have nd : d y ≠ p x y (d x) := fun e' => k ⟨y,hG,e,e'⟩
        simp [arc,hG,e,nd]
      · by_cases e' : d y = p x y (d x) <;> simp [arc,hG,e,e']
    · simp [arc,hG]
  unfold Bad at hc hd
  omega

lemma Terminal.successor (h : Terminal G p t g C)
    (ht : (univ.filter (G x)).card < 2 * t x) (hx : Moves G p t C x) :
    ∃ y, Moves G p t C y ∧ G x y ∧ g y = p x y (g x) := by
  obtain ⟨a,ha⟩ : ∃ a : Label, a ≠ g x := exists_ne _
  obtain ⟨b,hb,hba⟩ := spare (g x) a
  obtain ⟨c,hc,ca,badc⟩ := h.leaves hx a ha
  obtain ⟨d,hd,db,badd⟩ := h.leaves hx b hb
  obtain ⟨y,edge,e,f⟩ := common_arc ht badc badd
  have ne : c y ≠ d y := by rw [e,f,ca,db]; exact (p x y).injective.ne hba.symm
  have hy := h.varies hc hd ne
  refine ⟨y,hy,edge,identify _ _ _ _ ne (h.avoids hy c hc) (h.avoids hy d hd) ?_ ?_⟩
  · rw [e,ca]
    exact (p x y).injective.ne ha
  · rw [f,db]
    exact (p x y).injective.ne hb

/-- A finite nonempty set with a successor at each point contains
a nonempty subset with a predecessor at each point. -/
lemma incoming_core {R : V → V → Prop} (S : Finset V) (hne : S.Nonempty)
    (h : ∀ x ∈ S, ∃ y ∈ S, R x y) :
    ∃ T : Finset V, T ⊆ S ∧ T.Nonempty ∧ ∀ y ∈ T, ∃ x ∈ T, R x y := by
  let good (T : Finset V) := T.Nonempty ∧ ∀ x ∈ T, ∃ y ∈ T, R x y
  have ne : (S.powerset.filter good).Nonempty :=
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hne,h⟩⟩
  obtain ⟨T,hT,least⟩ := exists_min_image _ card ne
  obtain ⟨sub,nt,next⟩ := mem_filter.mp hT
  refine ⟨T,mem_powerset.mp sub,nt,?_⟩
  intro y hy
  by_contra k
  have close (x) (hx : x ∈ T) : ∃ z ∈ T.erase y, R x z := by
    obtain ⟨z,hz,r⟩ := next x hx
    have e : z ≠ y := fun f => k ⟨x,hx,f ▸ r⟩
    exact ⟨z,mem_erase.mpr ⟨e,hz⟩,r⟩
  have small : good (T.erase y) := by
    obtain ⟨z,hz,_⟩ := close y hy
    exact ⟨⟨z,hz⟩,fun x hx => close x (mem_of_mem_erase hx)⟩
  exact (least (T.erase y) (mem_filter.mpr ⟨mem_powerset.mpr
    ((erase_subset _ _).trans (mem_powerset.mp sub)),small⟩)).not_gt
      (card_lt_card (erase_ssubset hy))

theorem avoids_threshold (G : V → V → Prop) (t : V → ℕ) (hl : ∀ x, ¬G x x)
    (ho : ∀ x, (univ.filter (G x)).card < 2 * t x)
    (ht : ∀ x, (univ.filter (G x)).card + (univ.filter fun y => G y x).card ≤ 3 * t x)
    (p : Scheme V) :
    ∃ c : Paint V, ∀ x, ((univ.filter (G x)).filter fun y => c y = p x y (c x)).card < t x := by
  obtain ⟨g,C,h⟩ := exists_terminal hl ht p
  obtain ⟨c,hc⟩ := h.nonempty
  refine ⟨c, fun x => ?_⟩
  rw [filter_filter,card_filter]
  change out G p c x (c x) < t x
  by_contra! hbad
  let S := univ.filter (Moves G p t C)
  have move (x) : x ∈ S ↔ Moves G p t C x := by simp [S]
  have ne : S.Nonempty := ⟨x,(move x).2 ⟨c,hc,hbad⟩⟩
  have hsucc (z) (hz : z ∈ S) : ∃ y ∈ S, G z y ∧ g y = p z y (g z) := by
    obtain ⟨y,hm,e⟩ := h.successor (ho z) ((move z).1 hz)
    exact ⟨y,(move y).2 hm,e⟩
  obtain ⟨T,sub,nt,pred⟩ := incoming_core S ne hsucc
  obtain ⟨z,hz⟩ := nt
  exact h.avoids ((move z).1 (sub hz)) c hc ((h.ok c hc).2 T pred z hz)

/-- In particular the majority bound holds at degrees up to four and at six. -/
theorem small_regular (G : V → V → Prop) (k : ℕ) (hk : k ≤ 4 ∨ k = 6)
    (hl : ∀ x, ¬G x x)
    (ho : ∀ x, (univ.filter (G x)).card = k)
    (hi : ∀ y, (univ.filter fun x => G x y).card = k)
    (p : Scheme V) :
    ∃ c : Paint V, ∀ x, 2 * ((univ.filter (G x)).filter fun y => c y = p x y (c x)).card ≤ k := by
  have h1 (x) : (univ.filter (G x)).card < 2 * (k/2+1) := by rw [ho]; omega
  have h2 (x) : (univ.filter (G x)).card + (univ.filter fun y => G y x).card ≤ 3 * (k/2+1) := by
    rw [ho,hi]
    omega
  obtain ⟨c,hc⟩ := avoids_threshold G (fun _ => k/2+1) hl h1 h2 p
  refine ⟨c,fun x => ?_⟩
  have h := hc x
  omega

theorem small_ordinary (G : V → V → Prop) (k : ℕ) (hk : k ≤ 4 ∨ k = 6)
    (hl : ∀ x, ¬G x x)
    (ho : ∀ x, (univ.filter (G x)).card = k)
    (hi : ∀ y, (univ.filter fun x => G x y).card = k) :
    ∃ c : V → Fin 3, ∀ x, 2 * ((univ.filter (G x)).filter fun y => c y = c x).card ≤
      (univ.filter (G x)).card := by
  obtain ⟨c,h⟩ := small_regular G k hk hl ho hi (fun _ _ => Equiv.refl _)
  refine ⟨c, fun x => ?_⟩
  exact (h x).trans_eq (ho x).symm

end
end RegularMajority.Incident

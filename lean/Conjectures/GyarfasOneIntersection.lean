import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Choose

/-!
# Gyárfás–Riasanovsky–Sherman-Bennett, Question 9

For every odd k ≥ 3 and s ≥ 2 the block construction from the written
proof gives a 2s-uniform hypergraph with weak chromatic number k+1 and
one-intersection chromatic number k. The block positions are the elements
of ℤ/kℤ and a point at infinity.
-/

namespace GyarfasOneIntersection

variable {V : Type} {k s n : ℕ}

/-- Each edge contains two vertices of different colors. -/
def Weak (H : Finset (Finset V)) (n : ℕ) : Prop :=
  ∃ c : V → Fin n, ∀ e ∈ H, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y

/-- Edges with exactly one common point receive different colors. -/
def One [DecidableEq V] (H : Finset (Finset V)) (n : ℕ) : Prop :=
  ∃ c : Finset V → Fin n, ∀ e ∈ H, ∀ f ∈ H, (e ∩ f).card = 1 → c e ≠ c f

private abbrev Pos (k : ℕ) := Option (ZMod k)
private abbrev Block (k s : ℕ) := Option (Fin (s-1) × ZMod k × Fin k)
private abbrev Vertex (k s : ℕ) := Block k s × Pos k

private def mate (a : ZMod k) : Pos k → Pos k
  | none => some a
  | some x => if x = a then none else some (a+a-x)

private lemma twice (odd : Odd k) : ∃ t : ZMod k, 2*t = 1 := by
  obtain ⟨m, hm⟩ := odd
  have z : ((2*m+1 : ℕ) : ZMod k) = 0 := by rw [← hm, ZMod.natCast_self]
  push_cast at z
  exact ⟨m+1, by linear_combination z⟩

private lemma half_eq (odd : Odd k) (a b : ZMod k) (h : a+a = b+b) : a = b := by
  obtain ⟨t, ht⟩ := twice odd
  calc
    a = t * (a+a) := by rw [← two_mul, ← mul_assoc, mul_comm t, ht, one_mul]
    _ = t * (b+b) := by rw [h]
    _ = b := by rw [← two_mul, ← mul_assoc, mul_comm t, ht, one_mul]

private lemma moves (odd : Odd k) (a : ZMod k) (x : Pos k) : mate a x ≠ x := by
  cases x with
  | none => simp [mate]
  | some x =>
    by_cases h : x = a
    · simp [mate,h]
    · simp only [mate, ite_eq_right h, ne_eq, Option.some.injEq]
      exact fun e => h (half_eq odd _ _ (sub_eq_iff_eq_add.mp e).symm)

private lemma invol (a : ZMod k) (x : Pos k) : mate a (mate a x) = x := by
  cases x with
  | none => simp [mate]
  | some x =>
    by_cases h : x = a
    · simp [mate,h]
    have ha : a+a-x ≠ a := fun e => h (add_left_cancel (sub_eq_iff_eq_add.mp e)).symm
    simp [mate,h,ha]

private lemma label (odd : Odd k) (x y : Pos k) (xy : x ≠ y) :
    ∃ a, mate a x = y := by
  rcases x with _|x <;> rcases y with _|y
  · exact (xy rfl).elim
  · exact ⟨y,rfl⟩
  · exact ⟨x,by simp [mate]⟩
  · obtain ⟨t, ht⟩ := twice odd
    let a := t*(x+y)
    have eq : a+a = x+y := by rw [← two_mul]; unfold a; rw [← mul_assoc,ht,one_mul]
    have ne : x ≠ a := by
      intro e
      rw [← e] at eq
      exact xy (congrArg some (add_left_cancel eq))
    exact ⟨a,by simp [mate, ne, eq]⟩


private def pair (a : ZMod k) (b : Block k s) (x : Pos k) : Finset (Vertex k s) :=
  {(b,x),(b,mate a x)}

private def bundle (a : ZMod k) (S : Finset (Block k s)) (p : Block k s → Pos k) :
    Finset (Vertex k s) := S.biUnion fun b => pair a b (p b)

private lemma mem_bundle (a : ZMod k) (S : Finset (Block k s)) (p : Block k s → Pos k)
    (b : Block k s) (x : Pos k) :
    (b,x) ∈ bundle a S p ↔ b ∈ S ∧ (x = p b ∨ x = mate a (p b)) := by
  simp [bundle,pair, ← and_or_left]

private lemma size_bundle (odd : Odd k) (a : ZMod k) (S : Finset (Block k s))
    (p : Block k s → Pos k) : (bundle a S p).card = 2*S.card := by
  unfold bundle
  rw [Finset.card_biUnion]
  · have size (b : Block k s) : (pair a b (p b)).card = 2 := by
      simp [pair, (moves odd a (p b)).symm]
    simp [size,mul_comm]
  · intro b _ c _ ne
    apply Finset.disjoint_left.mpr
    rintro ⟨u,v⟩ h₁ h₂
    simp [pair] at h₁ h₂
    grind

private noncomputable def family (k s : ℕ) [NeZero k] : Finset (Finset (Vertex k s)) := by
  classical
  exact Finset.univ.filter fun e =>
    ∃ (a : ZMod k) (S : Finset (Block k s)) (p : Block k s → Pos k),
      S.card = s ∧ e = bundle a S p

variable [NeZero k]

private lemma mem_family {e : Finset (Vertex k s)} :
    e ∈ family k s ↔ ∃ (a : ZMod k) (S : Finset (Block k s)) (p : Block k s → Pos k),
      S.card = s ∧ e = bundle a S p := by
  classical
  simp [family]

omit [NeZero k] in
private lemma closed (a : ZMod k) (S : Finset (Block k s)) (p : Block k s → Pos k)
    (b : Block k s) (x : Pos k) (h : (b,x) ∈ bundle a S p) :
    (b,mate a x) ∈ bundle a S p := by
  rw [mem_bundle] at h ⊢
  refine ⟨h.1, ?_⟩
  rcases h.2 with e|e
  · exact .inr (congrArg _ e)
  · exact .inl (by rw [e,invol])


private lemma upper_one (odd : Odd k) (s : ℕ) : One (family k s) k := by
  classical
  let en := Fintype.equivFinOfCardEq (ZMod.card k)
  have tag : ∀ e ∈ family k s, ∃ a : ZMod k,
      ∀ b x, (b,x) ∈ e → (b,mate a x) ∈ e := by
    intro e he
    obtain ⟨a,S,p,-,rfl⟩ := mem_family.mp he
    exact ⟨a, closed a S p⟩
  let c (e : Finset (Vertex k s)) := if h : e ∈ family k s then (tag e h).choose else 0
  have ok (e : Finset (Vertex k s)) (he : e ∈ family k s) :
      ∀ b x, (b,x) ∈ e → (b,mate (c e) x) ∈ e := by
    simpa [c,he] using (tag e he).choose_spec
  refine ⟨fun e => en (c e), ?_⟩
  intro e he f hf one h
  have t : c e = c f := en.injective h
  obtain ⟨⟨b,x⟩,bx⟩ := Finset.card_pos.mp (show 0 < (e ∩ f).card by omega)
  obtain ⟨be,bf⟩ := Finset.mem_inter.mp bx
  have other : (b,mate (c e) x) ∈ e ∩ f :=
    Finset.mem_inter.mpr ⟨ok e he _ _ be,by rw [t]; exact ok f hf _ _ bf⟩
  exact moves odd _ _ (congrArg Prod.snd (Finset.card_le_one.mp one.le _ other _ bx))

private lemma upper_weak (odd : Odd k) (hs : 2 ≤ s) : Weak (family k s) (k+1) := by
  have num : Fintype.card (Pos k) = k+1 := by simp [Pos,ZMod.card]
  let en := Fintype.equivFinOfCardEq num
  refine ⟨fun z => en z.2, ?_⟩
  intro e he
  obtain ⟨a,S,p,size,rfl⟩ := mem_family.mp he
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  refine ⟨(b,p b),(mem_bundle ..).mpr ⟨hb,.inl rfl⟩,
    (b,mate a (p b)),(mem_bundle ..).mpr ⟨hb,.inr rfl⟩,?_⟩
  exact fun h => moves odd _ _ (en.injective h).symm

private lemma lower_weak (odd : Odd k) (hs : 2 ≤ s) (w : Weak (family k s) n) :
    k+1 ≤ n := by
  classical
  by_contra! lt
  obtain ⟨c, hc⟩ := w
  have collide (b : Block k s) : ∃ a : ZMod k, ∃ x : Pos k, c (b,x) = c (b,mate a x) := by
    have small : Fintype.card (Fin n) < Fintype.card (Pos k) := by
      simpa [Pos,ZMod.card] using lt
    obtain ⟨x,y,xy,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun x => c (b,x)) small
    obtain ⟨a, rfl⟩ := label odd x y xy
    exact ⟨a,x,eq⟩
  choose a p hp using collide
  let f (b : Block k s) := (a b,c (b,p b))
  have more : (Finset.univ : Finset (ZMod k × Fin n)).card * (s-1) <
      (Finset.univ : Finset (Block k s)).card := by
    simp only [Finset.card_univ, Block, Fintype.card_option, Fintype.card_prod,
      Fintype.card_fin, ZMod.card]
    rw [mul_comm (k*n)]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
  obtain ⟨⟨d,t⟩, -, big⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := f) (fun b _ => Finset.mem_univ _) more
  obtain ⟨S, sub, sz⟩ := Finset.exists_subset_card_eq (n := s)
    (s := Finset.univ.filter fun b => f b = (d,t)) (by omega)
  have mono : ∀ z ∈ bundle d S p, c z = t := by
    rintro ⟨b,x⟩ hx
    obtain ⟨hb, alt⟩ := (mem_bundle ..).mp hx
    have eq : (a b,c (b,p b)) = (d,t) := (Finset.mem_filter.mp (sub hb)).2
    obtain ⟨ad,ct⟩ := Prod.mk.inj eq
    rcases alt with rfl|rfl
    · exact ct
    · rw [← ad, ← hp, ct]
  obtain ⟨x,hx,y,hy,ne⟩ := hc _ (mem_family.mpr ⟨d,S,p,sz,rfl⟩)
  exact ne ((mono x hx).trans (mono y hy).symm)


/-- Use the common block and a private set of s−1 blocks for each label. -/
private def blocks (a : ZMod k) (s : ℕ) : Finset (Block k s) :=
  insert none (Finset.univ.image fun i : Fin (s-1) => some (i,a,0))

private lemma block_size (hs : 2 ≤ s) (a : ZMod k) : (blocks a s).card = s := by
  have inj : Function.Injective (fun i : Fin (s-1) => some (i,a,(0 : Fin k))) := by
    intro i j h
    simpa using h
  unfold blocks
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ inj,
    Finset.card_univ, Fintype.card_fin]
  omega

private def petal (a : ZMod k) (s : ℕ) : Finset (Vertex k s) :=
  bundle a (blocks a s) (fun _ => none)

private lemma intersection (a b : ZMod k) (s : ℕ) (ne : a ≠ b) :
    petal a s ∩ petal b s = {(none,none)} := by
  ext ⟨u,x⟩
  cases u with
  | none =>
    simp only [petal, Finset.mem_inter, mem_bundle, mate, Finset.mem_singleton, Prod.mk.injEq]
    have am : none ∈ blocks a s := Finset.mem_insert_self _ _
    have bm : none ∈ blocks b s := Finset.mem_insert_self _ _
    simp [am,bm]
    grind
  | some u =>
    simp only [petal, Finset.mem_inter, mem_bundle, Finset.mem_singleton, Prod.mk.injEq]
    have no : some u ∈ blocks a s → some u ∈ blocks b s → False := by
      simp only [blocks, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_image,
        Option.some.injEq]
      rintro ⟨i,-,rfl⟩ ⟨j,-,e⟩
      exact ne (Prod.mk.inj (Prod.mk.inj e).2).1.symm
    grind

private lemma lower_one (hs : 2 ≤ s) (w : One (family k s) n) : k ≤ n := by
  obtain ⟨c,hc⟩ := w
  have good (a : ZMod k) : petal a s ∈ family k s :=
    mem_family.mpr ⟨a,blocks a s,fun _ => none,block_size hs a,rfl⟩
  have inj : Function.Injective (fun a : ZMod k => c (petal a s)) := by
    intro a b eq
    by_contra ne
    exact hc _ (good a) _ (good b) (by rw [intersection a b s ne, Finset.card_singleton]) eq
  simpa only [ZMod.card,Fintype.card_fin] using Fintype.card_le_of_injective _ inj

/-- The chromatic numbers are exactly k+1 and k, respectively. -/
theorem sharp_gap (k s : ℕ) (hk : 3 ≤ k) (odd : Odd k) (hs : 2 ≤ s) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : Finset (Finset V)),
      Fintype.card V = ((s-1)*k^2+1)*(k+1) ∧
      (∀ e ∈ H, e.card = 2*s) ∧
      Weak H (k+1) ∧ (∀ n, Weak H n → k+1 ≤ n) ∧
      One H k ∧ ∀ n, One H n → k ≤ n := by
  have : NeZero k := ⟨by omega⟩
  refine ⟨Vertex k s, inferInstance, inferInstance, family k s, ?_, ?_,
    upper_weak odd hs, fun _ => lower_weak odd hs, upper_one odd s, fun _ => lower_one hs⟩
  · simp [Vertex,Block,Pos,ZMod.card,pow_two]
  · intro e he
    obtain ⟨a,S,p,size,rfl⟩ := mem_family.mp he
    rw [size_bundle odd, size]

end GyarfasOneIntersection

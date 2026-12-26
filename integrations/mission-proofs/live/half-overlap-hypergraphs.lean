import Definitions.Def_Prove2MeHalfOverlap
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators Classical

/-! Initial ordinals for the regular-successor square-bracket theorem. -/

namespace SquareBracket
open Cardinal Set
open scoped Classical
noncomputable section

variable {K I : Type} [LinearOrder K]
  [LinearOrder I]

/-- I has regular infinite size and K is its successor. -/
structure Frame (I K : Type) [LinearOrder I] [LinearOrder K] where
  inf : ℵ₀ ≤ #I
  suc : #K = Order.succ #I
  left : ∀ i : I, #(Iic i) < #I
  right : ∀ x : K, #(Iic x) ≤ #I
  boundI : ∀ s : Set I, #s < #I → ∃ i, ∀ j ∈ s, j < i
  boundK : ∀ s : Set K, #s ≤ #I → ∃ i, ∀ j ∈ s, j < i

theorem bound_of_cof {X : Type} [LinearOrder X] {s : Set X} (h : #s < Order.cof X) :
    ∃ i, ∀ j ∈ s, j < i := by
  by_contra! he
  exact h.not_ge (Order.cof_le fun i => he i)

theorem initial (κ : Cardinal.{0}) (h : κ.IsRegular) :
    Frame κ.ord.ToType (Order.succ κ).ord.ToType := by
  have h' := isRegular_succ h.aleph0_le
  refine ⟨by rw [mk_ord_toType];exact h.aleph0_le, by simp,?_,?_,?_,?_⟩
  · intro i
    exact mk_Iic_lt i (by simp) (by simpa using h.aleph0_le)
  · intro x
    have hh := mk_Iic_lt x (by simp) (by simpa using h'.aleph0_le)
    rw [mk_ord_toType] at hh ⊢
    exact Order.lt_succ_iff.mp hh
  · intro s hs
    exact bound_of_cof (by simpa only [Ordinal.cof_toType,h.cof_ord,mk_ord_toType] using hs)
  · intro s hs
    apply bound_of_cof
    rw [Ordinal.cof_toType,h'.cof_ord]
    exact Order.lt_succ_iff.mpr (by simpa using hs)

namespace Frame
variable (d : Frame I K)
include d

theorem more (x : K) : ∃ y, x < y := by
  obtain ⟨y,h⟩ := d.boundK _ (d.right x)
  exact ⟨y,h _ le_rfl⟩

theorem moreI (x : I) : ∃ y, x < y := by
  obtain ⟨y,h⟩ := d.boundI _ (d.left x)
  exact ⟨y,h _ le_rfl⟩

theorem dominate {X : Type} (h : #X ≤ #I) (f : X → K) : ∃ y, ∀ i, f i < y := by
  obtain ⟨y,hy⟩ := d.boundK (range f) (mk_range_le.trans h)
  exact ⟨y,fun i => hy _ (mem_range_self _)⟩

section
variable [OrderBot I]

theorem enumExists : ∃ e : K → K → I, ∀ b, Set.InjOn (e b) (Iic b) := by
  have h : ∀ b : K, Nonempty (Iic b ↪ I) := fun b => (le_def _ _).mp (d.right b)
  let g (b : K) := Classical.choice (h b)
  refine ⟨fun b x => if h : x ≤ b then g b ⟨x,h⟩ else ⊥,?_⟩
  intro b x hx y hy he
  simp only [dif_pos (show x ≤ b from hx),dif_pos (show y ≤ b from hy)] at he
  exact congrArg Subtype.val ((g b).injective he)

def code := d.enumExists.choose
theorem inj (b : K) : Set.InjOn (d.code b) (Iic b) := d.enumExists.choose_spec b

end

theorem unbounded {A : Set K} (hA : #A = #K) (x : K) : ∃ y ∈ A, x < y := by
  by_contra! h
  have h' := (mk_le_mk_of_subset (show A ⊆ Iic x from fun y hy => h y hy)).trans (d.right x)
  rw [hA,d.suc] at h'
  exact (Order.lt_succ _).not_ge h'

end Frame

end
end SquareBracket


/-! Closure points of cofinality the smaller cardinal, with explicit bounds. -/

namespace SquareBracket
open Cardinal Set
open scoped Classical
noncomputable section

variable {K I : Type} [LinearOrder K]
  [LinearOrder I]

def Tall (I : Type) (δ : K) : Prop :=
  ∀ s : Set K, #s < #I → (∀ x ∈ s, x < δ) → ∃ g < δ, ∀ x ∈ s, x < g

def ClosedAt (f : K → K) (δ : K) : Prop := ∀ x < δ, f x < δ

variable (d : Frame I K)

lemma Tall.start {δ : K} (hδ : Tall I δ) (d : Frame I K) : ∃ x, x < δ := by
  obtain ⟨x,hx,_⟩ := hδ ∅ (by simpa using aleph0_pos.trans_le d.inf) (by simp)
  exact ⟨x,hx⟩

lemma Tall.raise {δ : K} (hδ : Tall I δ) (d : Frame I K) {x : K} (hx : x < δ) :
    ∃ y < δ, x < y := by
  obtain ⟨y,hy,hh⟩ := hδ {x} (by simpa using one_lt_aleph0.trans_le d.inf) (by simpa using hx)
  exact ⟨y,hy,hh x rfl⟩

namespace Frame

def cap {X : Type} (h : #X ≤ #I) (f : X → K) : K := (d.dominate h f).choose

theorem lt_cap {X : Type} (h : #X ≤ #I) (f : X → K) (i : X) : f i < d.cap h f :=
  (d.dominate h f).choose_spec i

def jumpBound (f : K → K) (z : K) :=
  max z (d.cap (d.right z) fun x => f x.val)

include d in
theorem lower (i : I) : #(Iio i) ≤ #I :=
  (mk_le_mk_of_subset Iio_subset_Iic_self).trans (d.left i).le

variable [WellFoundedLT I]
def tower (f : K → K) : I → K :=
  wellFounded_lt.fix fun i w =>
    d.cap (d.lower i) (fun x : Iio i => d.jumpBound f (w x.val x.property))

theorem below_tower (f : K → K) {i j : I} (h : i < j) :
    d.jumpBound f (d.tower f i) < d.tower f j := by
  conv_rhs => unfold tower;rw [WellFounded.fix_eq]
  exact d.lt_cap (d.lower j) (fun x : Iio j => d.jumpBound f (d.tower f x.val)) ⟨i,h⟩

variable [WellFoundedLT K]
include d

theorem exists_closed (f : K → K) : ∃ δ, Tall I δ ∧ ClosedAt f δ := by
  let w := d.tower f
  obtain ⟨δ,hδ,hmin⟩ := wellFounded_lt.has_min {y | ∀ i, w i < y}
    ⟨d.cap le_rfl w,d.lt_cap le_rfl w⟩
  change ∀ i, w i < δ at hδ
  have hi : ∀ x < δ, ∃ i, x ≤ w i := by
    intro x hx
    by_contra! he
    exact hmin x he hx
  refine ⟨δ,?_,?_⟩
  · intro s hs h
    choose g hg using fun x : s => hi x.val (h _ x.property)
    obtain ⟨j,hj⟩ := d.boundI (range g) (mk_range_le.trans_lt hs)
    refine ⟨w j,hδ j,fun x hx => ?_⟩
    let y : s := ⟨x,hx⟩
    exact (hg y).trans_lt ((le_max_left _ _).trans_lt
      (d.below_tower f (hj _ (mem_range_self y))))
  · intro x hx
    obtain ⟨i,hx'⟩ := hi x hx
    obtain ⟨j,hj⟩ := d.moreI i
    have hu : f x < d.jumpBound f (w i) := (d.lt_cap (d.right (w i))
      (fun z => f z.val) ⟨x,hx'⟩).trans_le (le_max_right _ _)
    exact hu.trans ((d.below_tower f hj).trans (hδ j))

end Frame

end
end SquareBracket


/-! Ulam matrix argument for disjoint sets meeting every prescribed closure. -/

namespace SquareBracket
open Cardinal Set
open scoped Classical
noncomputable section

variable {K I : Type} [LinearOrder K]
  [LinearOrder I]

def Often (I : Type) (S : Set K) : Prop :=
  ∀ f : K → K, ∃ δ ∈ S, Tall I δ ∧ ClosedAt f δ

namespace Frame
variable (d : Frame I K)
include d

theorem big_fiber {X : Type} (h : #X ≤ #I) (f : K → X) :
    ∃ i, #({x | f x = i} : Set K) = #K := by
  by_contra! he
  have hs : ∀ i, #({x | f x = i} : Set K) ≤ #I := by
    intro i
    have hc := lt_of_le_of_ne (mk_set_le _) (he i)
    rw [d.suc] at hc
    exact Order.lt_succ_iff.mp hc
  choose b hb using fun i => d.boundK _ (hs i)
  obtain ⟨y,hy⟩ := d.dominate h b
  exact (hy (f y)).not_ge (hb (f y) y rfl).le

variable [WellFoundedLT I] [WellFoundedLT K] [OrderBot I]

lemma col (z : K) : ∃ i, Often I {δ | z < δ ∧ d.code δ z = i} := by
  by_contra! h
  have h' : ∀ i, ∃ f : K → K, ∀ δ, z < δ → d.code δ z = i → Tall I δ → ¬ ClosedAt f δ := by
    intro i
    by_contra! h'
    exact h i fun f => by
      obtain ⟨δ,hz,hi,ht,hc⟩ := h' f
      exact ⟨δ,⟨hz,hi⟩,ht,hc⟩
  choose f hf using h'
  let g (x : K) := max z (d.cap le_rfl (fun i => f i x))
  obtain ⟨δ,hδ,hg⟩ := d.exists_closed g
  obtain ⟨x,hx⟩ := hδ.start d
  have hz : z < δ := (le_max_left _ _).trans_lt (hg x hx)
  exact hf _ δ hz rfl hδ fun y hy => (d.lt_cap le_rfl (fun i => f i y) _).trans
    ((le_max_right _ _).trans_lt (hg y hy))

variable [OrderBot K]

theorem partition : ∃ p : K → K, ∀ z, Often I {δ | p δ = z} := by
  choose c hc using d.col
  obtain ⟨i,hi⟩ := d.big_fiber le_rfl c
  obtain ⟨e⟩ := (le_def _ _).mp hi.ge
  let v (z : K) := (e z).val
  have inj : Function.Injective v := fun _ _ h => e.injective (Subtype.ext h)
  let P (x z : K) := v z < x ∧ d.code x (v z) = i
  let p (x : K) := if h : ∃ z, P x z then h.choose else ⊥
  refine ⟨p,fun z f => ?_⟩
  obtain ⟨x,⟨hx,hh⟩,ht,hf⟩ := hc (v z) f
  have h : P x z := ⟨hx,hh.trans (e z).property⟩
  have hp : P x (p x) := by
    have he : ∃ z, P x z := ⟨z,h⟩
    simp only [p,dif_pos he]
    exact he.choose_spec
  exact ⟨x,inj (d.inj x hp.1.le hx.le (hp.2.trans h.2.symm)),ht,hf⟩

end Frame

end
end SquareBracket


/-! Reflection for predicates with two ordinal bounds and finitely many parameters. -/

namespace SquareBracket
open Cardinal Set
open scoped Classical
noncomputable section

variable {K I : Type} [LinearOrder K]
  [LinearOrder I]

def Mirrors (δ : K) (S : Set K) : Prop :=
  ∀ z ∈ S, δ ≤ z → (∃ x ∈ S, x < δ) ∧ (∀ y, ∃ x ∈ S, y < x)

abbrev Test (I K : Type) := K → K → List K → List I → List I → I → ℕ → Set K

def Reflects (F : Test I K) (δ : K) : Prop :=
  ∀ x < δ, ∀ g ≤ x, ∀ L : List K, (∀ a ∈ L, a ≤ x) →
    ∀ u v i n, Mirrors δ (F x g L u v i n)

namespace Frame
variable (d : Frame I K)

lemma some_bound [OrderBot K] (S : Set K) : ∃ b : K, ∀ δ, b < δ → Mirrors δ S := by
  by_cases h : S.Nonempty
  · obtain ⟨s,hs⟩ := h
    by_cases hu : ∀ y, ∃ x ∈ S, y < x
    · exact ⟨s,fun _ h _ _ _ => ⟨⟨s,hs,h⟩,hu⟩⟩
    push Not at hu
    obtain ⟨y,hy⟩ := hu
    exact ⟨y,fun _ h x hx h' => (h.not_ge (h'.trans (hy x hx))).elim⟩
  · exact ⟨⊥,fun _ _ x hx _ => (h ⟨x,hx⟩).elim⟩

abbrev Params (I : Type) := I × List I × List I × List I × I × ℕ

include d in
lemma param_small : #(Params I) ≤ #I := by
  have : Infinite I := aleph0_le_mk_iff.mp d.inf
  simp only [Params,mk_prod,lift_id,mk_list_eq_mk,mk_nat]
  repeat' first | exact le_rfl | exact d.inf | apply mul_le_of_le d.inf

variable [OrderBot I] [OrderBot K]

def decode (x : K) (p : I) : K :=
  if h : ∃ y ≤ x, d.code x y = p then h.choose else ⊥

lemma decode_code {x y : K} (h : y ≤ x) : d.decode x (d.code x y) = y := by
  have he : ∃ z ≤ x, d.code x z = d.code x y := ⟨y,h,rfl⟩
  rw [decode,dif_pos he]
  exact d.inj x he.choose_spec.1 h he.choose_spec.2

include d in
lemma reflector (F : Test I K) : ∃ f : K → K, ∀ δ, ClosedAt f δ → Reflects F δ := by
  choose b hb using (some_bound (K := K))
  let eval (x : K) (p : Params I) := b (F x (d.decode x p.1)
    (p.2.1.map (d.decode x)) p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
  refine ⟨fun x => d.cap d.param_small (eval x),?_⟩
  intro δ hc x hx g hg L hL u v i n
  apply hb
  have hi := (d.lt_cap d.param_small (eval x) (d.code x g,
    L.map (d.code x),u,v,i,n)).trans (hc x hx)
  have he : (L.map (d.code x)).map (d.decode x) = L := by
    rw [List.map_map]
    exact (List.map_congr_left (g := id) (l := L)
      (fun a ha => d.decode_code (hL a ha))).trans (List.map_id _)
  simpa only [eval,d.decode_code hg,he] using hi

variable [WellFoundedLT K] [WellFoundedLT I]
include d in
lemma many_closed (F : Test I K) :
    ∃ f : K → K, ∀ δ, ClosedAt f δ →
      ∀ x < δ, ∃ y < δ, x < y ∧ Tall I y ∧ Reflects F y := by
  obtain ⟨f,hf⟩ := d.reflector F
  have h : ∀ x : K, ∃ y, x < y ∧ Tall I y ∧ Reflects F y := by
    intro x
    obtain ⟨δ,ht,hc⟩ := d.exists_closed (fun z => max x (f z))
    obtain ⟨z,hz⟩ := ht.start d
    exact ⟨δ,(le_max_left _ _).trans_lt (hc _ hz),ht,
      hf _ (fun _ hh => (le_max_right _ _).trans_lt (hc _ hh))⟩
  choose g hg using h
  exact ⟨g,fun _ hc x hx => ⟨g x,hc x hx,hg x⟩⟩

end Frame

end
end SquareBracket


/-! Minimal steps chosen by local enumeration. Initial pieces of the enumeration have small size. -/

namespace SquareBracket
open Cardinal Set
open scoped Classical
noncomputable section

variable {K I : Type} [LinearOrder K]
  [LinearOrder I]

namespace Frame
variable [OrderBot I] (d : Frame I K)

def small (b : K) (t : I) : Set K := {x | x < b ∧ d.code b x ≤ t}

lemma small_card (b : K) (t : I) : #(d.small b t) < #I := by
  let f : d.small b t → Iic t := fun x => ⟨d.code b x.val,x.property.2⟩
  exact (mk_le_of_injective (f := f) (fun x y he =>
    Subtype.ext (d.inj b x.property.1.le y.property.1.le
      (congrArg Subtype.val he)))).trans_lt (d.left t)

variable [WellFoundedLT I]

lemma stepExists (a b : K) (h : a < b) :
    ∃ x, a ≤ x ∧ x < b ∧ ∀ y, a ≤ y → y < b → d.code b x ≤ d.code b y := by
  obtain ⟨x,hx,hm⟩ := (InvImage.wf (d.code b) wellFounded_lt).has_min
    (Ico a b) ⟨a,mem_Ico.mpr ⟨le_rfl,h⟩⟩
  exact ⟨x,hx.1,hx.2,fun y hy hb => le_of_not_gt (hm y (mem_Ico.mpr ⟨hy,hb⟩))⟩

def step (a b : K) := if h : a < b then (d.stepExists a b h).choose else a
def idx (a b : K) := d.code b (d.step a b)

lemma spec {a b : K} (h : a < b) :
    a ≤ d.step a b ∧ d.step a b < b ∧ ∀ y, a ≤ y → y < b → d.idx a b ≤ d.code b y := by
  simp only [step,idx,dif_pos h]
  exact (d.stepExists a b h).choose_spec

def early (a b : K) : Set K := {x | x < b ∧ d.code b x < d.idx a b}

lemma early_lt {a b x : K} (hab : a < b) (hx : x ∈ d.early a b) : x < a :=
  lt_of_not_ge fun ha => hx.2.not_ge ((d.spec hab).2.2 _ ha hx.1)

variable [WellFoundedLT K]

lemma minExists {X : Type} [LinearOrder X] [WellFoundedLT X] (s : Set X)
    (h : ∃ z, ∀ x ∈ s, x ≤ z) : ∃ w, (∀ x ∈ s, x ≤ w) ∧ ∀ z, (∀ x ∈ s, x ≤ z) → w ≤ z := by
  obtain ⟨w,hw,hm⟩ := wellFounded_lt.has_min {z | ∀ x ∈ s, x ≤ z} h
  exact ⟨w,hw,fun z hz => le_of_not_gt (hm z hz)⟩

def low (a b : K) : K := (minExists (d.early a b)
  ⟨b,fun _ h => h.1.le⟩).choose

lemma le_low {x a b : K} (hx : x ∈ d.early a b) : x ≤ d.low a b :=
  (minExists (d.early a b) ⟨b,fun _ h => h.1.le⟩).choose_spec.1 _ hx

lemma low_le {a b z : K} (h : ∀ x ∈ d.early a b, x ≤ z) : d.low a b ≤ z :=
  (minExists (d.early a b) ⟨b,fun _ h => h.1.le⟩).choose_spec.2 _ h

lemma low_lt {δ b : K} (ht : Tall I δ) (h : δ < b) : d.low δ b < δ := by
  have hc : #(d.early δ b) < #I := (mk_le_mk_of_subset
    (show d.early δ b ⊆ d.small b (d.idx δ b) from fun _ hx => ⟨hx.1,hx.2.le⟩)).trans_lt
    (d.small_card _ _)
  obtain ⟨g,hg,hh⟩ := ht _ hc fun _ hx => d.early_lt h hx
  exact (d.low_le (fun _ hx => (hh _ hx).le)).trans_lt hg

lemma step_eq {a δ b : K} (ha : a < δ) (hb : δ < b) (hl : d.low δ b < a) :
    d.step a b = d.step δ b ∧ d.low a b = d.low δ b := by
  obtain ⟨h₁,h₂,h₃⟩ := d.spec hb
  obtain ⟨_,h₄,h₅⟩ := d.spec (ha.trans hb)
  have hi : d.idx a b = d.idx δ b := le_antisymm (h₅ _ (ha.le.trans h₁) h₂)
    (le_of_not_gt fun h => hl.not_ge
      ((d.spec (ha.trans hb)).1.trans (d.le_low ⟨h₄,h⟩)))
  have he : d.early a b = d.early δ b := by unfold early;rw [hi]
  exact ⟨d.inj b h₄.le h₂.le hi,
    le_antisymm (d.low_le fun _ hx => d.le_low (he ▸ hx))
      (d.low_le fun _ hx => d.le_low (he.symm ▸ hx))⟩

omit [WellFoundedLT K] in
lemma approach {δ : K} (ht : Tall I δ) (t : I) :
    ∃ g < δ, ∀ a, g ≤ a → a < δ → t < d.idx a δ := by
  obtain ⟨g,hg,he⟩ := ht _ (d.small_card δ t) fun _ h => h.1
  exact ⟨g,hg,fun _ ha ha' => lt_of_not_ge fun h =>
    (ha.trans (d.spec ha').1).not_gt (he _ ⟨(d.spec ha').2.1,h⟩)⟩

lemma above {δ g : K} (ht : Tall I δ) (hg : g < δ) :
    ∃ y < δ, ∀ a, y < a → a < δ → g ≤ d.low a δ := by
  obtain ⟨y,hy,he⟩ := d.approach ht (d.code δ g)
  exact ⟨y,hy,fun a ha ha' => d.le_low ⟨hg,he a ha.le ha'⟩⟩

end Frame

end
end SquareBracket


/-! Upper and lower traces. Local coherence near points of large cofinality suffices. -/

namespace SquareBracket
open Cardinal Set
open scoped Classical
noncomputable section

variable {K I : Type} [LinearOrder K]
  [LinearOrder I]

namespace Frame
variable [OrderBot I] [WellFoundedLT I] [WellFoundedLT K] (d : Frame I K)

def data (a : K) : K → List K × List K × I :=
  wellFounded_lt.fix fun b f =>
    if h : a < b then
      let r := f (d.step a b) (d.spec h).2.1
      (b :: r.1, d.low a b :: r.2.1.map (max (d.low a b)),max (d.idx a b) r.2.2)
    else ([],[],⊥)

def tr (a b : K) := (d.data a b).1
def lows (a b : K) := (d.data a b).2.1
def rank (b a : K) := (d.data a b).2.2

lemma formulas {a b : K} (h : a < b) :
    d.tr a b = b :: d.tr a (d.step a b) ∧
    d.lows a b = d.low a b :: (d.lows a (d.step a b)).map (max (d.low a b)) ∧
    d.rank b a = max (d.idx a b) (d.rank (d.step a b) a) := by
  have hd : d.data a b = (b :: d.tr a (d.step a b),
      d.low a b :: (d.lows a (d.step a b)).map (max (d.low a b)),
      max (d.idx a b) (d.rank (d.step a b) a)) := by
    conv_lhs => unfold data; rw [WellFounded.fix_eq,dif_pos h]
    rfl
  exact ⟨congrArg Prod.fst hd,congrArg (fun z => z.2.1) hd,congrArg (fun z => z.2.2) hd⟩

lemma zero (a : K) : d.tr a a = [] ∧ d.lows a a = [] := by
  have he : d.data a a = ([],[],⊥) := by
    conv_lhs => unfold data; rw [WellFounded.fix_eq,dif_neg (lt_irrefl a)]
  exact ⟨congrArg Prod.fst he,congrArg (fun z => z.2.1) he⟩

lemma nonempty {a b : K} (h : a < b) : d.lows a b ≠ [] := by
  rw [(d.formulas h).2.1]
  exact List.cons_ne_nil _ _

lemma above_low {a b : K} (h : a < b) : ∀ x ∈ d.lows a b, d.low a b ≤ x := by
  rw [(d.formulas h).2.1]
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hh
  · exact le_rfl
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hh
  exact le_max_left _ _

lemma lows_lt {δ b : K} (ht : Tall I δ) (hb : δ ≤ b) : ∀ x ∈ d.lows δ b, x < δ := by
  induction b using WellFounded.induction (wellFounded_lt : WellFounded ((· < ·) : K → K → Prop)) with
  | h b ih =>
    rcases hb.eq_or_lt with rfl|hb
    · simp [(d.zero _).2]
    rw [(d.formulas hb).2.1]
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hh
    · exact d.low_lt ht hb
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hh
    exact max_lt (d.low_lt ht hb) (ih _ (d.spec hb).2.1 (d.spec hb).1 y hy)

lemma split {a δ b : K} (ha : a < δ) (hb : δ ≤ b)
    (hl : ∀ x ∈ d.lows δ b, x < a ∧ x < d.low a δ) :
    d.tr a b = d.tr δ b ++ d.tr a δ ∧ d.lows a b = d.lows δ b ++ d.lows a δ := by
  induction b using WellFounded.induction (wellFounded_lt : WellFounded ((· < ·) : K → K → Prop)) with
  | h b ih =>
    rcases hb.eq_or_lt with rfl|hb
    · simp [(d.zero _).1,(d.zero _).2]
    rw [(d.formulas hb).2.1] at hl
    have he := hl _ List.mem_cons_self
    obtain ⟨hs,hlow⟩ := d.step_eq ha hb he.1
    have hsm : ∀ x ∈ d.lows δ (d.step δ b), x < a ∧ x < d.low a δ := by
      intro x hx
      obtain ⟨h₁,h₂⟩ := hl (max (d.low δ b) x) (List.mem_cons_of_mem _ (List.mem_map_of_mem hx))
      exact ⟨(le_max_right _ _).trans_lt h₁,(le_max_right _ _).trans_lt h₂⟩
    obtain ⟨htr,hl'⟩ := ih _ (d.spec hb).2.1 (d.spec hb).1 hsm
    have m : (d.lows a δ).map (max (d.low δ b)) = d.lows a δ := by
      apply List.map_congr_left (g := id) (l := d.lows a δ) (fun x hx =>
        max_eq_right (he.2.le.trans (d.above_low ha x hx))) |>.trans
      exact List.map_id _
    rw [(d.formulas (ha.trans hb)).1,(d.formulas (ha.trans hb)).2.1,
      (d.formulas hb).1,(d.formulas hb).2.1,hs,hlow,htr,hl',List.map_append,m]
    exact ⟨rfl,rfl⟩

lemma high {δ : K} (ht : Tall I δ) (t : I) :
    ∃ g < δ, ∀ x, g ≤ x → x < δ → t < d.rank δ x := by
  obtain ⟨g,hg,he⟩ := d.approach ht t
  refine ⟨g,hg,fun x hx hx' => ?_⟩
  rw [(d.formulas hx').2.2]
  exact (he x hx hx').trans_le (le_max_left _ _)

lemma coincide {δ b : K} (ht : Tall I δ) (hb : δ ≤ b) :
    ∃ g < δ, ∀ x, g < x → x < δ → d.rank b x = d.rank δ x := by
  induction b using WellFounded.induction (wellFounded_lt : WellFounded ((· < ·) : K → K → Prop)) with
  | h b ih =>
    rcases hb.eq_or_lt with rfl|hb
    · obtain ⟨g,hg⟩ := ht.start d
      exact ⟨g,hg,fun _ _ _ => rfl⟩
    obtain ⟨g,hg,he⟩ := ih _ (d.spec hb).2.1 (d.spec hb).1
    obtain ⟨u,hu,h'⟩ := d.high ht (d.idx δ b)
    refine ⟨max g (max u (d.low δ b)),max_lt hg (max_lt hu (d.low_lt ht hb)),?_⟩
    intro x hx hδ
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hx
    obtain ⟨hx',hl⟩ := max_lt_iff.mp h₂
    have e := (d.step_eq hδ hb hl).1
    have e' : d.idx x b = d.idx δ b := congrArg (d.code b) e
    rw [(d.formulas (hδ.trans hb)).2.2,e,e',he x h₁ hδ,max_eq_right (h' _ hx'.le hδ).le]

end Frame

end
end SquareBracket


/-! A closure point with the three reflection properties used in the oscillation argument. -/

namespace SquareBracket
open Cardinal Set
open scoped Classical
noncomputable section

variable {K I : Type} [LinearOrder K]
  [LinearOrder I]

lemma listBound {x₀ : K} {L : List K} (h : ∀ x ∈ L, x < x₀)
    {z : K} (hz : z < x₀) : ∃ y < x₀, z ≤ y ∧ ∀ x ∈ L, x ≤ y := by
  induction L with
  | nil => exact ⟨z,hz,le_rfl,by simp⟩
  | cons a L ih =>
    obtain ⟨y,hy,hz',hL⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨max y a,max_lt hy (h _ List.mem_cons_self),hz'.trans (le_max_left _ _),?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with h'|h'
    · exact h'.trans_le (le_max_right _ _)
    · exact (hL x h').trans (le_max_left _ _)

lemma listWeak [OrderBot K] (L : List K) : ∃ y, ∀ x ∈ L, x ≤ y := by
  induction L with
  | nil => exact ⟨⊥,by simp⟩
  | cons a L ih =>
    obtain ⟨y,h⟩ := ih
    exact ⟨max a y,by simp; exact fun x hx => Or.inr (h x hx)⟩

section
omit [LinearOrder K]
lemma val_eq {α : Type} {u v : K → α} {L : List K} (h : L.map u = L.map v) :
    ∀ x ∈ L, u x = v x := List.map_inj_left.mp h

def Target (S : Set K) (l : ℕ) (L : List K) : Prop :=
  ∃ u v z, L = u ++ z :: v ∧ u.length = l ∧ z ∈ S

lemma Target.append {S : Set K} {l : ℕ} {L : List K} (h : Target S l L) (R : List K) :
    Target S l (L ++ R) := by
  obtain ⟨u,v,z,rfl,e,hz⟩ := h
  exact ⟨u,v++R,z,by simp,e,hz⟩

lemma Target.endpt {S : Set K} {l : ℕ} {L : List K} {x : K} (h : Target S l (L ++ [x]))
    (R : List K) : Target S l (L ++ x :: R) := by
  simpa using h.append R

end

namespace Frame
variable [OrderBot I] [WellFoundedLT I] [WellFoundedLT K] (d : Frame I K)

def vals (a : K) (L : List K) := L.map (d.rank a)

def liftTest (A : Set K) : Test I K :=
  fun _ g L u _ i _ => {z | ∃ a ∈ A, z ≤ a ∧ d.vals a L = u ∧
    ∀ x, g < x → x < z → i < d.rank a x}

def pickTest (A : Set K) : Test I K :=
  fun x _ L u _ _ _ => {a ∈ A | x < a ∧ d.vals a L = u}

def repeatTest (A S : Set K) : Test I K :=
  fun y g L u v _ l => {z | ∃ a ∈ A, ∃ b ∈ A,
    z < a ∧ z < b ∧ d.vals a L = u ∧ d.vals b L = v ∧ d.lows z b = L ∧
    Target S l (d.tr z b ++ [z]) ∧
    (∀ x, y < x → x < z → g ≤ d.low x z) ∧
    ∀ x, g ≤ x → x < z → d.rank a x = d.rank b x}

structure Nice (A S : Set K) (δ : K) : Prop where
  tall : Tall I δ
  pick : Reflects (d.pickTest A) δ
  grow : Reflects (d.repeatTest A S) δ
  many : ∀ x < δ, ∃ y < δ, x < y ∧ Tall I y ∧ Reflects (d.liftTest A) y

variable [OrderBot K]
theorem nice_exists {S : Set K} (hs : Often I S) (A : Set K) :
    ∃ δ ∈ S, d.Nice A S δ := by
  obtain ⟨f,hf⟩ := d.reflector (d.pickTest A)
  obtain ⟨g,hg⟩ := d.reflector (d.repeatTest A S)
  obtain ⟨k,hk⟩ := d.many_closed (d.liftTest A)
  obtain ⟨δ,hδ,ht,h⟩ := hs (fun x => max (f x) (max (g x) (k x)))
  have aux : ∀ x < δ, f x < δ ∧ g x < δ ∧ k x < δ := by
    intro x hx
    simpa only [max_lt_iff] using h x hx
  exact ⟨δ,hδ,ht,hf δ (fun x hx => (aux x hx).1),hg δ (fun x hx => (aux x hx).2.1),
    hk δ (fun x hx => (aux x hx).2.2)⟩

end Frame

end
end SquareBracket


/-! Extend the lower trace by a nonempty block of equal or unequal ranks. -/

namespace SquareBracket
open Cardinal Set
open scoped Classical
noncomputable section

variable {K I : Type} [LinearOrder K]
  [LinearOrder I]

namespace Frame
variable [OrderBot I] [WellFoundedLT I] [WellFoundedLT K] (d : Frame I K)
variable {A S : Set K} {δ a b : K} {l : ℕ}

theorem lift_values {g : K} (hg : Tall I g) (hf : Reflects (d.liftTest A) g)
    (ha : a ∈ A) (h : g < a) {L : List K} (hL : ∀ x ∈ L, x < g)
    (y : K) (i : I) :
    ∃ z ∈ A, y < z ∧ d.vals z L = d.vals a L ∧ ∀ x, g ≤ x → x ≤ y → i < d.rank z x := by
  obtain ⟨u,hu,he⟩ := d.coincide hg h.le
  obtain ⟨v,hv,hv'⟩ := d.high hg i
  obtain ⟨w,hw,h₁,h₂⟩ := listBound hL (max_lt hu hv)
  have hm := hf w hw w le_rfl L h₂ (d.vals a L) [] i 0
  have hw' : g ∈ d.liftTest A w w L (d.vals a L) [] i 0 := by
    refine ⟨a,ha,h.le,rfl,fun x hx hx' => ?_⟩
    rw [he x (((le_max_left _ _).trans h₁).trans_lt hx) hx']
    exact hv' x ((le_max_right _ _).trans (h₁.trans hx.le)) hx'
  obtain ⟨q,⟨z,hz,hqz,eq,hx⟩,hyq⟩ := (hm g hw' le_rfl).2 y
  exact ⟨z,hz,hyq.trans_le hqz,eq,fun x hx' hx'' =>
    hx x (hw.trans_le hx') (hx''.trans_lt hyq)⟩

def Valid (A S : Set K) (δ : K) (l : ℕ) (a b : K) : Prop :=
  a ∈ A ∧ b ∈ A ∧ δ < a ∧ δ < b ∧ Target S l (d.tr δ b ++ [δ])

def bit (a b x : K) := decide (d.rank a x = d.rank b x)
def word (a b : K) (L : List K) := L.map (d.bit a b)

lemma word_congr {L : List K} {a' b' : K} (ha : d.vals a' L = d.vals a L)
    (hb : d.vals b' L = d.vals b L) : d.word a' b' L = d.word a b L := by
  exact List.map_inj_left.mpr fun x hx => by unfold bit; rw [val_eq ha _ hx,val_eq hb _ hx]

lemma repeat_point (hd : d.Nice A S δ) (h : d.Valid A S δ l a b) :
    let L := d.lows δ b
    ∃ g < δ, (∀ x ∈ L, x < g) ∧ Tall I g ∧ Reflects (d.liftTest A) g ∧
      ∃ a' b' U, d.Valid A S δ l a' b' ∧ d.vals a' L = d.vals a L ∧
        d.vals b' L = d.vals b L ∧ d.lows δ b' = L ++ U ∧ U ≠ [] ∧
        ∀ x ∈ U, g ≤ x ∧ x < δ ∧ d.rank a' x = d.rank b' x := by
  intro L
  obtain ⟨ha,hb,hda,hdb,ht⟩ := h
  obtain ⟨p,hp,hp'⟩ := d.coincide hd.tall hda.le
  obtain ⟨q,hq,hq'⟩ := d.coincide hd.tall hdb.le
  obtain ⟨u,hu,hu',hL⟩ := listBound (d.lows_lt hd.tall hdb.le) (max_lt hp hq)
  obtain ⟨g,hg,hg',hg₁,hg₂⟩ := hd.many _ hu
  have hLg : ∀ x ∈ L, x < g := fun _ hx => (hL _ hx).trans_lt hg'
  refine ⟨g,hg,hLg,hg₁,hg₂,?_⟩
  obtain ⟨y,hy,hy'⟩ := d.above hd.tall hg
  let k := max g y
  have hk : k < δ := max_lt hg hy
  have hgk : g ≤ k := le_max_left _ _
  let F := d.repeatTest A S k g L (d.vals a L) (d.vals b L) ⊥ l
  have hδ : δ ∈ F := by
    refine ⟨a,ha,b,hb,hda,hdb,rfl,rfl,rfl,ht,
      fun x hx => hy' x ((le_max_right _ _).trans_lt hx),?_⟩
    intro x hx hx'
    have hmax := hu'.trans_lt (hg'.trans_le hx)
    exact (hp' _ ((max_lt_iff.mp hmax).1) hx').trans (hq' _ ((max_lt_iff.mp hmax).2) hx').symm
  have hm : Mirrors δ F := hd.grow k hk g hgk L (fun _ hx => (hLg _ hx).le.trans hgk) _ _ _ _
  obtain ⟨z,⟨a',ha',b',hb',h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩,hz⟩ := (hm _ hδ le_rfl).2 δ
  have he : g ≤ d.low δ z := h₇ _ hk hz
  have hL' : ∀ x ∈ d.lows z b', x < δ ∧ x < d.low δ z := by
    rw [h₅]
    exact fun x hx => ⟨(hLg _ hx).trans hg,(hLg _ hx).trans_le he⟩
  obtain ⟨ht',hl'⟩ := d.split hz h₂.le hL'
  have hT : Target S l (d.tr δ b' ++ [δ]) := by
    rw [ht',(d.formulas hz).1,List.append_assoc,List.cons_append]
    exact h₆.endpt _
  refine ⟨a',b',d.lows δ z,⟨ha',hb',hz.trans h₁,hz.trans h₂,hT⟩,h₃,h₄,
    by rw [hl',h₅],d.nonempty hz,?_⟩
  intro x hx
  have hx' := he.trans (d.above_low hz x hx)
  have hx'' := d.lows_lt hd.tall hz.le x hx
  exact ⟨hx',hx'',h₈ _ hx' (hx''.trans hz)⟩

lemma extend (hd : d.Nice A S δ) (h : d.Valid A S δ l a b) (c : Bool) :
    let L := d.lows δ b
    ∃ a' b' U, d.Valid A S δ l a' b' ∧ d.vals a' L = d.vals a L ∧
      d.vals b' L = d.vals b L ∧ d.lows δ b' = L ++ U ∧ U ≠ [] ∧
      ∀ x ∈ U, d.bit a' b' x = c := by
  intro L
  obtain ⟨g,hg,hL,ht,hf,a',b',U,hv,ha,hb,he,hU,hx⟩ := d.repeat_point hd h
  cases c with
  | true =>
    exact ⟨a',b',U,hv,ha,hb,he,hU,fun x hx' => decide_eq_true (hx x hx').2.2⟩
  | false =>
    obtain ⟨i,hi⟩ := listWeak (d.vals b' U)
    obtain ⟨z,hz,hδ,ha',hbig⟩ := d.lift_values ht hf h.1 (hg.trans h.2.2.1) hL δ i
    refine ⟨z,b',U,⟨hz,hv.2.1,hδ,hv.2.2.2⟩,ha',hb,he,hU,?_⟩
    intro x hx'
    have hh : d.rank b' x ≤ i := hi _ (List.mem_map_of_mem hx')
    exact decide_eq_false (ne_of_gt (hh.trans_lt
      (hbig x (hx _ hx').1 (hx _ hx').2.1.le)))

end Frame

end
end SquareBracket


/-! Counting runs of equal ranks. The 2-adic order reads an arbitrary address from a bounded interval. -/

namespace SquareBracket
open Cardinal Set
open scoped Classical
noncomputable section

variable {K I : Type} [LinearOrder K]
  [LinearOrder I]

def runs : Bool → List Bool → ℕ
  | _, [] => 0
  | c, d :: L => (if !c && d then 1 else 0) + runs d L

def Ready (L : List Bool) (n : ℕ) : Prop :=
  ∀ W : List Bool, runs false (L ++ W) = n + runs false W

lemma runs_flat {L : List Bool} (h : ∀ x ∈ L, x = true) (W : List Bool) :
    runs true (L ++ W) = runs true W := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    rw [h _ List.mem_cons_self]
    simpa only [List.cons_append,runs,Bool.not_true,Bool.false_and,Bool.false_eq_true,
      ite_false,zero_add] using ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

lemma runs_flat' {L : List Bool} (h : ∀ x ∈ L, x = false) (W : List Bool) :
    runs false (L ++ W) = runs false W := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    rw [h _ List.mem_cons_self]
    simpa [runs] using ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

lemma pair_ready {L R : List Bool} (hl : L ≠ []) (hr : R ≠ [])
    (le : ∀ x ∈ L, x = true) (re : ∀ x ∈ R, x = false) :
    Ready (L ++ R) 1 := by
  intro W
  cases L with
  | nil => contradiction
  | cons a t =>
    cases R with
    | nil => contradiction
    | cons b u =>
      have h₁ := runs_flat (L := t) (fun x hx => le _ (List.mem_cons_of_mem _ hx))
      have h₂ := runs_flat' (L := u) (fun x hx => re _ (List.mem_cons_of_mem _ hx))
      rw [le _ List.mem_cons_self,re _ List.mem_cons_self,List.append_assoc,List.cons_append,runs,h₁]
      simp [runs,h₂]

lemma Ready.plus {l r : List Bool} {n m : ℕ} (h : Ready l n) (h' : Ready r m) :
    Ready (l ++ r) (n+m) := fun W => by rw [List.append_assoc,h,h',add_assoc]

def addr (n : ℕ) : ℕ := n.factorization 2

lemma addr_eq (l j : ℕ) : addr (2^l * (2*j+1)) = l := by
  have h : ¬2 ∣ (2*j+1) := by omega
  unfold addr
  rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd h,add_zero,Nat.Prime.factorization_pow Nat.prime_two]
  simp

lemma address (l n : ℕ) : ∃ j ≤ 2^l * 3, addr (1+j+n) = l := by
  let q := n/(2^l*2)
  have hh : n < q*(2^l*2)+2^l*2 := by
    have h := Nat.mod_add_div n (2^l*2)
    have h' := Nat.mod_lt n (show 0 < 2^l*2 by positivity)
    rw [mul_comm q]
    unfold q
    omega
  have hu : q*(2^l*2) ≤ n := Nat.div_mul_le_self _ _
  have he : 2^l*(2*(q+1)+1) = q*(2^l*2)+2^l*3 := by ring
  refine ⟨2^l*(2*(q+1)+1)-n-1,by omega,?_⟩
  rw [show 1+(2^l*(2*(q+1)+1)-n-1)+n = 2^l*(2*(q+1)+1) by omega]
  exact addr_eq _ _

lemma picked [OrderBot K] {S : Set K} {l : ℕ} {L : List K} (h : Target S l L) :
    L[l]?.getD ⊥ ∈ S := by
  obtain ⟨u,v,z,rfl,rfl,hz⟩ := h
  simpa using hz

end
end SquareBracket


/-! Realize a finite interval of oscillations with a common lower endpoint restriction. -/

namespace SquareBracket
open Cardinal Set
open scoped Classical
noncomputable section

variable {K I : Type} [LinearOrder K]
  [LinearOrder I]

namespace Frame
variable [OrderBot I] [WellFoundedLT I] [WellFoundedLT K] (d : Frame I K)
variable {A S : Set K} {δ a b : K} {l : ℕ}

lemma advance_one (hd : d.Nice A S δ) (h : d.Valid A S δ l a b) (c : Bool) :
    let L := d.lows δ b
    ∃ a' b' W, d.Valid A S δ l a' b' ∧
      (∀ z, d.vals z (d.lows δ b') = d.vals a' (d.lows δ b') → d.vals z L = d.vals a L) ∧
      d.word a' b' (d.lows δ b') = d.word a b L ++ W ∧ W ≠ [] ∧ ∀ v ∈ W, v = c := by
  intro L
  obtain ⟨a',b',U,hv,ha,hb,he,hU,hc⟩ := d.extend hd h c
  refine ⟨a',b',d.word a' b' U,hv,?_,?_,by simpa [word] using hU,?_⟩
  · intro z hz
    refine Eq.trans ?_ ha
    apply List.map_inj_left.mpr
    intro x hx
    exact val_eq hz x (by rw [he];exact List.mem_append_left _ hx)
  · rw [he,← d.word_congr ha hb]
    exact List.map_append
  · intro v hv'
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv'
    exact hc x hx

variable {n : ℕ}

lemma advance (hd : d.Nice A S δ) (h : d.Valid A S δ l a b)
    (hr : Ready (d.word a b (d.lows δ b)) n) :
    ∃ a' b', d.Valid A S δ l a' b' ∧ Ready (d.word a' b' (d.lows δ b')) (n+1) ∧
      ∀ z, d.vals z (d.lows δ b') = d.vals a' (d.lows δ b') →
        d.vals z (d.lows δ b) = d.vals a (d.lows δ b) := by
  obtain ⟨x,y,W,hxy,hp,he,hw,h₁⟩ := d.advance_one hd h true
  obtain ⟨x',y',W',hv,hp',he',hw',h₂⟩ := d.advance_one hd hxy false
  refine ⟨x',y',hv,?_,fun z hz => hp z (hp' z hz)⟩
  rw [he',he,List.append_assoc]
  exact hr.plus (pair_ready hw hw' h₁ h₂)

lemma start (hd : d.Nice A S δ) (h : d.Valid A S δ l b b) :
    ∃ x y, d.Valid A S δ l x y ∧ Ready (d.word x y (d.lows δ y)) 1 := by
  obtain ⟨x,y,W,hxy,_,he,hw,h₁⟩ := d.advance_one hd h false
  refine ⟨x,y,hxy,?_⟩
  rw [he]
  apply pair_ready _ hw _ h₁
  · simpa [word] using d.nonempty h.2.2.1
  · intro v hv
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hv
    simp [bit]

def Captures (A S : Set K) (δ : K) (l n : ℕ) (z : K) (q : K) : Prop :=
  ∃ y ∈ A, δ < y ∧ Target S l (d.tr δ y ++ [δ]) ∧
    (∀ x ∈ d.lows δ y, x ≤ q) ∧ (∀ x, q < x → x < δ → d.rank y x = d.rank δ x) ∧
    Ready (d.word z y (d.lows δ y)) (1+n)

lemma Captures.mono {d : Frame I K} {z q q' : K} (h : d.Captures A S δ l n z q)
    (hh : q ≤ q') : d.Captures A S δ l n z q' := by
  obtain ⟨y,hy,hy',ht,h₁,h₂,h₃⟩ := h
  exact ⟨y,hy,hy',ht,fun _ hx => (h₁ _ hx).trans hh,
    fun _ hx => h₂ _ (hh.trans_lt hx),h₃⟩

lemma capture (hd : d.Nice A S δ) (h : d.Valid A S δ l a b)
    (hr : Ready (d.word a b (d.lows δ b)) (1+n)) :
    ∃ q < δ, ∀ z, d.vals z (d.lows δ b) = d.vals a (d.lows δ b) →
      d.Captures A S δ l n z q := by
  obtain ⟨g,hg,hg'⟩ := d.coincide hd.tall h.2.2.2.1.le
  obtain ⟨q,hq,hq',hl⟩ := listBound (d.lows_lt hd.tall h.2.2.2.1.le) hg
  refine ⟨q,hq,fun z hz => ⟨b,h.2.1,h.2.2.2.1,h.2.2.2.2,hl,
    fun _ hx => hg' _ (hq'.trans_lt hx),?_⟩⟩
  rwa [d.word_congr (b := b) hz rfl]

theorem span (hd : d.Nice A S δ) (h : d.Valid A S δ l b b) (m : ℕ) :
    ∃ a' y, d.Valid A S δ l a' y ∧ Ready (d.word a' y (d.lows δ y)) (1+m) ∧
    ∃ q < δ, ∀ z, d.vals z (d.lows δ y) = d.vals a' (d.lows δ y) →
      ∀ j ≤ m, d.Captures A S δ l j z q := by
  induction m with
  | zero =>
    obtain ⟨x,y,hv,hr⟩ := d.start hd h
    obtain ⟨q,hq,hc⟩ := d.capture (n := 0) hd hv hr
    exact ⟨x,y,hv,hr,q,hq,fun z hz j hj => (Nat.eq_zero_of_le_zero hj).symm ▸ hc z hz⟩
  | succ m ih =>
    obtain ⟨x,y,hv,hr,q,hq,hcap⟩ := ih
    obtain ⟨x',y',hv',hr',hp⟩ := d.advance hd hv hr
    obtain ⟨r,hr'',hc⟩ := d.capture (n := m+1) hd hv' hr'
    refine ⟨x',y',hv',hr',max q r,max_lt hq hr'',fun z hz j hj => ?_⟩
    rcases hj.eq_or_lt with rfl|h'
    · exact (hc z hz).mono (le_max_right _ _)
    · exact (hcap z (hp z hz) j (Nat.le_of_lt_succ h')).mono (le_max_left _ _)

end Frame

end
end SquareBracket


/-! The negative square-bracket theorem at successors of infinite regular cardinals.
This is a version of the walk and oscillation argument of A. Rinot and S. Todorčević,
Fundamenta Mathematicae 220 (2013), 119–128, DOI 10.4064/fm220-2-2.
We use closures under explicit witness functions and only the square conclusion. -/

namespace SquareBracket
open Cardinal Set
open scoped Classical
noncomputable section

variable {K I : Type} [LinearOrder K]
  [LinearOrder I]

namespace Frame
variable [OrderBot I] [WellFoundedLT I] [WellFoundedLT K] (d : Frame I K)
variable {A S : Set K} {δ a b : K} {l : ℕ}
variable [OrderBot K]

def osc (a b : K) : ℕ := runs false (d.word a b (d.lows a b))
def select (a b : K) : K := (d.tr a b)[addr (d.osc a b)]?.getD ⊥

omit [OrderBot K] in
lemma lows_le {x b : K} (h : x < b) : ∀ u ∈ d.lows x b, u ≤ x := by
  induction b using WellFounded.induction
      (wellFounded_lt : WellFounded ((· < ·) : K → K → Prop)) with
  | h b ih =>
    have hv : d.low x b ≤ x := d.low_le fun _ hx => (d.early_lt h hx).le
    rw [(d.formulas h).2.1]
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact hv
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hu
    apply max_le hv
    rcases (d.spec h).1.eq_or_lt with eq|lt
    · rw [← eq,(d.zero _).2] at hz
      contradiction
    exact ih _ (d.spec h).2.1 lt z hz

omit [OrderBot K] in
lemma choose_lower (hd : d.Nice A S δ) (h : d.Valid A S δ l a b) {q : K} (hq : q < δ) :
    ∃ x ∈ A, q < x ∧ x < δ ∧ q < d.low x δ ∧
      d.vals x (d.lows δ b) = d.vals a (d.lows δ b) := by
  obtain ⟨g,hg,hg'⟩ := hd.tall.raise d hq
  obtain ⟨u,hu,hu'⟩ := d.above hd.tall hg
  obtain ⟨v,hv,hle,hL⟩ := listBound (d.lows_lt hd.tall h.2.2.2.1.le) (max_lt hu hg)
  have hm := hd.pick v hv v le_rfl _ hL (d.vals a (d.lows δ b)) [] ⊥ 0
  obtain ⟨x,⟨hx,hx',he⟩,hx''⟩ := (hm a ⟨h.1,hv.trans h.2.2.1,rfl⟩ h.2.2.1.le).1
  obtain ⟨hu'',hg''⟩ := max_lt_iff.mp (hle.trans_lt hx')
  exact ⟨x,hx,hg'.trans hg'',hx'',hg'.trans_le (hu' _ hu'' hx''),he⟩

lemma realize {x q : K} (hx : q < x) (hx' : x < δ) (hq : q < d.low x δ)
    {j : ℕ} (h : d.Captures A S δ l j x q)
    (hj : addr (1+j+d.osc x δ) = l) :
    ∃ y ∈ A, x < y ∧ d.select x y ∈ S := by
  obtain ⟨y,hy,hy',ht,h₁,h₂,hr⟩ := h
  obtain ⟨he,he'⟩ := d.split hx' hy'.le (fun u hu =>
    ⟨(h₁ u hu).trans_lt hx,(h₁ u hu).trans_lt hq⟩)
  have hh : d.word x y (d.lows x δ) = d.word x δ (d.lows x δ) := by
    refine d.word_congr rfl (List.map_inj_left.mpr ?_)
    intro u hu
    have hu' := hq.trans_le (d.above_low hx' _ hu)
    have hle := d.lows_le hx' u hu
    exact h₂ u hu' (hle.trans_lt hx')
  have ho : d.osc x y = 1+j+d.osc x δ := by
    have heq : d.word x y (d.lows x y) =
        d.word x y (d.lows δ y) ++ d.word x y (d.lows x δ) := by
      rw [he'];exact List.map_append
    unfold osc
    rw [heq,hh,hr]
  refine ⟨y,hy,hx'.trans hy',?_⟩
  unfold select
  rw [ho,hj,he,(d.formulas hx').1]
  exact picked (ht.endpt _)

theorem hits (A : Set K) (ha : #A = #K) (hs : Often I S) :
    ∃ x ∈ A, ∃ y ∈ A, x < y ∧ d.select x y ∈ S := by
  obtain ⟨δ,hδ,hd⟩ := d.nice_exists hs A
  obtain ⟨b,hb,hb'⟩ := d.unbounded ha δ
  let l := (d.tr δ b).length
  have hv : d.Valid A S δ l b b :=
    ⟨hb,hb,hb',hb',d.tr δ b,[],δ,rfl,rfl,hδ⟩
  obtain ⟨a,y,h',_,q,hq,hcap⟩ := d.span hd hv (2^l*3)
  obtain ⟨x,hx,h₁,h₂,h₃,he⟩ := d.choose_lower hd h' hq
  obtain ⟨j,hj,hh⟩ := address l (d.osc x δ)
  exact ⟨x,hx,d.realize h₁ h₂ h₃ (hcap x he j hj) hh⟩

include d in
theorem strong : ∃ c : K → K → K, ∀ A : Set K, #A = #K → ∀ i,
    ∃ x ∈ A, ∃ y ∈ A, x < y ∧ c x y = i := by
  obtain ⟨p,hp⟩ := d.partition
  exact ⟨fun x y => p (d.select x y),fun A ha i => d.hits A ha (hp i)⟩

end Frame

theorem successor_regular (κ : Cardinal.{0}) (h : κ.IsRegular) :
    let X := (Order.succ κ).ord.ToType
    ∃ c : X → X → X, ∀ A : Set X, #A = #X → ∀ i,
      ∃ x ∈ A, ∃ y ∈ A, x < y ∧ c x y = i := by
  have hu : Nonempty κ.ord.ToType := mk_ne_zero_iff.mp (by rw [mk_ord_toType];exact h.pos.ne')
  have hv : Nonempty (Order.succ κ).ord.ToType := mk_ne_zero_iff.mp
    (by rw [mk_ord_toType];exact (h.pos.trans (Order.lt_succ _)).ne')
  let := WellFoundedLT.toOrderBot κ.ord.ToType
  let := WellFoundedLT.toOrderBot (Order.succ κ).ord.ToType
  exact (initial κ h).strong

end
end SquareBracket


/-! A single rectangle instruction per row pair, simultaneously for all widths. -/

namespace EGHHalfOverlap
noncomputable section
open Cardinal Set
open scoped Classical

variable {I K : Type} [LinearOrder I] [LinearOrder K]
variable (d : SquareBracket.Frame I K)
include d

theorem on_rows {X : Type} (hx : #X ≤ #I) {T : Set K} (ht : #T = #K) (f : K → X) :
    ∃ x, #({r ∈ T | f r = x} : Set K) = #K := by
  let e : K ≃ T := (Cardinal.eq.mp ht.symm).some
  obtain ⟨x,h⟩ := d.big_fiber hx (fun r => f (e r).val)
  refine ⟨x,le_antisymm (mk_set_le _) (h.ge.trans ?_)⟩
  refine mk_le_of_injective
    (f := fun i : {r | f (e r).val = x} => (⟨(e i.val).val,(e i.val).property,i.property⟩ :
      {r ∈ T | f r = x})) ?_
  exact fun _ _ he => Subtype.ext (e.injective (Subtype.ext (congrArg (fun z : {r ∈ T | f r = x} => z.val) he)))

theorem after {T : Set K} (ht : #T = #K) (q : K) : #↥(T ∩ Ioi q) = #K := by
  by_contra h
  have hc := lt_of_le_of_ne (mk_set_le _) h
  rw [d.suc,Order.lt_succ_iff] at hc
  obtain ⟨z,hz⟩ := d.boundK _ hc
  obtain ⟨x,hx,hm⟩ := d.unbounded ht (max z q)
  exact (max_lt_iff.mp hm).1.not_ge (hz x ⟨hx,(max_lt_iff.mp hm).2⟩).le

def Covers (F : K → K → Finset I) : Prop :=
  ∀ T : Set K, #T = #K → ∀ cols : Finset I, ∃ x ∈ T, ∃ y ∈ T, x < y ∧ F x y = cols

theorem instructions (h : ∃ c : K → K → K, ∀ T : Set K, #T = #K → ∀ i,
    ∃ x ∈ T, ∃ y ∈ T, x < y ∧ c x y = i) : ∃ F : K → K → Finset I, Covers F := by
  obtain ⟨c,hc⟩ := h
  have : Infinite I := aleph0_le_mk_iff.mp d.inf
  have hl : #(Finset I) ≤ #K := by
    rw [mk_finset_of_infinite, d.suc]
    exact Order.le_succ _
  obtain ⟨e⟩ := (le_def _ _).mp hl
  refine ⟨fun x y => Function.invFun e (c x y),fun T ht S => ?_⟩
  obtain ⟨x,hx,y,hy,he,hs⟩ := hc T ht (e S)
  exact ⟨x,hx,y,hy,he,(congrArg (Function.invFun e) hs).trans (Function.leftInverse_invFun e.injective S)⟩

theorem common_color {C : Type} (hc : #C < #I) {F : K → K → Finset I}
    (hF : Covers F) (f : K × I → C) :
    ∃ c, ∀ n : ℕ, ∀ q : K, ∃ x y, q < x ∧ x < y ∧ (F x y).card = n ∧
      ∀ j ∈ F x y, f (x,j) = c ∧ f (y,j) = c := by
  have : Infinite I := aleph0_le_mk_iff.mp d.inf
  have h : ∀ x : K, ∃ c, {j : I | f (x,j) = c}.Infinite := by
    intro x
    obtain ⟨c,hc'⟩ := Cardinal.exists_infinite_fiber (fun j => f (x,j)) hc
    exact ⟨c,Set.infinite_coe_iff.mp hc'⟩
  choose g hg using h
  obtain ⟨c,he⟩ := d.big_fiber hc.le g
  refine ⟨c,fun n q => ?_⟩
  choose S hS hcard using fun x => (hg x).exists_subset_card_eq n
  obtain ⟨s,hs⟩ := on_rows d (mk_finset_of_infinite I).le he S
  obtain ⟨x,⟨⟨hx,hx'⟩,hq⟩,y,⟨⟨hy,hy'⟩,_⟩,hxy,hs'⟩ := hF _ (after d hs q) s
  refine ⟨x,y,hq,hxy,by rw [hs',← hx',hcard],?_⟩
  intro j hj
  rw [hs'] at hj
  exact ⟨(show f (x,j) = g x from hS x (hx'.symm ▸ hj)).trans hx,
    (show f (y,j) = g y from hS y (hy'.symm ▸ hj)).trans hy⟩

end
end EGHHalfOverlap


/-! Rectangles and arbitrary trimmings that retain more than one row's worth of vertices. -/

namespace EGHHalfOverlap
open Finset
open scoped Classical
noncomputable section

variable {I K V : Type} [LinearOrder K] (e : V ≃ K × I)

def box (x y : K) (S : Finset I) : Finset V :=
  (({x,y} : Finset K) ×ˢ S).map e.symm.toEmbedding

lemma mem_box {x y : K} {S : Finset I} {p : V} :
    p ∈ box e x y S ↔ ((e p).1 = x ∨ (e p).1 = y) ∧ (e p).2 ∈ S := by
  simp [box]

lemma box_size {x y : K} (h : x < y) (S : Finset I) :
    (box e x y S).card = 2*S.card := by
  simp [box,card_product,h.ne]

lemma same_rows {x y u v : K} (h : x < y) (h' : u < v)
    (he : ({x,y} : Finset K) = {u,v}) : x = u ∧ y = v := by
  have h₁ : x ∈ ({u,v} : Finset K) := he ▸ mem_insert_self _ _
  have h₂ : y ∈ ({u,v} : Finset K) := he ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert,mem_singleton] at h₁ h₂
  grind

lemma row_overlap {x y u v : K} (h : x < y) (h' : u < v) (hne : ¬(x = u ∧ y = v)) :
    (({x,y} : Finset K) ∩ {u,v}).card ≤ 1 := by
  have he : ({x,y} : Finset K) ≠ {u,v} := fun he => hne (same_rows h h' he)
  have hcard : ({x,y} : Finset K).card = 2 := by simp [h.ne]
  have hcard' : ({u,v} : Finset K).card = 2 := by simp [h'.ne]
  have hsub : ({x,y} : Finset K) ∩ {u,v} ⊂ {x,y} := by
    refine ⟨inter_subset_left,fun hs => he ?_⟩
    exact eq_of_subset_of_card_le (hs.trans inter_subset_right) (by omega)
  have := card_lt_card hsub
  omega

lemma overlap {x y u v : K} (h : x < y) (h' : u < v) (hne : ¬(x = u ∧ y = v))
    {P Q : Finset V} {S T : Finset I} (hp : P ⊆ box e x y S) (hq : Q ⊆ box e u v T) :
    (P ∩ Q).card ≤ S.card := by
  let R := ({x,y} : Finset K) ∩ {u,v}
  have hs : (P ∩ Q).card ≤ (R ×ˢ S).card := by
    refine card_le_card_of_injOn e ?_ (e.injective.injOn)
    intro p hmem
    obtain ⟨hp',hq'⟩ := mem_inter.mp hmem
    obtain ⟨h₁,h₂⟩ := (mem_box e).mp (hp hp')
    have h₃ := ((mem_box e).mp (hq hq')).1
    exact mem_product.mpr ⟨by simp [R,h₁,h₃],h₂⟩
  rw [card_product] at hs
  exact hs.trans ((Nat.mul_le_mul_right _ (row_overlap h h' hne)).trans_eq (one_mul _))

lemma proper_columns {x y : K} (h : x < y) {P : Finset V} {S : Finset I}
    (hp : P ⊆ box e x y S) (hs : 3 ≤ P.card) :
    ∃ p ∈ P, ∃ q ∈ P, (e p).2 ≠ (e q).2 := by
  by_contra! he
  obtain ⟨p,hp'⟩ := card_pos.mp (by omega : 0 < P.card)
  have hc : P ⊆ box e x y {(e p).2} := by
    intro q hq
    exact (mem_box e).mpr ⟨((mem_box e).mp (hp hq)).1,mem_singleton.mpr (he q hq p hp')⟩
  have hx := card_le_card hc
  rw [box_size e h,card_singleton] at hx
  omega

lemma trim_exists {n r : ℕ} (hr : r ≤ 2*n) (F : K → K → Finset I) :
    ∃ B : K → K → Finset V, ∀ x y, x < y → (F x y).card = n →
      B x y ⊆ box e x y (F x y) ∧ (B x y).card = r := by
  have h : ∀ x y, x < y → (F x y).card = n → ∃ P ⊆ box e x y (F x y), P.card = r := by
    intro x y hxy hz
    exact exists_subset_card_eq (by rwa [box_size e hxy,hz])
  choose! B hb hb' using h
  exact ⟨B,fun x y hxy hz => ⟨hb x y hxy hz,hb' x y hxy hz⟩⟩

end
end EGHHalfOverlap


/-! Cinna Davis's rectangle proof of Erdős–Galvin–Hajnal Problem 11,
including the odd-width trimming in the existence range. -/

namespace EGHHalfOverlap
open Cardinal Set
open scoped Classical
noncomputable section

def Proper {V C : Type} (E : Set (Finset V)) (c : V → C) : Prop :=
  ∀ e ∈ E, ∃ u ∈ e, ∃ v ∈ e, c u ≠ c v

variable {I K V : Type} [LinearOrder I] [LinearOrder K] (d : SquareBracket.Frame I K)
variable (e : V ≃ K × I)

def Layer (F : K → K → Finset I) (B : K → K → Finset V) (n : ℕ) :=
  {P | ∃ x y, x < y ∧ (F x y).card = n ∧ B x y = P}

include d in
lemma layer_size {F : K → K → Finset I} (hF : Covers F)
    {B : K → K → Finset V} {r n : ℕ} (hn : n < r)
    (hb : ∀ x y, x < y → (F x y).card = n →
      B x y ⊆ box e x y (F x y) ∧ (B x y).card = r) :
    #(Layer F B n) = #K := by
  have hk : ℵ₀ ≤ #K := d.inf.trans (by rw [d.suc];exact Order.le_succ _)
  have hv : #V = #K := by
    rw [Cardinal.mk_congr e,mk_prod,lift_id,lift_id,mul_eq_max hk d.inf,max_eq_left]
    rw [d.suc]
    exact Order.le_succ _
  have : Infinite V := aleph0_le_mk_iff.mp (hk.trans_eq hv.symm)
  have hv' : #(Layer F B n) ≤ #K := (mk_set_le _).trans_eq ((mk_finset_of_infinite _).trans hv)
  apply hv'.antisymm
  by_contra! hl
  rw [d.suc,Order.lt_succ_iff] at hl
  choose x y hxy hs he using fun P : Layer F B n => P.property
  obtain ⟨q,hq⟩ := d.dominate hl x
  obtain ⟨_,hh⟩ := common_color d (C := Unit) (by
    simpa using one_lt_aleph0.trans_le d.inf) hF (fun _ => ())
  obtain ⟨u,v,hq',huv,hf,_⟩ := hh n q
  let P : Layer F B n := ⟨B u v,u,v,huv,hf,rfl⟩
  have hne : ¬(u = x P ∧ v = y P) := fun h => hq'.not_ge (h.1.trans_le (hq _).le)
  have h := overlap e huv (hxy P) hne (hb u v huv hf).1 (hb _ _ (hxy P) (hs P)).1
  rw [he] at h
  change (B u v ∩ B u v).card ≤ _ at h
  rw [Finset.inter_self,(hb u v huv hf).2,hf] at h
  exact hn.not_ge h

include d e in
theorem uniform {F : K → K → Finset I} (hF : Covers F)
    {r n : ℕ} (hr : 3 ≤ r) (hn : n < r) (h : r ≤ 2*n) :
    ∃ E : Set (Finset V), #E = #K ∧ (∀ P ∈ E, P.card = r) ∧
      (∀ P ∈ E, ∀ Q ∈ E, P ≠ Q → (P ∩ Q).card ≤ n) ∧
      (∃ c : V → I, Proper E c) ∧
      ∀ C : Type, #C < #I → ¬∃ c : V → C, Proper E c := by
  obtain ⟨B,hb⟩ := trim_exists e h F
  refine ⟨Layer F B n,layer_size d e hF hn hb,?_,?_,?_,?_⟩
  · rintro P ⟨x,y,hxy,hs,rfl⟩
    exact (hb _ _ hxy hs).2
  · rintro P ⟨x,y,hxy,hs,rfl⟩ Q ⟨u,v,huv,ht,rfl⟩ hne
    have hm : ¬(x = u ∧ y = v) := by rintro ⟨rfl,rfl⟩;exact hne rfl
    exact (overlap e hxy huv hm (hb _ _ hxy hs).1 (hb _ _ huv ht).1).trans_eq hs
  · refine ⟨fun p => (e p).2,?_⟩
    rintro P ⟨x,y,hxy,hs,rfl⟩
    exact proper_columns e hxy (hb _ _ hxy hs).1 (by rw [(hb _ _ hxy hs).2];exact hr)
  · rintro C hc ⟨f,hf⟩
    obtain ⟨c,hc'⟩ := common_color d hc hF (fun p => f (e.symm p))
    have : Nonempty K := mk_ne_zero_iff.mp (by
      rw [d.suc]
      exact (aleph0_pos.trans_le (d.inf.trans (Order.le_succ _))).ne')
    obtain ⟨x,y,_,hxy,hs,hh⟩ := hc' n (Classical.arbitrary K)
    have mono : ∀ p ∈ B x y, f p = c := by
      intro p hp
      obtain ⟨hx,hp'⟩ := (mem_box e).mp ((hb _ _ hxy hs).1 hp)
      obtain ⟨h₁,h₂⟩ := hh _ hp'
      rcases hx with ex|ey
      · rw [← ex] at h₁
        simpa using h₁
      · rw [← ey] at h₂
        simpa using h₂
    obtain ⟨p,hp,q,hq,hne⟩ := hf _ ⟨x,y,hxy,hs,rfl⟩
    exact hne ((mono _ hp).trans (mono _ hq).symm)

end
end EGHHalfOverlap


/-! The full existence range for regular successors and the original
Erdős–Galvin–Hajnal Problem 11 at the second uncountable cardinal. -/

namespace EGHHalfOverlap
open Cardinal
open scoped Classical
noncomputable section

theorem regular_successor (κ : Cardinal.{0}) (hκ : κ.IsRegular)
    (V C : Type) (hv : #V = Order.succ κ) (hc : #C = κ)
    {r i : ℕ} (hr : 3 ≤ r) (hi : r ≤ 2*i) :
    ∃ E : Set (Finset V), #E = Order.succ κ ∧ (∀ P ∈ E, P.card = r) ∧
      (∀ P ∈ E, ∀ Q ∈ E, P ≠ Q → (P ∩ Q).card ≤ i) ∧
      (∃ c : V → C, Proper E c) ∧ ∀ D : Type, #D < κ → ¬∃ c : V → D, Proper E c := by
  let K := (Order.succ κ).ord.ToType
  let I := κ.ord.ToType
  have hh : #K = Order.succ κ := mk_ord_toType _
  have hh' : #I = κ := mk_ord_toType _
  have he : #V = #(K × I) := by
    rw [hv,mk_prod,lift_id,lift_id,hh,hh',mul_eq_max (hκ.aleph0_le.trans (Order.le_succ _))
      hκ.aleph0_le,max_eq_left (Order.le_succ _)]
  obtain ⟨e⟩ := Cardinal.eq.mp he
  obtain ⟨p⟩ := Cardinal.eq.mp (hh'.trans hc.symm)
  let d := SquareBracket.initial κ hκ
  obtain ⟨F,hF⟩ := instructions d (SquareBracket.successor_regular κ hκ)
  obtain ⟨E,hE,hsize,hov,⟨f,hf⟩,hl⟩ :=
    uniform d e hF hr (n := (r+1)/2) (by omega) (by omega)
  refine ⟨E,hE.trans hh,hsize,fun P hp Q hq hn => (hov _ hp _ hq hn).trans (show (r+1)/2 ≤ i by omega),
    ⟨p ∘ f,?_⟩,fun D hd => hl D (hd.trans_eq hh'.symm)⟩
  intro P hp
  obtain ⟨x,hx,y,hy,hxy⟩ := hf P hp
  exact ⟨x,hx,y,hy,fun h => hxy (p.injective h)⟩

abbrev Vertices := (Cardinal.aleph.{0} 2).out
abbrev Colors := (Cardinal.aleph.{0} 1).out

/-- The infinite construction works uniformly in n and needs no additional hypotheses. -/
theorem uniform_half_overlap (n : ℕ) (hn : 2 ≤ n) :
    ∃ E : Set (Finset Vertices), #E = ℵ_ 2 ∧
      (∀ e ∈ E, e.card = 2*n) ∧
      (∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ n) ∧
      (∃ c : Vertices → Colors, Proper E c) ∧
      ¬∃ c : Vertices → ℕ, Proper E c := by
  have he : Order.succ (ℵ_ 1 : Cardinal.{0}) = ℵ_ 2 := by rw [succ_aleph,one_add_one_eq_two]
  obtain ⟨E,hE,hsize,hov,hp,hl⟩ := regular_successor _ isRegular_aleph_one Vertices Colors
    ((mk_out _).trans he.symm) (mk_out _) (r := 2*n) (by omega) (i := n) le_rfl
  exact ⟨E,hE.trans he,hsize,hov,hp,hl ℕ (by rw [mk_nat,← succ_aleph0];exact Order.lt_succ _)⟩

end
end EGHHalfOverlap

theorem solution (n : ℕ) (hn : 2 ≤ n) :
    ∃ (E : Set (Finset Prove2MeHalfOverlap.Vertices)),
      Cardinal.mk ↥E = Cardinal.aleph 2 ∧
      (∀ e ∈ E, e.card = 2*n) ∧
      (∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ n) ∧
      (∃ c : Prove2MeHalfOverlap.Vertices → Prove2MeHalfOverlap.Colors,
        Prove2MeHalfOverlap.Proper E c) ∧
      ¬ ∃ c : Prove2MeHalfOverlap.Vertices → ℕ, Prove2MeHalfOverlap.Proper E c := by
  exact EGHHalfOverlap.uniform_half_overlap n hn

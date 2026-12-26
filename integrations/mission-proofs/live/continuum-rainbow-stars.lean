import Mathlib
import Definitions.Def_Prove2MeContinuumRainbow

set_option maxHeartbeats 1000000

lemma ite_eq_left {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := if_pos h

lemma ite_eq_right {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := if_neg h

lemma dite_eq_left {α : Sort*} {P : Prop} [Decidable P] {a : P → α} {b : α} (h : P) :
    (if h : P then a h else b) = a h := dif_pos h

lemma dite_eq_right {α : Sort*} {P : Prop} [Decidable P] {a : P → α} {b : α} (h : ¬ P) :
    (if h : P then a h else b) = b := dif_neg h

-- ==== from ContinuumStarChoices.lean ====
/-!
A homogeneous prefix construction for Erdős–Galvin–Hajnal, Problem 6.
Use functions on finite sets of colors with the eventual order. Any
family indexed by the color type has a strict upper bound, so one cell
of any coloring with these colors is cofinal. We use the same fact at each node of a finite tree.
-/
namespace ContinuumStar
noncomputable section
open Finset Filter
open scoped Classical

universe u
abbrev P (C : Type u) := Finset C → ℕ
abbrev X (C : Type u) := ℕ → P C
variable {C : Type u}

def Below (x y : P C) : Prop := ∀ᶠ k in atTop, x k < y k

theorem Below.trans {x y z : P C} (h : Below x y) (g : Below y z) : Below x z := by
  filter_upwards [h,g] with _ h₁ h₂ using h₁.trans h₂

theorem Below.ne {x y : P C} (h : Below x y) : x ≠ y := by
  rintro rfl
  obtain ⟨_,hx⟩ := h.exists
  exact hx.false

theorem upper (f : C → P C) : ∃ x, ∀ i, Below (f i) x := by
  refine ⟨fun k => (∑ i ∈ k, f i k) + 1, fun i => ?_⟩
  filter_upwards [eventually_ge_atTop ({i} : Finset C)] with k hk
  exact Nat.lt_succ_of_le (single_le_sum (f:=fun i => f i k) (fun _ _ => Nat.zero_le _)
    (hk (mem_singleton_self i)))

theorem bound (x : Bool → X C) (m : ℕ) : ∃ z : P C, ∀ b i, i < m → Below (x b i) z := by
  refine ⟨fun k => (∑ i ∈ range m, (x false i k + x true i k)) + 1, fun b i hi => ?_⟩
  apply Eventually.of_forall
  intro k
  have hh := single_le_sum (f:=fun i => x false i k + x true i k)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
  apply Nat.lt_succ_of_le
  cases b <;> omega

theorem cofinal (c : P C → C) : ∃ i, ∀ x : P C, ∃ y, Below x y ∧ c y = i := by
  by_contra! h
  choose f hf using h
  obtain ⟨x,hx⟩ := upper f
  exact hf (c x) x (hx (c x)) rfl

def front (m : ℕ) (c : X C → C) : ℕ → X C → C
  | 0, x => c x
  | k+1, x => (cofinal (fun y => front m c k (Function.update x (m-(k+1)) y))).choose

theorem extend (m : ℕ) (c : X C → C) (x : X C) (k : ℕ) (z : P C) :
    ∃ y, Below z y ∧
      front m c k (Function.update x (m-(k+1)) y) = front m c (k+1) x := by
  rw [front]
  exact (cofinal _).choose_spec z

/-- The two coordinate lists occupy disjoint slots. -/
def slot (s : ℕ) (b : Bool) (i : ℕ) := if b then 2*(i+s)+1 else 2*i
def used (s : ℕ) (t : ℕ) (b : Bool) := if b then t/2-s else (t+1)/2

theorem slot_inj {s i j : ℕ} {b d : Bool} (h : slot s b i = slot s d j) :
    b = d ∧ i = j := by
  cases b <;> cases d <;> simp [slot] at * <;> omega

private theorem advance (m s t : ℕ) (b : Bool) (c : X C → C) (x : X C) (z : P C) :
    ∃ y, front m c (m-used s (t+1) b) y = front m c (m-used s t b) x ∧
      (∀ i < m, slot s b i < t → y i = x i) ∧
      ∀ i < m, slot s b i = t → Below z (y i) := by
  by_cases h : ∃ i < m, slot s b i = t
  · obtain ⟨i,hi,rfl⟩ := h
    let k := m-(i+1)
    have hu : used s (slot s b i) b = i := by cases b <;> simp [used,slot] <;> omega
    have hv : used s (slot s b i+1) b = i+1 := by cases b <;> simp [used,slot] <;> omega
    rw [hu,hv, show m-i = k+1 by unfold k; omega]
    obtain ⟨v,hv,he⟩ := extend m c x k z
    rw [show m-(k+1) = i by unfold k; omega] at he
    refine ⟨_,he,?_,?_⟩
    · intro j _ hj
      exact Function.update_of_ne (show j ≠ i from fun e => (e ▸ hj : slot s b i < slot s b i).false) _ _
    intro j _ hj
    rw [(slot_inj hj).2, Function.update_self]
    exact hv
  have he : m-used s (t+1) b = m-used s t b := by
    by_contra hn
    refine h ⟨used s t b, ?_, ?_⟩ <;>
      cases b <;> simp only [used,slot,Bool.false_eq_true,ite_false,ite_true] at * <;> omega
  exact ⟨x,by rw [he],fun _ _ _ => rfl,fun i hi ht => (h ⟨i,hi,ht⟩).elim⟩

theorem weave (m s : ℕ) (c : X C → C) :
    ∃ x : Bool → X C, c (x false) = c (x true) ∧
      ∀ b d i j, i < m → j < m → slot s b i < slot s d j → Below (x b i) (x d j) := by
  have build (t : ℕ) : ∃ x : Bool → X C,
      front m c (m-used s t false) (x false) = front m c (m-used s t true) (x true) ∧
      ∀ b d i j, i < m → j < m → slot s b i < slot s d j → slot s d j < t →
        Below (x b i) (x d j) := by
    induction t with
    | zero => exact ⟨fun _ _ _ => 0, by simp [used], fun _ _ _ _ _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ t ih =>
      obtain ⟨x,hx,ho⟩ := ih
      obtain ⟨z,hz⟩ := bound x m
      choose y hy hold hnew using fun b => advance m s t b c (x b) z
      refine ⟨y, by rw [hy,hy,hx], ?_⟩
      intro b d i j hi hj hij hjt
      rw [hold b i hi (by omega)]
      rcases (show slot s d j < t ∨ slot s d j = t by omega) with h|h
      · rw [hold d j hj h]
        exact ho b d i j hi hj hij h
      exact (hz b i hi).trans (hnew d j hj h)
  obtain ⟨x,hx,ho⟩ := build (2*(m+s)+2)
  have hu (b : Bool) : m-used s (2*(m+s)+2) b = 0 := by cases b <;> simp [used] <;> omega
  rw [hu,hu] at hx
  refine ⟨x,hx,fun b d i j hi hj hij => ho b d i j hi hj hij ?_⟩
  cases d <;> simp [slot] <;> omega

end
end ContinuumStar

-- ==== from ContinuumStarTemplate.lean ====
/-!
A template with no countable coloring. A directed step shifts the
interlacing window by s or s+1 positions. An odd closed walk of at most
2s−1 steps cannot cancel the accumulated shift.
-/
namespace ContinuumStar
noncomputable section

universe u
abbrev V (C : Type u) := X C × P C
variable {C : Type u}

def span (s : ℕ) := (2*s+1)*(s+1)

def Rising (s : ℕ) (x : X C) : Prop :=
  ∀ i j, i < j → j ≤ span s → Below (x i) (x j)

structure Link (s : ℕ) (x y : X C) : Prop where
  left : Rising s x
  right : Rising s y
  start : Below (x 0) (y 0)
  lo : ∀ i ≤ span s, Below (x (i+s)) (y i)
  hi : ∀ i ≤ span s, Below (y i) (x (i+(s+1)))

theorem Link.asymm {s : ℕ} {x y : X C} (h : Link s x y) : ¬ Link s y x :=
  fun g => (h.start.trans g.start).ne rfl

theorem monochrome (s : ℕ) (c : X C → C) : ∃ x y, Link s x y ∧ c x = c y := by
  obtain ⟨x,he,ho⟩ := weave (span s+s+2) s c
  refine ⟨x false,x true,?_, he⟩
  refine ⟨fun i j hi hj => ?_, fun i j hi hj => ?_, ?_, fun i hi => ?_, fun i hi => ?_⟩
  · exact ho _ _ _ _ (by omega) (by omega) (by simp [slot]; omega)
  · exact ho _ _ _ _ (by omega) (by omega) (by simp [slot]; omega)
  · exact ho _ _ _ _ (by omega) (by omega) (by simp [slot])
  · exact ho _ _ _ _ (by omega) (by omega) (by simp [slot])
  exact ho _ _ _ _ (by omega) (by omega) (by simp [slot]; omega)

def graph (C : Type u) (s : ℕ) : SimpleGraph (V C) where
  Adj x y := Link s x.1 y.1 ∨ Link s y.1 x.1
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ h => by rcases h with h|h <;> exact h.start.ne rfl⟩

private def Weak (x y : P C) := x = y ∨ Below x y

private theorem before {x y z : P C} (h : Below x y) (g : Weak y z) : Weak x z := by
  rcases g with rfl|g
  · exact Or.inr h
  exact Or.inr (h.trans g)

private theorem after {x y z : P C} (h : Weak x y) (g : Below y z) : Weak x z := by
  rcases h with rfl|h
  · exact Or.inr g
  exact Or.inr (h.trans g)

private theorem impossible {x y : P C} (h : Weak x y) (g : Below y x) : False := by
  rcases h with rfl|h
  · exact g.ne rfl
  exact (h.trans g).ne rfl

variable {s : ℕ} {x y : V C}

private theorem shifts (p : (graph C s).Walk x y) :
    ∃ a b : ℕ, a+b = p.length ∧ ∀ i, i+p.length*(s+1) ≤ span s →
      Weak (x.1 (i+a*s)) (y.1 (i+b*(s+1))) ∧
      Weak (y.1 (i+b*s)) (x.1 (i+a*(s+1))) := by
  induction p with
  | nil => exact ⟨0,0,rfl,fun i _ => by simp only [zero_mul,add_zero]; exact ⟨.inl rfl,.inl rfl⟩⟩
  | @cons x y z h p ih =>
    obtain ⟨a,b,hab,hw⟩ := ih
    have ha : a*(s+1) ≤ p.length*(s+1) := Nat.mul_le_mul_right _ (by omega)
    have has : a*s ≤ a*(s+1) := Nat.mul_le_mul_left _ (by omega)
    rw [SimpleGraph.Walk.length_cons]
    rcases h with h|h
    · refine ⟨a+1,b,by omega,fun i hi => ?_⟩
      rw [Nat.add_mul, one_mul] at hi
      obtain ⟨hx,hy⟩ := hw i (by omega)
      rw [Nat.add_mul a 1 s, Nat.add_mul a 1 (s+1), one_mul, one_mul, ← add_assoc, ← add_assoc]
      exact ⟨before (h.lo _ (by omega)) hx, after hy (h.hi _ (by omega))⟩
    refine ⟨a,b+1,by omega,fun i hi => ?_⟩
    rw [Nat.add_mul, one_mul] at hi
    have hx := (hw (i+(s+1)) (by omega)).1
    have hy := (hw (i+s) (by omega)).2
    have hl := before (h.hi (i+a*s) (by omega)) (z:=z.1 (i+(s+1)+b*(s+1)))
      (by rwa [add_right_comm i (a*s) (s+1)])
    rw [add_right_comm i s (a*(s+1))] at hy
    have hr := after hy (h.lo (i+a*(s+1)) (by omega))
    constructor
    · rw [show i+(b+1)*(s+1) = i+(s+1)+b*(s+1) by rw [Nat.add_mul,one_mul]; omega]
      exact hl
    rw [show i+(b+1)*s = i+s+b*s by rw [Nat.add_mul,one_mul]; omega]
    exact hr

theorem no_odd_walk (p : (graph C s).Walk x x) {k : ℕ} (hk : k < s) :
    p.length ≠ 2*k+1 := by
  intro he
  obtain ⟨a,b,hab,hw⟩ := shifts p
  have hn : p.length*(s+1) ≤ span s := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨h1,h2⟩ := hw 0 (by omega)
  simp only [zero_add] at h1 h2
  have rise : Rising s x.1 := by
    cases p with
    | nil => simp at he
    | cons h _ => rcases h with h|h; exact h.left; exact h.right
  have step (a b : ℕ) (h : a+b = p.length) (hb : b < a)
      (w : Weak (x.1 (a*s)) (x.1 (b*(s+1)))) : False := by
    have hlt : b*(s+1) < a*s := by
      have hs := Nat.mul_le_mul_right s (show b+1 ≤ a by omega)
      rw [Nat.add_mul,one_mul] at hs
      rw [Nat.mul_add,mul_one]
      omega
    have hu : a*s ≤ span s := (Nat.mul_le_mul (by omega : a ≤ p.length)
      (by omega : s ≤ s+1)).trans hn
    exact impossible w (rise _ _ hlt hu)
  rcases (show b < a ∨ a < b by omega) with h|h
  · exact step a b hab h h1
  exact step b a (by omega) h h2

end
end ContinuumStar

-- ==== from ContinuumStarCodes.lean ====
/-!
Each potential center reserves one label it would like to miss. A vertex
in another fiber stores one representative of each color, together with
that representative's reserved label. A further coordinate provides as
many copies of each instruction as there are labels.
-/
namespace ContinuumStar
noncomputable section
open Cardinal
open scoped Classical

universe u
variable {C : Type u}

abbrev Code (C : Type u) := C → V C × P C

theorem palette_card (C : Type u) [Infinite C] : #(P C) = 2 ^ #C := by
  rw [P, mk_arrow, lift_uzero, mk_finset_of_infinite, mk_nat, lift_aleph0]
  refine le_antisymm ?_ (power_le_power_right ofNat_lt_aleph0.le)
  calc
    _ ≤ 𝔠 ^ #C := power_le_power_right aleph0_le_continuum
    _ = _ := by rw [← two_power_aleph0, ← power_mul, aleph0_mul_eq (aleph0_le_mk C)]

theorem vertex_card (C : Type u) [Infinite C] : #(V C) = 2 ^ #C := by
  rw [V, X, mk_prod, lift_id, lift_id, mk_arrow, lift_uzero, mk_nat, lift_aleph0,
    palette_card, ← power_mul, mul_aleph0_eq (aleph0_le_mk C)]
  exact mul_eq_self ((aleph0_le_mk C).trans (cantor _).le)

theorem sequences (C : Type u) [Infinite C] : Nonempty ((C → P C) ≃ P C) := by
  apply Cardinal.eq.mp
  rw [mk_arrow, lift_id, lift_id, palette_card, ← power_mul, mul_eq_self (aleph0_le_mk C)]

theorem codes (C : Type u) [Infinite C] : Nonempty ((Code C × P C) ≃ P C) := by
  apply Cardinal.eq.mp
  have h := (aleph0_le_mk C).trans (cantor _).le
  rw [mk_prod (Code C) (P C), lift_id, lift_id, Code, mk_arrow C (V C × P C), lift_id,
    lift_id, mk_prod (V C) (P C), lift_id, lift_id, vertex_card, palette_card]
  rw [mul_eq_self h, ← power_mul, mul_eq_self (aleph0_le_mk C), mul_eq_self h]

/-- A diagonal proof of the large fiber property, with no regularity
assumption on the continuum. -/
theorem many [Infinite C] (a : P C → C) :
    ∃ c, ∃ e : P C ↪ P C, ∀ p, a (e p) = c := by
  obtain ⟨f⟩ := sequences C
  have good : ∃ c, ∀ p : P C, ∃ x, a x = c ∧ f.symm x c = p := by
    by_contra! h
    choose g hg using h
    have hh := hg (a (f g)) (f g) rfl
    exact hh (by rw [f.symm_apply_apply])
  obtain ⟨c,hc⟩ := good
  choose e he he' using hc
  have h : Function.Injective e := by
    intro p q heq
    rw [← he' p, ← he' q, heq]
  exact ⟨c,⟨e,h⟩,he⟩

def request (f : Code C) (x : V C) : P C :=
  if h : ∃ i, (f i).1 = x then (f h.choose).2 else fun _ => 0

theorem request_at (g : C → V C) (r : V C → P C) (i : C) :
    request (fun j => (g j,r (g j))) (g i) = r (g i) := by
  have h : ∃ j, g j = g i := ⟨i,rfl⟩
  change (if h : ∃ j, g j = g i then r (g h.choose) else fun _ => 0) = _
  rw [dite_eq_left h, h.choose_spec]

variable (f : (Code C × P C) ≃ P C) (s : ℕ)

def direct (x y : V C) : P C :=
  if Link s x.1 y.1 then request (f.symm y.2).1 x
  else if Link s y.1 x.1 then request (f.symm x.2).1 y else fun _ => 0

def label : Sym2 (V C) → P C := Sym2.lift ⟨direct f s, by
  intro x y
  by_cases h : Link s x.1 y.1
  · simp only [direct, h, h.asymm, ite_true, ite_false]
  simp only [direct, h, ite_false]⟩

theorem read (x : V C) (y : X C) (g : Code C) (p : P C) (h : Link s x.1 y) :
    label f s s(x,(y,f (g,p))) = request g x := by
  rw [label, Sym2.lift_mk]
  change direct f s x (y,f (g,p)) = _
  simp [direct,h]

theorem profiles (s : ℕ) (a : V C → C) :
    ∃ y : X C, ∃ g : C → V C, ∀ p : P C,
      Link s (g (a (y,p))).1 y ∧ a (g (a (y,p))) = a (y,p) := by
  have good : ∃ y : X C, ∀ p : P C, ∃ x : V C, Link s x.1 y ∧ a x = a (y,p) := by
    by_contra! h
    choose b hb using h
    obtain ⟨x,y,hxy,he⟩ := monochrome s (fun x => a (x,b x))
    exact hb y (x,b x) hxy he
  obtain ⟨y,hy⟩ := good
  have hh (c : C) : ∃ x : V C, (∃ p, a (y,p) = c) → Link s x.1 y ∧ a x = c := by
    by_cases hc : ∃ p, a (y,p) = c
    · obtain ⟨p,rfl⟩ := hc
      obtain ⟨x,hx⟩ := hy p
      exact ⟨x,fun _ => hx⟩
    exact ⟨(y,fun _ => 0), fun h => (hc h).elim⟩
  choose g hg using hh
  exact ⟨y,g,fun p => hg _ ⟨p,rfl⟩⟩

end
end ContinuumStar

-- ==== from ContinuumStarProblemSix.lean ====
/-!
# Erdős–Galvin–Hajnal's continuum rainbow-star problem

For every finite odd-girth requirement we give a graph and one fixed
edge labeling. Some vertex sees every label in its own color, with as
many neighbors per label as there are vertices. The color type can be
any infinite type. The countable case gives Problem 6 without CH.
-/
namespace ContinuumStar
noncomputable section
open Cardinal
open scoped Classical

universe u

def Neighbors {C : Type u} (G : SimpleGraph (V C)) (l : Sym2 (V C) → P C)
    (a : V C → C) (x : V C) (b : P C) : Set (V C) :=
  {y | G.Adj x y ∧ a y = a x ∧ l s(x,y) = b}

theorem all_labels {C : Type u} [Infinite C] (f : (Code C × P C) ≃ P C)
    (s : ℕ) (a : V C → C) :
    ∃ x, ∀ b, #(Neighbors (graph C s) (label f s) a x b) = 2 ^ #C := by
  by_contra! h
  choose r hr using h
  obtain ⟨y,g,hg⟩ := profiles s a
  let z : Code C := fun c => (g c, r (g c))
  let v : P C → V C := fun p => (y,f (z,p))
  obtain ⟨c,e,he⟩ := many (fun p => a (v p))
  have hrep : Link s (g c).1 y ∧ a (g c) = c := by
    have hh := hg (f (z,e (fun _ => 0)))
    change Link s (g (a (v (e (fun _ => 0))))).1 y ∧
      a (g (a (v (e (fun _ => 0))))) = a (v (e (fun _ => 0))) at hh
    rwa [he] at hh
  let T := Neighbors (graph C s) (label f s) a (g c) (r (g c))
  have hm (p : P C) : v (e p) ∈ T := by
    refine ⟨Or.inl hrep.1, (he p).trans hrep.2.symm, ?_⟩
    exact (read f s (g c) y z (e p) hrep.1).trans (request_at g r c)
  let u := fun p => (⟨v (e p),hm p⟩ : T)
  have hi : Function.Injective u := by
    intro p q heq
    have hh : f (z,e p) = f (z,e q) := congrArg (fun t : T => t.val.2) heq
    exact e.injective (congrArg Prod.snd (f.injective hh))
  apply hr (g c)
  exact le_antisymm ((mk_set_le T).trans (vertex_card C).le)
    ((palette_card C).ge.trans (mk_le_of_injective hi))

/-- The same construction for every infinite color type C. -/
theorem arbitrary_infinite (C : Type u) [Infinite C] (n : ℕ) :
    ∃ (U L : Type u) (G : SimpleGraph U) (l : Sym2 U → L),
      #U = 2 ^ #C ∧ #L = 2 ^ #C ∧
      (∀ x (p : G.Walk x x) (k : ℕ), k ≤ n → p.length ≠ 2*k+1) ∧
      ∀ a : U → C, ∃ x, ∀ b : L,
        #({y | G.Adj x y ∧ a y = a x ∧ l s(x,y) = b} : Set U) = 2 ^ #C := by
  obtain ⟨f⟩ := codes C
  exact ⟨V C, P C, graph C (n+1), label f (n+1), vertex_card C, palette_card C,
    fun _ p _ hk => no_odd_walk p (Nat.lt_succ_of_le hk), all_labels f (n+1)⟩

/-- Problem 6 of Erdős, Galvin and Hajnal. Both the vertex set and the
palette have size continuum. The prohibition covers all closed odd walks
of the specified lengths, hence also all simple cycles of those lengths. -/
theorem problem_six (n : ℕ) :
    ∃ (U L : Type) (G : SimpleGraph U) (l : Sym2 U → L),
      #U = 𝔠 ∧ #L = 𝔠 ∧
      (∀ x (p : G.Walk x x) (k : ℕ), k ≤ n → p.length ≠ 2*k+1) ∧
      ∀ a : U → ℕ, ∃ x, ∀ b : L,
        #({y | G.Adj x y ∧ a y = a x ∧ l s(x,y) = b} : Set U) = 𝔠 := by
  simpa only [mk_nat, two_power_aleph0] using arbitrary_infinite ℕ n

end
end ContinuumStar

open Prove2MeContinuumRainbow

theorem solution (n : ℕ) (hn : 0 < n) :
    ∃ (G : SimpleGraph ℝ) (label : Sym2 ℝ → ℝ),
      (∀ i : ℕ, 1 ≤ i → i ≤ n → NoCycle G (2*i+1)) ∧
      RainbowStar (C := ℕ) G label := by
  obtain ⟨U, L, G, l, hU, hL, hwalk, hstar⟩ := ContinuumStar.problem_six n
  have hU' : Cardinal.mk U = Cardinal.mk ℝ := by rw [hU, Cardinal.mk_real]
  have hL' : Cardinal.mk L = Cardinal.mk ℝ := by rw [hL, Cardinal.mk_real]
  obtain ⟨eU⟩ := Cardinal.eq.mp hU'
  obtain ⟨eL⟩ := Cardinal.eq.mp hL'
  let G' : SimpleGraph ℝ := G.comap eU.symm
  let l' : Sym2 ℝ → ℝ := fun s => eL (l (Sym2.map eU.symm s))
  refine ⟨G', l', ?_, ?_⟩
  · intro i hi1 hi2 v p hp hlen
    let φ : G' →g G := SimpleGraph.Hom.comap eU.symm G
    have hφinj : Function.Injective φ := by
      intro x y h
      exact eU.symm.injective h
    have hc : (p.map φ).IsCycle := hp.map hφinj
    have hnot := hwalk (eU.symm v) (p.map φ) i hi2
    have hlen2 : (p.map φ).length = p.length := by simp
    exact hnot (hlen2.trans hlen)
  · intro color
    let a : U → ℕ := fun x => color (eU x)
    obtain ⟨x, hx⟩ := hstar a
    refine ⟨eU x, ?_⟩
    intro i
    let b : L := eL.symm i
    let S : Set U := {y | G.Adj x y ∧ a y = a x ∧ l s(x,y) = b}
    have hcard : Cardinal.mk S = Cardinal.continuum := hx b
    have hSne : S.Nonempty := by
      have hne : Cardinal.mk S ≠ 0 := by rw [hcard]; exact Cardinal.continuum_ne_zero
      have hn : Nonempty S := Cardinal.mk_ne_zero_iff.mp hne
      let y : S := Classical.choice hn
      exact ⟨y.1, y.2⟩
    obtain ⟨y, hy⟩ := hSne
    refine ⟨eU y, ?_, ?_, ?_⟩
    · change G.Adj (eU.symm (eU x)) (eU.symm (eU y))
      simpa using hy.1
    · simp [a, hy.2.1]
    · simp [l', b, hy.2.2]

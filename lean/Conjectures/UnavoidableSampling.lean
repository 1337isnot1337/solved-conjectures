import Conjectures.UnavoidablePruning
import Conjectures.UnavoidableTrimmed
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Sampling the dense tree and pruning collisions

A draw is represented by its action on real-valued tests. Uniform draws
on prefix fibers and independent draws of the child subtrees suffice.
-/

namespace UnavoidableSampling
open Finset UnavoidablePruning UnavoidablePrefixes
open scoped Classical
noncomputable section

variable {α β ι Ω : Type*} {m : ℕ}

structure Draw (α : Type*) where
  mean : (α → ℝ) → ℝ
  possible : α → Prop
  const : ∀ c, mean (fun _ => c) = c
  add : ∀ f g, mean (fun x => f x + g x) = mean f + mean g
  mono : ∀ f g, (∀ x, possible x → f x ≤ g x) → mean f ≤ mean g

namespace Draw

def pure (x : α) : Draw α where
  mean f := f x
  possible y := y = x
  const _ := rfl
  add _ _ := rfl
  mono _ _ h := h x rfl

def bind (p : Draw α) (q : α → Draw β) : Draw β where
  mean f := p.mean fun x => (q x).mean f
  possible y := ∃ x, p.possible x ∧ (q x).possible y
  const c := by simp only [Draw.const]
  add f g := by simp only [Draw.add]
  mono f g h := p.mono _ _ fun x hx => (q x).mono _ _ fun y hy => h y ⟨x,hx,hy⟩

def map (p : Draw α) (f : α → β) := p.bind fun x => pure (f x)

def uniform (A : Finset α) (x : α) : Draw α :=
  if h : A.Nonempty then
    { mean := fun f => (∑ y ∈ A, f y) / A.card
      possible := (· ∈ A)
      const := fun c => by
        have hn : (A.card:ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr h)).ne'
        rw [sum_const,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ hn]
      add := fun f g => by rw [sum_add_distrib,add_div]
      mono := fun f g hfg => div_le_div_of_nonneg_right (sum_le_sum hfg) (Nat.cast_nonneg _) }
  else pure x

theorem avg {A : Finset α} (h : A.Nonempty) (x : α) (f : α → ℝ) :
    (uniform A x).mean f = (∑ y ∈ A, f y) / A.card := by
  rw [uniform,dite_eq_left h]

theorem mem {A : Finset α} (h : A.Nonempty) {x y : α} :
    (uniform A x).possible y ↔ y ∈ A := by
  rw [uniform,dite_eq_left h]

theorem bound (p : Draw α) {f : α → ℝ} {u : ℝ} (h : ∀ a, p.possible a → f a ≤ u) :
    p.mean f ≤ u := (p.mono f (fun _ => u) h).trans_eq (p.const u)

theorem sum (p : Draw α) (s : Finset ι) (f : ι → α → ℝ) :
    p.mean (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, p.mean (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [p.const]
  | insert i s hi ih => simp only [sum_insert hi,p.add,ih]

def iid (p : Draw α) : (m : ℕ) → Draw (Fin m → α)
  | 0 => pure (fun i => Fin.elim0 i)
  | m+1 => p.bind fun x => (iid p m).map (Fin.cons (α := fun _ => α) x)

theorem component (p : Draw α) (m : ℕ) {a : Fin m → α} (h : (p.iid m).possible a) :
    ∀ i, p.possible (a i) := by
  induction m with
  | zero => exact fun i => Fin.elim0 i
  | succ m ih =>
    rw [iid] at h
    obtain ⟨x,hx,b,hb,rfl⟩ := h
    intro i
    cases i using Fin.cases with
    | zero => simpa using hx
    | succ i => simpa using ih hb i

theorem marginal (p : Draw α) (m : ℕ) (i : Fin m) (f : α → ℝ) :
    (p.iid m).mean (fun a => f (a i)) = p.mean f := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [iid]
    change p.mean (fun x => (p.iid m).mean (fun b => f (Fin.cons (α := fun _ => α) x b i))) = _
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero,Draw.const]
    | succ i => simp only [Fin.cons_succ,ih,Draw.const]

/-- Conditioning on one child leaves the law of any other child unchanged. -/
theorem pair (p : Draw α) {u : ℝ} {f : α → α → ℝ}
    (h : ∀ a, p.mean (f a) ≤ u) (h' : ∀ b, p.mean (fun a => f a b) ≤ u)
    (m : ℕ) (i j : Fin m) (hne : i ≠ j) :
    (p.iid m).mean (fun a => f (a i) (a j)) ≤ u := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [iid]
    change p.mean (fun x => (p.iid m).mean (fun b => f (Fin.cons (α := fun _ => α) x b i) (Fin.cons (α := fun _ => α) x b j))) ≤ _
    apply bound
    intro x _
    cases i using Fin.cases <;> cases j using Fin.cases
    · contradiction
    · simpa only [Fin.cons_zero,Fin.cons_succ,marginal] using h x
    · simp only [Fin.cons_zero,Fin.cons_succ]
      rw [marginal _ _ _ (fun a => f a x)]
      exact h' x
    · simp only [Fin.cons_succ]
      apply ih
      exact fun e => hne (congrArg Fin.succ e)

end Draw

variable {B : Finset α} {v : ℕ → α → Ω} {x : α} {k t : ℕ} {ms : List ℕ}

def prefixKey (v : ℕ → α → Ω) (k : ℕ) (x : α) : ℕ → Option Ω :=
  fun i => if i < k then some (v i x) else none

private theorem key_eq {y : α} :
    prefixKey v k x = prefixKey v k y ↔ ∀ i < k, v i x = v i y := by
  constructor
  · intro h i hi
    simpa [prefixKey,hi] using congrFun h i
  intro h
  funext i
  by_cases hi : i < k
  · simp [prefixKey,hi,h i hi]
  simp [prefixKey,hi]

def atNode (B : Finset α) (v : ℕ → α → Ω) (k : ℕ) (x : α) :=
  Draw.uniform (fiber B (prefixKey v k) x) x

private theorem nonempty (hx : x ∈ B) (v : ℕ → α → Ω) (k : ℕ) :
    (fiber B (prefixKey v k) x).Nonempty := ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩

private theorem at_mem (hx : x ∈ B) {y : α} :
    (atNode B v k x).possible y ↔ y ∈ B ∧ ∀ i < k, v i y = v i x := by
  rw [atNode,Draw.mem (nonempty hx v k),fiber,mem_filter,key_eq]

private theorem average_fibers (A : Finset α) (g : α → β) (f : α → ℝ) :
    ∑ y ∈ A, (Draw.uniform (fiber A g y) y).mean f = ∑ y ∈ A, f y := by
  have hm : ∀ y ∈ A, g y ∈ A.image g := fun y h => mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to hm,← sum_fiberwise_of_maps_to hm f]
  refine sum_congr rfl fun b hb => ?_
  let s := A.filter fun y => g y = b
  obtain ⟨a,ha,he⟩ := mem_image.mp hb
  have hs : s.Nonempty := ⟨a,mem_filter.mpr ⟨ha,he⟩⟩
  have hpos : (s.card:ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr hs)).ne'
  calc
    _ = ∑ _ ∈ s, ((∑ y ∈ s, f y) / s.card) := by
      refine sum_congr rfl fun y hy => ?_
      have e : fiber A g y = s := by rw [fiber,(mem_filter.mp hy).2]
      rw [e,Draw.avg hs]
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hpos]

private theorem tower (hx : x ∈ B) (v : ℕ → α → Ω) (k : ℕ) (f : α → ℝ) :
    (atNode B v k x).mean (fun y => (atNode B v (k+1) y).mean f) =
      (atNode B v k x).mean f := by
  let A := fiber B (prefixKey v k) x
  rw [atNode,Draw.avg (nonempty hx v k),Draw.avg (nonempty hx v k)]
  congr 1
  refine Eq.trans ?_ (average_fibers A (prefixKey v (k+1)) f)
  refine sum_congr rfl fun y hy => ?_
  have he : fiber B (prefixKey v (k+1)) y = fiber A (prefixKey v (k+1)) y := by
    ext z
    simp only [fiber,A,mem_filter,key_eq]
    have h := key_eq.mp (mem_filter.mp hy).2
    exact ⟨fun hz => ⟨⟨hz.1,fun i hi => (hz.2 i (by omega)).trans (h i hi)⟩,hz.2⟩,
      fun hz => ⟨hz.1.1,hz.2⟩⟩
  rw [atNode,he]

def tree (B : Finset α) (v : ℕ → α → Ω) :
    (ms : List ℕ) → ℕ → α → Draw (Leaf ms → α)
  | [],k,x => (atNode B v k x).map fun y => fun _ => y
  | m::ms,k,x =>
    (((atNode B v k x).bind (tree B v ms (k+1))).iid m).map
      fun a p => a p.1 p.2

def child (B : Finset α) (v : ℕ → α → Ω) (ms : List ℕ) (k : ℕ) (x : α) :=
  (atNode B v k x).bind (tree B v ms (k+1))

private theorem marginal (hx : x ∈ B) (v : ℕ → α → Ω) (ms : List ℕ)
    (k : ℕ) (p : Leaf ms) (f : α → ℝ) :
    (tree B v ms k x).mean (fun a => f (a p)) = (atNode B v k x).mean f := by
  induction ms generalizing k x with
  | nil => rw [tree]; rfl
  | cons m ms ih =>
    obtain ⟨i,p⟩ := p
    rw [tree]
    change ((child B v ms k x).iid m).mean (fun a => f (a i p)) = _
    rw [Draw.marginal (child B v ms k x) m i (fun b => f (b p))]
    change (atNode B v k x).mean (fun y =>
      (tree B v ms (k+1) y).mean (fun a => f (a p))) = _
    rw [← tower hx v k f]
    have ht (y : α) (hy : (atNode B v k x).possible y) :=
      ih ((at_mem hx).mp hy).1 (k+1) p
    exact le_antisymm ((atNode B v k x).mono _ _ fun y hy => (ht y hy).le)
      ((atNode B v k x).mono _ _ fun y hy => (ht y hy).ge)

private theorem child_marginal (hx : x ∈ B) (v : ℕ → α → Ω) (ms : List ℕ)
    (k : ℕ) (p : Leaf ms) (f : α → ℝ) :
    (child B v ms k x).mean (fun a => f (a p)) = (atNode B v k x).mean f := by
  have h := marginal hx v (1 :: ms) k (0,p) f
  rw [tree] at h
  change ((child B v ms k x).iid 1).mean (fun a => f (a 0 p)) = _ at h
  rwa [Draw.marginal (child B v ms k x) 1 0 (fun b => f (b p))] at h

private theorem valid (hx : x ∈ B) {a : Leaf ms → α}
    (ha : (tree B v ms k x).possible a) :
    (∀ p, a p ∈ B ∧ ∀ i < k, v i (a p) = v i x) ∧
    ∀ t < ms.length, ∀ p q, same ms (t+1) p q → v (k+t) (a p) = v (k+t) (a q) := by
  induction ms generalizing k x with
  | nil =>
    rw [tree] at ha
    obtain ⟨y,hy,rfl⟩ := ha
    exact ⟨fun _ => (at_mem hx).mp hy,by simp⟩
  | cons m ms ih =>
    rw [tree] at ha
    obtain ⟨b,hb,rfl⟩ := ha
    have step (j : Fin m) : ∃ y, (atNode B v k x).possible y ∧
        (tree B v ms (k+1) y).possible (b j) :=
      Draw.component _ _ hb j
    constructor
    · rintro ⟨i,p⟩
      obtain ⟨y,hy,hf⟩ := step i
      obtain ⟨hyB,he⟩ := (at_mem hx).mp hy
      obtain ⟨hp,hp'⟩ := (ih hyB hf).1 p
      exact ⟨hp,fun j hj => (hp' _ (by omega)).trans (he _ hj)⟩
    rintro t ht ⟨i,p⟩ ⟨j,q⟩ hs
    change i = j ∧ same ms t p q at hs
    obtain ⟨hij,hs⟩ := hs
    subst j
    obtain ⟨y,hy,hf⟩ := step i
    have h := ih ((at_mem hx).mp hy).1 hf
    cases t with
    | zero =>
      exact ((h.1 p).2 k (by omega)).trans ((h.1 q).2 k (by omega)).symm
    | succ t =>
      rw [show k+t.succ = (k+1)+t by omega]
      exact h.2 t (by simp at ht; exact ht) p q hs

private def mark (P : Prop) : ℝ := if P then 1 else 0

private theorem mark_nn (P : Prop) : 0 ≤ mark P := by
  unfold mark
  split <;> simp

private theorem union_bound (p : Draw α) (s : Finset ι) (P Q : α → Prop)
    (A : ι → α → Prop) (h : ∀ a, p.possible a → P a → Q a ∨ ∃ i ∈ s, A i a) :
    p.mean (fun a => mark (P a)) ≤ p.mean (fun a => mark (Q a)) +
      ∑ i ∈ s, p.mean (fun a => mark (A i a)) := by
  rw [← Draw.sum p s (fun i a => mark (A i a)),← p.add]
  refine p.mono _ _ fun a ha => ?_
  have hn := sum_nonneg (s := s) (f := fun i => mark (A i a)) fun _ _ => mark_nn _
  by_cases hp : P a
  · rcases h a ha hp with hq|⟨i,hi,he⟩
    · simp [mark,hp,hq]
    have hl := single_le_sum (f := fun j => mark (A j a)) (fun _ _ => mark_nn _) hi
    simpa only [mark,hp,he,ite_true] using hl.trans (le_add_of_nonneg_left (mark_nn (Q a)))
  rw [mark,ite_eq_right hp]
  exact add_nonneg (mark_nn _) hn

private theorem fiber_prob (hx : x ∈ B) (v : ℕ → α → Ω) (k : ℕ) (P : α → Prop) :
    (atNode B v k x).mean (fun a => mark (P a)) = conditional B (prefixKey v k) x P := by
  rw [atNode,Draw.avg (nonempty hx v k),conditional,card_filter]
  simp [mark]

private def reps : (ms : List ℕ) → ℕ → Leaf ms → Finset (Leaf ms)
  | [],_,p => {p}
  | _ :: _,0,p => {p}
  | m :: ms,t+1,p => (univ : Finset (Fin m)) ×ˢ reps ms t p.2

private theorem reps_card (ms : List ℕ) (t : ℕ) (p : Leaf ms) :
    (reps ms t p).card = (ms.take t).prod := by
  induction ms generalizing t with
  | nil => simp [reps]
  | cons m ms ih =>
    cases t with
    | zero => simp [reps]
    | succ t =>
      obtain ⟨i,p⟩ := p
      change ((univ : Finset (Fin m)) ×ˢ reps ms t p).card = _
      rw [card_product,card_univ,Fintype.card_fin,ih,List.take_succ_cons,List.prod_cons]

private theorem represented (ms : List ℕ) (t : ℕ) (p q : Leaf ms) :
    ∃ z ∈ reps ms t p, same ms t q z := by
  induction ms generalizing t with
  | nil => exact ⟨p,mem_singleton_self _,trivial⟩
  | cons m ms ih =>
    cases t with
    | zero => exact ⟨p,mem_singleton_self _,trivial⟩
    | succ t =>
      obtain ⟨i,p⟩ := p
      obtain ⟨j,q⟩ := q
      obtain ⟨z,hz,he⟩ := ih t p q
      exact ⟨(j,z),mem_product.mpr ⟨mem_univ _,hz⟩,rfl,he⟩

/-- For paths splitting at the next step, (m−1) times the product of
the next t branching numbers counts the competing nodes at that level. -/
def Budget (B : Finset α) (v : ℕ → α → Ω) (τ : ℝ) : List ℕ → ℕ → Prop
  | [],_ => True
  | m :: ms,k =>
    (∀ t ≤ ms.length, ∃ u : ℝ, (((m-1) * (ms.take t).prod:ℕ):ℝ) * u ≤ τ ∧
      ∀ x ∈ B, ∀ b, conditional B (prefixKey v k) x (fun y => v (k+t) y = b) ≤ u) ∧
    Budget B v τ ms (k+1)

private def hit (v : ℕ → α → Ω) (ms : List ℕ) (k t : ℕ) (p : Leaf ms)
    (a : Leaf ms → α) :=
  ∃ q, ¬ same ms t p q ∧ v (k+t-1) (a p) = v (k+t-1) (a q)

private theorem pair_bound (hx : x ∈ B) (i j : Fin m) (hne : i ≠ j)
    (p q : Leaf ms) {u : ℝ}
    (hu : ∀ b, conditional B (prefixKey v k) x (fun y => v (k+t) y = b) ≤ u) :
    ((child B v ms k x).iid m).mean
      (fun a => mark (v (k+t) (a i p) = v (k+t) (a j q))) ≤ u := by
  refine Draw.pair (child B v ms k x)
    (f := fun a b => mark (v (k+t) (a p) = v (k+t) (b q))) ?_ ?_ m i j hne
  · intro a
    let b := v (k+t) (a p)
    have he := child_marginal hx v ms k q (fun y => mark (v (k+t) y = b))
    rw [fiber_prob hx] at he
    have hf : (fun s : Leaf ms → α => mark (v (k+t) (a p) = v (k+t) (s q))) =
        (fun s => mark (v (k+t) (s q) = b)) := by
      funext s
      apply congrArg mark
      exact propext eq_comm
    rw [hf]
    exact he.le.trans (hu b)
  intro a
  have he := child_marginal hx v ms k p (fun y => mark (v (k+t) y = v (k+t) (a q)))
  rw [fiber_prob hx] at he
  exact he.le.trans (hu _)

private theorem same_zero (ms : List ℕ) (p q : Leaf ms) : same ms 0 p q := by
  cases ms <;> trivial

private theorem level {τ : ℝ} (hx : x ∈ B) (hb : Budget B v τ ms k)
    (ht : t ≤ ms.length) (p : Leaf ms) :
    (tree B v ms k x).mean (fun a => mark (hit v ms k t p a)) ≤ (t:ℝ)*τ := by
  induction t generalizing x k ms with
  | zero =>
    have h (a : Leaf ms → α) : ¬ hit v ms k 0 p a := fun ⟨q,hq,_⟩ => hq (same_zero ms p q)
    simp only [mark,ite_eq_right (h _),Draw.const,Nat.cast_zero,zero_mul,le_refl]
  | succ t ih =>
    cases ms with
    | nil => simp at ht
    | cons m ms =>
      obtain ⟨i,p⟩ := p
      have ht' : t ≤ ms.length := by simpa using ht
      rw [Budget] at hb
      obtain ⟨u,hu,hh⟩ := hb.1 t ht'
      let d := child B v ms k x
      let A := (univ.erase i) ×ˢ reps ms t p
      let P (a : Fin m → Leaf ms → α) :=
        hit v (m::ms) k (t+1) (i,p) (fun z => a z.1 z.2)
      let Q (a : Fin m → Leaf ms → α) := hit v ms (k+1) t p (a i)
      let R (z : Fin m × Leaf ms) (a : Fin m → Leaf ms → α) :=
        v (k+t) (a i p) = v (k+t) (a z.1 z.2)
      have hc : ∀ a, (d.iid m).possible a → P a → Q a ∨ ∃ z ∈ A, R z a := by
        intro a ha h
        obtain ⟨⟨j,q⟩,hne,he⟩ := h
        change ¬(i = j ∧ same ms t p q) at hne
        rw [show k+(t+1)-1 = k+t by omega] at he
        by_cases hij : i = j
        · subst j
          left
          refine ⟨q,fun h => hne ⟨rfl,h⟩,?_⟩
          rwa [show k+1+t-1 = k+t by omega]
        obtain ⟨z,hz,hs⟩ := represented ms t p q
        have hp : (tree B v (m::ms) k x).possible (fun z => a z.1 z.2) := by
          rw [tree]
          exact ⟨a,ha,rfl⟩
        have he' := (valid hx hp).2 t ht (j,q) (j,z) ⟨rfl,hs⟩
        exact Or.inr ⟨(j,z),mem_product.mpr ⟨mem_erase.mpr ⟨Ne.symm hij,mem_univ _⟩,hz⟩,
          he.trans he'⟩
      have h₁ : (d.iid m).mean (fun a => mark (Q a)) ≤ (t:ℝ)*τ := by
        unfold Q
        rw [Draw.marginal d m i (fun g => mark (hit v ms (k+1) t p g))]
        change (atNode B v k x).mean (fun y =>
          (tree B v ms (k+1) y).mean (fun g => mark (hit v ms (k+1) t p g))) ≤ _
        exact Draw.bound _ fun y hy => ih ((at_mem hx).mp hy).1 hb.2 ht' p
      have h₂ : ∑ z ∈ A, (d.iid m).mean (fun a => mark (R z a)) ≤ τ := by
        have hbnd : ∑ z ∈ A, (d.iid m).mean (fun a => mark (R z a)) ≤ ∑ _ ∈ A, u := by
          apply sum_le_sum
          intro z hz
          have hn := (mem_erase.mp (mem_product.mp hz).1).1
          exact pair_bound hx i z.1 hn.symm p z.2 (hh x hx)
        apply hbnd.trans
        rw [sum_const,nsmul_eq_mul]
        unfold A
        rw [card_product,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,reps_card]
        exact hu
      rw [tree]
      change (d.iid m).mean (fun a => mark (P a)) ≤ _
      apply (union_bound _ A P Q R hc).trans
      rw [Nat.cast_succ,add_mul,one_mul]
      exact add_le_add h₁ h₂

private theorem choose_small {N L : ℕ} (d : Draw α) (cost : α → ℕ) {a : ℝ}
    (hn : 0 < N) (hl : 0 < L) (ha : (L:ℝ)*a < 1)
    (h : d.mean (fun z => (cost z:ℝ)) ≤ N*a) :
    ∃ z, d.possible z ∧ L * cost z < N := by
  by_contra! hbad
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr hn
  have hL : (0:ℝ) < L := Nat.cast_pos.mpr hl
  have hle : (N:ℝ) / L ≤ d.mean (fun z => (cost z:ℝ)) := by
    refine (d.const _).symm.le.trans (d.mono _ _ fun z hz => ?_)
    rw [div_le_iff₀ hL,mul_comm]
    exact_mod_cast hbad z hz
  have ht := (div_le_iff₀ hL).mp (hle.trans h)
  linarith only [ht,mul_lt_mul_of_pos_left ha hN]

private def labels (v : ℕ → α → Ω) (a : Leaf ms → α) (k : ℕ) (p : Leaf ms) :=
  v (k-1) (a p)

private theorem leaf_risk {τ : ℝ} (hx : x ∈ B) (hτ : 0 ≤ τ)
    (hb : Budget B v τ ms 0) (p : Leaf ms) :
    (tree B v ms 0 x).mean (fun a => mark (collision ms (labels v a) p)) ≤
      (ms.length:ℝ)^2 * τ := by
  let d := tree B v ms 0 x
  have hu := union_bound d (Ioc 0 ms.length) (fun a => collision ms (labels v a) p)
    (fun _ => False) (fun t => hit v ms 0 t p) (by
      rintro a _ ⟨t,ht,hlt,q,he,hn⟩
      right
      refine ⟨t,mem_Ioc.mpr ⟨ht,hlt⟩,q,hn,?_⟩
      rw [zero_add]
      exact he)
  have hz : d.mean (fun _ => mark False) = 0 := by simp [mark,d.const]
  rw [hz,zero_add] at hu
  apply hu.trans
  calc
    _ ≤ ∑ _t ∈ Ioc 0 ms.length, (ms.length:ℝ)*τ := by
      refine sum_le_sum fun t ht => ?_
      have hl := (mem_Ioc.mp ht).2
      exact (level hx hb hl p).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hτ)
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero,sq,mul_assoc]

/-- The collision bound and pruning step. Each retained path is a member
of B. Its coordinate at depth j+1 identifies the corresponding node,
independently of the rest of the path. -/
theorem sampled (hB : B.Nonempty) (hn : 0 < ms.prod) {τ : ℝ} (hτ : 0 ≤ τ)
    (hb : Budget B v τ ms 0) (hcost : (2:ℝ)^ms.length * ((ms.length:ℝ)^2 * τ) < 1) :
    ∃ f : Leaf (ms.map half) → α, (∀ p, f p ∈ B) ∧
      ∀ j < ms.length, ∀ p q, v j (f p) = v j (f q) ↔ same (ms.map half) (j+1) p q := by
  obtain ⟨x,hx⟩ := hB
  let d := tree B v ms 0 x
  let count (a : Leaf ms → α) := badCount ms (collision ms (labels v a))
  have he (a : Leaf ms → α) :
      (count a:ℝ) = ∑ p, mark (collision ms (labels v a) p) := by
    unfold count
    rw [badCount,card_filter,Nat.cast_sum]
    apply sum_congr rfl
    intro p _
    unfold mark
    split <;> simp
  have hmean : d.mean (fun a => (count a:ℝ)) ≤ ms.prod * ((ms.length:ℝ)^2 * τ) := by
    simp_rw [he]
    rw [Draw.sum d univ (fun p a => mark (collision ms (labels v a) p))]
    have h := sum_le_sum (s := univ) fun p _ => leaf_risk hx hτ hb p
    rwa [sum_const,nsmul_eq_mul,card_univ,leaf_count] at h
  obtain ⟨a,ha,hgood⟩ := choose_small d count hn (show 0 < 2^ms.length by positivity)
    (by simpa using hcost) hmean
  obtain ⟨hh,hv⟩ := valid hx ha
  have hc : ∀ k, 0 < k → k ≤ ms.length → ∀ p q,
      same ms k p q → labels v a k p = labels v a k q := by
    rintro (_|j) hk hj p q h
    · omega
    simpa only [zero_add,labels,Nat.add_sub_cancel] using hv j hj p q h
  obtain ⟨g,hg⟩ := labelled_prune ms (labels v a) hc hgood
  exact ⟨fun p => a (embed ms g p),fun p => (hh _).1,fun j hj => hg (j+1) (by omega) hj⟩

/-- Count possible competitors at depth i+t+1 that first differ
from the fixed path at depth i+1. -/
def competitors : List ℕ → ℕ → ℕ → ℕ
  | [],_,_ => 0
  | m::ms,0,t => (m-1) * (ms.take t).prod
  | _::ms,i+1,t => competitors ms i t

private theorem budget_of_bounds {τ : ℝ}
    (h : ∀ i t, i+t < ms.length → ∃ u : ℝ, (competitors ms i t:ℝ) * u ≤ τ ∧
      ∀ x ∈ B, ∀ b, conditional B (prefixKey v (k+i)) x (fun y => v (k+i+t) y = b) ≤ u) :
    Budget B v τ ms k := by
  induction ms generalizing k with
  | nil => trivial
  | cons m ms ih =>
    rw [Budget]
    constructor
    · intro t ht
      simpa only [competitors,Nat.zero_add,Nat.add_zero] using h 0 t (by simp; omega)
    apply ih
    intro i t ht
    simpa only [competitors,show k+(i+1) = k+1+i by omega] using h (i+1) t (by simp; omega)

private def coord {r : ℕ} (hr : 0 < r) (π : Equiv.Perm (Fin r)) (j : ℕ)
    (x : Fin r → Ω) := x (π ⟨j % r,Nat.mod_lt j hr⟩)

private theorem coord_eq {r : ℕ} (hr : 0 < r) (π : Equiv.Perm (Fin r))
    (j : ℕ) (x : Fin r → Ω) (hj : j < r) : coord hr π j x = x (π ⟨j,hj⟩) := by
  simp only [coord,Nat.mod_eq_of_lt hj]

private theorem key_initial {r : ℕ} (hr : 0 < r) (π : Equiv.Perm (Fin r))
    (i : Fin r) (x y : Fin r → Ω) :
    prefixKey (coord hr π) i.val y = prefixKey (coord hr π) i.val x ↔
      initial π i y = initial π i x := by
  rw [key_eq]
  constructor
  · intro he
    funext j
    by_cases h : j < i
    · have hy := he j.val h
      rw [coord_eq hr π _ _ j.isLt,coord_eq hr π _ _ j.isLt] at hy
      simp [initial,h,hy]
    simp [initial,h]
  intro he j hj
  have hj' := hj.trans i.isLt
  rw [coord_eq hr π _ _ hj',coord_eq hr π _ _ hj']
  simpa [initial,show (⟨j,hj'⟩ : Fin r) < i from hj] using congrFun he ⟨j,hj'⟩

open UnavoidableDensity

def estimate (r n : ℕ) (d E : ℝ) (i j : ℕ) :=
  ((4*r*r.factorial:ℕ):ℝ) * (errorFactor r E *
    (n:ℝ)^(-(∑ p ∈ Ioc i (j+1),branch r (d/((r:ℝ)-1)) (1-d) p)))

/-- Combining (4) and the finite sampling argument. The numerical
hypothesis compares the number of competing nodes with the point bound
for the corresponding pair of depths. -/
theorem dense_sampling [Fintype Ω] {S : Finset (Fin ms.length → Ω)}
    {d E τ : ℝ} (hr : 2 ≤ ms.length) (hn : 0 < Fintype.card Ω) (hs : S.Nonempty)
    (hd : 0 < d) (hd' : d ≤ 1) (he : 0 ≤ E)
    (ht : Real.log ((Fintype.card Ω:ℝ)^ms.length / S.card) ≤ d * Real.log (Fintype.card Ω) + E)
    (hm : 0 < ms.prod) (hτ : 0 ≤ τ)
    (hc : ∀ i t, i+t < ms.length → (competitors ms i t:ℝ) *
      estimate ms.length (Fintype.card Ω) d E i (i+t) ≤ τ)
    (hcost : (2:ℝ)^ms.length * ((ms.length:ℝ)^2 * τ) < 1) :
    ∃ π : Equiv.Perm (Fin ms.length), ∃ f : Leaf (ms.map half) → (Fin ms.length → Ω),
      (∀ p, f p ∈ S) ∧ ∀ j : Fin ms.length, ∀ p q,
        f p (π j) = f q (π j) ↔ same (ms.map half) (j.val+1) p q := by
  obtain ⟨π,B,hb,hB,_,hπ⟩ := UnavoidableTrimmed.trimmed hr hn hs hd hd' he ht
  have hr' : 0 < ms.length := by omega
  have h : Budget B (coord hr' π) τ ms 0 := by
    apply budget_of_bounds
    intro i t hit
    refine ⟨_,hc i t hit,?_⟩
    intro x hx b
    rw [zero_add]
    have hi : i < ms.length := by omega
    have hf : fiber B (prefixKey (coord hr' π) i) x = fiber B (initial π ⟨i,hi⟩) x := by
      ext y
      simp only [fiber,mem_filter]
      exact and_congr Iff.rfl (key_initial hr' π ⟨i,hi⟩ x y)
    have hz := hπ x hx ⟨i,hi⟩ ⟨i+t,hit⟩ (Nat.le_add_right i t) b
    rw [conditional,hf]
    simp_rw [coord_eq hr' π _ _ hit]
    exact hz
  obtain ⟨f,hf,hf'⟩ := sampled hB hm hτ h hcost
  refine ⟨π,f,fun p => hb (hf p),fun j p q => ?_⟩
  simpa only [coord_eq hr' π _ _ j.isLt] using hf' j.val j.isLt p q

end
end UnavoidableSampling

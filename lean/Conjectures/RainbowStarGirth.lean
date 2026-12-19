-- Prove2me | solution 1 for Prove2MeRainbowStarGirth.four_cycle_required
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T20:59:21.92419+00:00
-- url     : https://prove2.me/submissions/110cf003-22d8-4a11-9275-f2e7a7b4a9c7
-- Apache-2.0. See lean/LICENSE-formalpedia.
-- https://github.com/prove2me/formalpedia/blob/9486ba4ce0ddd840ee9b40d13080bb2d2ff1913e/envs/0df444a/Solutions/hex_ad/hex_25/Sol_Prove2MeRainbowStarGirth_four_cycle_required.lean
-- Ported to Lean 4.35 with explicit imports and the repository mission
-- definitions from integrations/prove2me/Definitions/Def_Prove2MeRainbowStarGirth.lean (MIT).

import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Denumerable
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Push
import Mathlib.Tactic.Choose
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.ByContra

namespace Prove2MeRainbowStarGirth

def RainbowStar {V L C : Type} (G : SimpleGraph V) (label : Sym2 V → L) : Prop :=
  ∀ color : V → C, ∃ v, ∀ i : L,
    ∃ w, G.Adj v w ∧ color w = color v ∧ label s(v, w) = i

def NoCycle {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ v (p : G.Walk v v), p.IsCycle → p.length ≠ k

end Prove2MeRainbowStarGirth

namespace RSGSol

open Prove2MeRainbowStarGirth

variable {V : Type} (G : SimpleGraph V) (label : Sym2 V → ℕ) (e : V → ℕ)

/-- Some earlier vertex of colour `true` forbids its colour at `v`. -/
def forb (g : V → Bool × ℕ) (v : V) : Prop :=
  ∃ x, e x < e v ∧ G.Adj x v ∧ label s(x, v) = (g x).2 ∧ (g x).1 = true

/-- Labels that `v` must avoid. -/
def Lset (g : V → Bool × ℕ) (v : V) (a : Bool) : Set ℕ :=
  {j | ∃ x, e x < e v ∧ G.Adj v x ∧ (g x).1 = a ∧ label s(v, x) = j} ∪
  {j | ∃ u x, e v < e u ∧ e x < e v ∧ G.Adj v u ∧ G.Adj x u ∧ label s(x, u) = (g x).2 ∧
      (g x).1 ≠ a ∧ label s(v, u) = j}

open Classical in
noncomputable def step (v : V) (g : V → Bool × ℕ) : Bool × ℕ :=
  (if forb G label e g v then false else true,
    sInf (Lset G label e g v (if forb G label e g v then false else true))ᶜ)

noncomputable def D : V → Bool × ℕ :=
  (InvImage.wf e wellFounded_lt).fix
    (fun v F => step G label e v (fun x => if h : e x < e v then F x h else (true, 0)))

theorem D_eq (v : V) :
    D G label e v = step G label e v (fun x => if e x < e v then D G label e x else (true, 0)) := by
  rw [D, WellFounded.fix_eq]
  simp only [dite_eq_ite]

theorem forb_congr {g : V → Bool × ℕ} {v : V} (hg : ∀ x, e x < e v → g x = D G label e x) :
    forb G label e g v ↔ forb G label e (D G label e) v := by
  constructor
  · rintro ⟨x, hx, h1, h2, h3⟩; exact ⟨x, hx, h1, by rw [← hg x hx]; exact h2, by rw [← hg x hx]; exact h3⟩
  · rintro ⟨x, hx, h1, h2, h3⟩; exact ⟨x, hx, h1, by rw [hg x hx]; exact h2, by rw [hg x hx]; exact h3⟩

theorem Lset_congr {g : V → Bool × ℕ} {v : V} (a : Bool) (hg : ∀ x, e x < e v → g x = D G label e x) :
    Lset G label e g v a = Lset G label e (D G label e) v a := by
  ext j
  simp only [Lset, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨x, hx, h1, h2, h3⟩ | ⟨u, x, hu, hx, h1, h2, h3, h4, h5⟩)
    · exact Or.inl ⟨x, hx, h1, by rw [← hg x hx]; exact h2, h3⟩
    · exact Or.inr ⟨u, x, hu, hx, h1, h2, by rw [← hg x hx]; exact h3, by rw [← hg x hx]; exact h4, h5⟩
  · rintro (⟨x, hx, h1, h2, h3⟩ | ⟨u, x, hu, hx, h1, h2, h3, h4, h5⟩)
    · exact Or.inl ⟨x, hx, h1, by rw [hg x hx]; exact h2, h3⟩
    · exact Or.inr ⟨u, x, hu, hx, h1, h2, by rw [hg x hx]; exact h3, by rw [hg x hx]; exact h4, h5⟩

open Classical in
theorem D_fst (v : V) :
    (D G label e v).1 = if forb G label e (D G label e) v then false else true := by
  rw [D_eq, step]
  simp only
  rw [forb_congr G label e (fun x hx => by simp [hx])]

open Classical in
theorem D_snd (v : V) :
    (D G label e v).2 = sInf (Lset G label e (D G label e) v (D G label e v).1)ᶜ := by
  have h1 := D_fst G label e v
  rw [D_eq, step]
  simp only
  rw [forb_congr G label e (fun x hx => by simp [hx]),
    Lset_congr G label e _ (fun x hx => by simp [hx])]

theorem common_sub (hG : NoCycle G 4) {v x : V} (hxv : x ≠ v) :
    Set.Subsingleton {u | G.Adj v u ∧ G.Adj x u} := by
  rintro u1 ⟨h1, h2⟩ u2 ⟨h3, h4⟩
  by_contra hne
  let p : G.Walk v v :=
    SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2.symm
      (SimpleGraph.Walk.cons h4 (SimpleGraph.Walk.cons h3.symm SimpleGraph.Walk.nil)))
  apply hG v p _ rfl
  have a1 := G.ne_of_adj h1
  have a2 := G.ne_of_adj h2
  have a3 := G.ne_of_adj h3
  have a4 := G.ne_of_adj h4
  simp only [p, SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.isPath_def,
    SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, SimpleGraph.Walk.edges_cons,
    SimpleGraph.Walk.edges_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    Sym2.eq_iff]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals (try simp only [or_false, not_or])
  all_goals first
    | exact ⟨fun h => a2 h.symm, hne, fun h => a1 h.symm⟩
    | exact ⟨a4, hxv⟩
    | exact fun h => a3 h.symm
    | trivial
    | exact ⟨⟨fun h => a1 h.1, fun h => hxv h.1.symm⟩, ⟨fun h => hxv h.1.symm, fun h => a3 h.1⟩,
        fun h => a3 h.1, fun h => hne h.2⟩

theorem Lset_finite (hG : NoCycle G 4) (he : Function.Injective e) (g : V → Bool × ℕ) (v : V)
    (a : Bool) : (Lset G label e g v a).Finite := by
  have hE : {x | e x < e v}.Finite :=
    (Set.finite_Iio (e v)).preimage (he.injOn)
  have hU : (⋃ x ∈ {x | e x < e v}, {u | G.Adj v u ∧ G.Adj x u}).Finite :=
    hE.biUnion (fun x hx => (common_sub G hG (fun h => by
      subst h; exact lt_irrefl (e x) hx)).finite)
  refine ((hE.union hU).image (fun u => label s(v, u))).subset ?_
  rintro j (⟨x, hx, h1, -, rfl⟩ | ⟨u, x, -, hx, h1, h2, -, -, rfl⟩)
  · exact ⟨x, Or.inl hx, rfl⟩
  · exact ⟨u, Or.inr (Set.mem_biUnion hx ⟨h1, h2⟩), rfl⟩

theorem main (hG : NoCycle G 4) (he : Function.Injective e) :
    ¬ RainbowStar (C := Bool) G label := by
  classical
  intro h
  obtain ⟨v, hv⟩ := h (fun v => (D G label e v).1)
  have hmem : ∀ y, (D G label e y).2 ∉ Lset G label e (D G label e) y (D G label e y).1 := by
    intro y
    rw [D_snd]
    exact Nat.sInf_mem (Lset_finite G label e hG he _ y _).exists_notMem
  obtain ⟨w, hadj, hcol, hlab⟩ := hv (D G label e v).2
  rcases lt_trichotomy (e w) (e v) with hlt | heq | hgt
  · exact hmem v (by rw [← hlab]; exact Or.inl ⟨w, hlt, hadj, hcol, rfl⟩)
  · rw [he heq] at hadj; exact G.irrefl hadj
  · cases hA : (D G label e v).1 with
    | true =>
      have hf : forb G label e (D G label e) w := ⟨v, hgt, hadj, hlab, hA⟩
      have := D_fst G label e w
      rw [ite_eq_left hf, hcol, hA] at this
      exact Bool.noConfusion this
    | false =>
      have hfw := D_fst G label e w
      rw [hcol, hA] at hfw
      have hf : forb G label e (D G label e) w := by
        by_contra hn; rw [ite_eq_right hn] at hfw; exact Bool.noConfusion hfw
      obtain ⟨x, hx, hxw, hlx, hx1⟩ := hf
      rcases lt_trichotomy (e x) (e v) with hxv | hxv | hxv
      · exact hmem v (Or.inr ⟨w, x, hgt, hxv, hadj, hxw, hlx, by rw [hx1, hA]; decide, hlab⟩)
      · rw [he hxv, hA] at hx1; exact Bool.noConfusion hx1
      · exact hmem x (Or.inr ⟨w, v, hx, hxv, hxw, hadj, hlab, by rw [hA, hx1]; decide, hlx⟩)

end RSGSol

theorem Prove2MeRainbowStarGirth.four_cycle_required {V : Type} [Countable V] (G : SimpleGraph V)
    (hG : Prove2MeRainbowStarGirth.NoCycle G 4) (label : Sym2 V → ℕ) :
    ¬ Prove2MeRainbowStarGirth.RainbowStar (C := Bool) G label := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat V
  exact RSGSol.main G label e hG he

-- Prove2me | solution 1 for Prove2MeRainbowStarGirth.triangle_free_without_infinite_biclique
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T21:45:19.973652+00:00
-- url     : https://prove2.me/submissions/68d46f55-14c9-440a-a234-91ae317daeac
-- Apache-2.0. See lean/LICENSE-formalpedia.
-- https://github.com/prove2me/formalpedia/blob/9486ba4ce0ddd840ee9b40d13080bb2d2ff1913e/envs/0df444a/Solutions/hex_a4/hex_d1/Sol_Prove2MeRainbowStarGirth_triangle_free_without_infinite_biclique.lean
-- Ported to Lean 4.35 with explicit imports and the repository mission
-- definitions from integrations/prove2me/Definitions/Def_Prove2MeRainbowStarGirth.lean (MIT).

namespace RSBSol

open Prove2MeRainbowStarGirth Finset

def V : ℕ → Type
  | 0 => Unit
  | k + 1 => Fin (k * (k + 1) + 1) ⊕ ((Fin (k + 1) ↪ Fin (k * (k + 1) + 1)) × (Fin (k + 1) → ℕ) × V k)

def part : (k : ℕ) → V k → Fin (k + 1)
  | 0, _ => 0
  | k + 1, Sum.inl _ => Fin.last (k + 1)
  | k + 1, Sum.inr (_, _, x) => (part k x).castSucc

def Adj : (k : ℕ) → V k → V k → Prop
  | 0, _, _ => False
  | _ + 1, Sum.inl _, Sum.inl _ => False
  | k + 1, Sum.inl r, Sum.inr (t, _, x) => t (part k x) = r
  | k + 1, Sum.inr (t, _, x), Sum.inl r => t (part k x) = r
  | k + 1, Sum.inr (t, iv, x), Sum.inr (t', iv', y) => t = t' ∧ iv = iv' ∧ Adj k x y

def lab : (k : ℕ) → V k → V k → ℕ
  | 0, _, _ => 0
  | _ + 1, Sum.inl _, Sum.inl _ => 0
  | k + 1, Sum.inl _, Sum.inr (_, iv, x) => iv (part k x)
  | k + 1, Sum.inr (_, iv, x), Sum.inl _ => iv (part k x)
  | k + 1, Sum.inr (_, _, x), Sum.inr (_, _, y) => lab k x y

theorem adj_symm : ∀ k (x y : V k), Adj k x y → Adj k y x
  | 0, _, _, h => h
  | _ + 1, Sum.inl _, Sum.inl _, h => h
  | _ + 1, Sum.inl _, Sum.inr _, h => h
  | _ + 1, Sum.inr _, Sum.inl _, h => h
  | k + 1, Sum.inr (_, _, x), Sum.inr (_, _, y), h => ⟨h.1.symm, h.2.1.symm, adj_symm k x y h.2.2⟩

theorem adj_irrefl : ∀ k (x : V k), ¬ Adj k x x
  | 0, _, h => h
  | _ + 1, Sum.inl _, h => h
  | k + 1, Sum.inr (_, _, x), h => adj_irrefl k x h.2.2

theorem lab_symm : ∀ k (x y : V k), lab k x y = lab k y x
  | 0, _, _ => rfl
  | _ + 1, Sum.inl _, Sum.inl _ => rfl
  | _ + 1, Sum.inl _, Sum.inr _ => rfl
  | _ + 1, Sum.inr _, Sum.inl _ => rfl
  | k + 1, Sum.inr (_, _, x), Sum.inr (_, _, y) => lab_symm k x y

theorem part_ne : ∀ k (x y : V k), Adj k x y → part k x ≠ part k y
  | 0, _, _, h => h.elim
  | _ + 1, Sum.inl _, Sum.inl _, h => h.elim
  | k + 1, Sum.inl _, Sum.inr (_, _, y), _ => by
      simp only [part]; exact (Fin.castSucc_lt_last _).ne'
  | k + 1, Sum.inr (_, _, x), Sum.inl _, _ => by
      simp only [part]; exact (Fin.castSucc_lt_last _).ne
  | k + 1, Sum.inr (_, _, x), Sum.inr (_, _, y), h => by
      simp only [part]
      intro e
      exact part_ne k x y h.2.2 (Fin.castSucc_injective _ e)

theorem no_tri : ∀ k (x y z : V k), Adj k x y → Adj k y z → Adj k z x → False
  | 0, _, _, _, h, _, _ => h
  | _ + 1, Sum.inl _, Sum.inl _, _, h, _, _ => h
  | _ + 1, _, Sum.inl _, Sum.inl _, _, h, _ => h
  | _ + 1, Sum.inl _, _, Sum.inl _, _, _, h => h
  | k + 1, Sum.inl r, Sum.inr (t, _, y), Sum.inr (t', _, z), h1, h2, h3 => by
      simp only [Adj] at h1 h2 h3
      obtain ⟨rfl, -, h2⟩ := h2
      exact part_ne k y z h2 (t.injective (h1.trans h3.symm))
  | k + 1, Sum.inr (t, _, x), Sum.inl r, Sum.inr (t', _, z), h1, h2, h3 => by
      simp only [Adj] at h1 h2 h3
      obtain ⟨rfl, -, h3⟩ := h3
      exact part_ne k z x h3 (t'.injective (h2.trans h1.symm))
  | k + 1, Sum.inr (t, _, x), Sum.inr (t', _, y), Sum.inl r, h1, h2, h3 => by
      simp only [Adj] at h1 h2 h3
      obtain ⟨rfl, -, h1⟩ := h1
      exact part_ne k x y h1 (t.injective (h3.trans h2.symm))
  | k + 1, Sum.inr (_, _, x), Sum.inr (_, _, y), Sum.inr (_, _, z), h1, h2, h3 =>
      no_tri k x y z h1.2.2 h2.2.2 h3.2.2

theorem rainbow : ∀ k {C : Type} [DecidableEq C] (c : V k → C) (A : Finset C), A.card ≤ k →
    (∀ x, c x ∈ A) → ∃ v, ∀ i, ∃ w, Adj k v w ∧ c w = c v ∧ lab k v w = i
  | 0, _, _, c, A, hA, hc => by
      have : A = ∅ := Finset.card_eq_zero.1 (by omega)
      exact absurd (hc ()) (by rw [this]; simp)
  | k + 1, C, _, c, A, hA, hc => by
      classical
      obtain ⟨a, haA, hfib⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
        (s := (univ : Finset (Fin (k * (k + 1) + 1)))) (t := A) (n := k)
        (f := fun r => c (Sum.inl r)) (fun r _ => hc _)
        (by rw [card_univ, Fintype.card_fin]; nlinarith)
      set F := (univ : Finset (Fin (k * (k + 1) + 1))).filter (fun r => c (Sum.inl r) = a) with hF
      have hFc : k + 1 ≤ F.card := hfib
      set g := F.orderEmbOfFin rfl
      let t : Fin (k + 1) ↪ Fin (k * (k + 1) + 1) :=
        ⟨fun j => g (Fin.castLE hFc j), fun i j h => Fin.castLE_injective hFc (g.injective h)⟩
      have ht : ∀ j, c (Sum.inl (t j)) = a := fun j => by
        have := orderEmbOfFin_mem F rfl (Fin.castLE hFc j)
        exact (mem_filter.1 this).2
      by_cases hstar : ∃ j, ∀ i, ∃ w, Adj (k + 1) (Sum.inl (t j)) w ∧ c w = c (Sum.inl (t j)) ∧
          lab (k + 1) (Sum.inl (t j)) w = i
      · obtain ⟨j, hj⟩ := hstar
        exact ⟨_, hj⟩
      push Not at hstar
      choose iv hiv using hstar
      have hne : ∀ x : V k, c (Sum.inr (t, iv, x)) ≠ a := by
        intro x hx
        have h := hiv (part k x) (Sum.inr (t, iv, x)) rfl (by rw [hx, ht])
        exact h rfl
      obtain ⟨v, hv⟩ := rainbow k (fun x => c (Sum.inr (t, iv, x))) (A.erase a)
        (by rw [card_erase_of_mem haA]; omega)
        (fun x => mem_erase.2 ⟨hne x, hc _⟩)
      refine ⟨Sum.inr (t, iv, v), fun i => ?_⟩
      obtain ⟨w, hw1, hw2, hw3⟩ := hv i
      exact ⟨Sum.inr (t, iv, w), ⟨rfl, rfl, hw1⟩, hw2, hw3⟩

theorem nobic : ∀ k (A B : Set (V k)), A.Infinite → B.Infinite → ¬ (∀ x ∈ A, ∀ y ∈ B, Adj k x y)
  | 0, A, B, hA, hB, h => by
      obtain ⟨x, hx⟩ := hA.nonempty
      obtain ⟨y, hy⟩ := hB.nonempty
      exact h x hx y hy
  | k + 1, A, B, hA, hB, h => by
      have inf1 : ∀ S : Set (V (k + 1)), S.Infinite → {p | (Sum.inr p : V (k + 1)) ∈ S}.Infinite := by
        intro S hS hfin
        apply hS
        refine ((Set.finite_range (Sum.inl : Fin (k * (k + 1) + 1) → V (k + 1))).union
          (hfin.image Sum.inr)).subset ?_
        intro x hx
        rcases x with r | p
        · exact Or.inl ⟨r, rfl⟩
        · exact Or.inr ⟨p, hx, rfl⟩
      obtain ⟨⟨t0, iv0, x0⟩, hp0⟩ := (inf1 A hA).nonempty
      obtain ⟨⟨t1, iv1, y0⟩, hq0⟩ := (inf1 B hB).nonempty
      have h00 := h _ hp0 _ hq0
      obtain ⟨rfl, rfl, -⟩ := h00
      have inf2 : ∀ S : Set (V (k + 1)), {p | (Sum.inr p : V (k + 1)) ∈ S}.Infinite →
          (∀ p, (Sum.inr p : V (k + 1)) ∈ S → p.1 = t0 ∧ p.2.1 = iv0) →
          {x | (Sum.inr (t0, iv0, x) : V (k + 1)) ∈ S}.Infinite := by
        intro S hS hsame hfin
        apply hS
        refine (hfin.image (fun x => (t0, iv0, x))).subset ?_
        rintro ⟨t, iv, x⟩ hx
        obtain ⟨rfl, rfl⟩ := hsame _ hx
        exact ⟨x, hx, rfl⟩
      have hA2 := inf2 A (inf1 A hA) (fun p hp => by
        obtain ⟨h1, h2, -⟩ := h _ hp _ hq0; exact ⟨h1, h2⟩)
      have hB2 := inf2 B (inf1 B hB) (fun p hp => by
        obtain ⟨h1, h2, -⟩ := h _ hp0 _ hp; exact ⟨h1.symm, h2.symm⟩)
      exact nobic k _ _ hA2 hB2 (fun x hx y hy => (h _ hx _ hy).2.2)

theorem cV : ∀ k, Countable (V k)
  | 0 => inferInstanceAs (Countable Unit)
  | k + 1 => by
      have := cV k
      exact inferInstanceAs (Countable (Fin _ ⊕ ((Fin (k + 1) ↪ Fin (k * (k + 1) + 1)) × (Fin (k + 1) → ℕ) × V k)))

abbrev W := Σ k, V k

def UAdj : W → W → Prop
  | ⟨k, x⟩, ⟨k', y⟩ => ∃ h : k = k', Adj k' (h ▸ x) y

def ULab : W → W → ℕ
  | ⟨k, x⟩, ⟨k', y⟩ => if h : k = k' then lab k' (h ▸ x) y else 0

theorem ulab_symm (p q : W) : ULab p q = ULab q p := by
  obtain ⟨k, x⟩ := p
  obtain ⟨k', y⟩ := q
  by_cases h : k = k'
  · subst h; simp [ULab, lab_symm]
  · simp [ULab, h, Ne.symm h]

def UG : SimpleGraph W where
  Adj := UAdj
  symm := ⟨by
    rintro ⟨k, x⟩ ⟨k', y⟩ ⟨h, hh⟩
    subst h
    exact ⟨rfl, adj_symm _ _ _ hh⟩⟩
  loopless := ⟨by
    rintro ⟨k, x⟩ ⟨h, hh⟩
    exact adj_irrefl k x hh⟩

end RSBSol

open RSBSol in
theorem Prove2MeRainbowStarGirth.triangle_free_without_infinite_biclique :
    ∃ (G : SimpleGraph ℕ) (label : Sym2 ℕ → ℕ),
      Prove2MeRainbowStarGirth.NoCycle G 3 ∧
      (∀ k : ℕ, Prove2MeRainbowStarGirth.RainbowStar (C := Fin k) G label) ∧
      ¬ ∃ (a b : ℕ ↪ ℕ), ∀ i j, G.Adj (a i) (b j) := by
  classical
  have : ∀ k, Countable (V k) := cV
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat W
  let fE : W ↪ ℕ := ⟨f, hf⟩
  have : Nonempty W := ⟨⟨0, ()⟩⟩
  have hinv : ∀ p, Function.invFun f (f p) = p := Function.leftInverse_invFun hf
  let label : Sym2 ℕ → ℕ :=
    Sym2.lift ⟨fun m n => ULab (Function.invFun f m) (Function.invFun f n), fun m n => ulab_symm _ _⟩
  have hmapadj : ∀ p q, (UG.map fE).Adj (f p) (f q) ↔ UAdj p q := fun p q =>
    SimpleGraph.map_adj_apply (f := fE)
  have hpre : ∀ m n, (UG.map fE).Adj m n → ∃ p q, UAdj p q ∧ f p = m ∧ f q = n := by
    intro m n h
    obtain ⟨p, q, hpq, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).1 h
    exact ⟨p, q, hpq, rfl, rfl⟩
  refine ⟨UG.map fE, label, ?_, ?_, ?_⟩
  · intro v p _ hlen
    -- extract a triangle from a closed walk of length 3
    obtain ⟨a, b, h1, h2, h3⟩ : ∃ a b, (UG.map fE).Adj v a ∧ (UG.map fE).Adj a b ∧ (UG.map fE).Adj b v := by
      match p, hlen with
      | .cons h1 (.cons h2 (.cons h3 .nil)), _ => exact ⟨_, _, h1, h2, h3⟩
    obtain ⟨P, Q, hPQ, rfl, rfl⟩ := hpre _ _ h1
    obtain ⟨Q', R, hQR, hQ', rfl⟩ := hpre _ _ h2
    obtain ⟨R', P', hRP, hR', hP'⟩ := hpre _ _ h3
    rw [hf hQ'] at hQR
    rw [hf hR'] at hRP
    rw [hf hP'] at hRP
    obtain ⟨k, x⟩ := P
    obtain ⟨k', y⟩ := Q
    obtain ⟨k'', z⟩ := R
    obtain ⟨rfl, hxy⟩ := hPQ
    obtain ⟨rfl, hyz⟩ := hQR
    obtain ⟨_, hzx⟩ := hRP
    exact no_tri _ x y z hxy hyz hzx
  · intro k col
    obtain ⟨v, hv⟩ := rainbow k (fun x => col (f ⟨k, x⟩)) Finset.univ (by simp) (fun _ => Finset.mem_univ _)
    refine ⟨f ⟨k, v⟩, fun i => ?_⟩
    obtain ⟨w, hw1, hw2, hw3⟩ := hv i
    refine ⟨f ⟨k, w⟩, (hmapadj _ _).2 ⟨rfl, hw1⟩, hw2, ?_⟩
    show ULab (Function.invFun f (f ⟨k, v⟩)) (Function.invFun f (f ⟨k, w⟩)) = i
    rw [hinv, hinv]
    simp [ULab, hw3]
  · rintro ⟨a, b, hab⟩
    obtain ⟨⟨k, x0⟩, ⟨k', y0⟩, h00, ha0, hb0⟩ := hpre _ _ (hab 0 0)
    obtain ⟨rfl, -⟩ := h00
    have hxs : ∀ i, ∃ x : V k, f ⟨k, x⟩ = a i := by
      intro i
      obtain ⟨⟨k₁, x⟩, Q, hPQ, hP, hQ⟩ := hpre _ _ (hab i 0)
      rw [← hb0] at hQ
      rw [hf hQ] at hPQ
      obtain ⟨rfl, -⟩ := hPQ
      exact ⟨x, hP⟩
    have hys : ∀ j, ∃ y : V k, f ⟨k, y⟩ = b j := by
      intro j
      obtain ⟨P, ⟨k₁, y⟩, hPQ, hP, hQ⟩ := hpre _ _ (hab 0 j)
      rw [← ha0] at hP
      rw [hf hP] at hPQ
      obtain ⟨rfl, -⟩ := hPQ
      exact ⟨y, hQ⟩
    choose xs hxs using hxs
    choose ys hys using hys
    have injx : Function.Injective xs := fun i j h => a.injective (by rw [← hxs, ← hxs, h])
    have injy : Function.Injective ys := fun i j h => b.injective (by rw [← hys, ← hys, h])
    apply nobic k (Set.range xs) (Set.range ys) (Set.infinite_range_of_injective injx)
      (Set.infinite_range_of_injective injy)
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    have := hab i j
    rw [← hxs i, ← hys j] at this
    obtain ⟨_, h⟩ := (hmapadj _ _).1 this
    exact h

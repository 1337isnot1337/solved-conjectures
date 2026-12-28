import Conjectures.ListColourUniversal.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Graphs that are not 2-choosable

Lists of two colours along a path can transport a colour. With this we show that three kinds of
graphs are not 2-choosable: two cycles with exactly one common vertex, two disjoint cycles in a
connected graph, and two vertices that are joined by four internally disjoint paths of length at
least two. These cases are all that is needed from the theorem of Erdős, Rubin and Taylor.
-/

namespace ListColourUniversal

open Finset

variable {V : Type*} {G : SimpleGraph V}

/-- Along a path with ends `x` and `y` there are lists of size two that force the colour `b` at `y`
whenever the colour at `x` is not `a`. -/
lemma exists_force {x y : V} (w : G.Walk x y) (hw : w.IsPath) (a b : ℕ) (hab : a ≠ b ∨ x ≠ y) :
    ∃ L : V → Finset ℕ, (∀ v, #(L v) = 2) ∧ ∀ f : G.Coloring ℕ, (∀ v ∈ w.support, f v ∈ L v) →
      f x ≠ a → f y = b := by
  classical
  induction w generalizing a with
  | nil =>
    have hab : a ≠ b := by simpa using hab
    refine ⟨fun _ => {a, b}, fun _ => card_pair hab, fun f hf hfa => ?_⟩
    have := hf _ (List.mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at this
    exact this.resolve_left hfa
  | @cons x z y h w ih =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hw
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({a, b} : Finset ℕ)
    simp only [mem_insert, mem_singleton, not_or] at hc
    obtain ⟨L, hL, hLf⟩ := ih hw.1 c (Or.inl hc.2)
    refine ⟨Function.update L x {a, c}, fun v => ?_, fun f hf hfa => ?_⟩
    · rcases eq_or_ne v x with rfl | hne
      · simp [card_pair (Ne.symm hc.1)]
      · simp [hne, hL]
    · refine hLf f (fun v hv => ?_) ?_
      · have := hf v (by simp [hv])
        rwa [Function.update_of_ne (fun hvx : v = x => hw.2 (hvx ▸ hv))] at this
      · have := hf x (by simp)
        simp only [Function.update_self, mem_insert, mem_singleton] at this
        rw [← this.resolve_left hfa]
        exact (f.valid h).symm

/-- A path between two different neighbours of `p` can forbid a colour at `p`. -/
lemma exists_forbid {p u v : V} (w : G.Walk u v) (hw : w.IsPath) (huv : u ≠ v) (hu : G.Adj p u)
    (hv : G.Adj p v) (a : ℕ) :
    ∃ L : V → Finset ℕ, (∀ v, #(L v) = 2) ∧ ∀ f : G.Coloring ℕ, (∀ v ∈ w.support, f v ∈ L v) →
      f p ≠ a := by
  obtain ⟨L, hL, hLf⟩ := exists_force w hw a a (Or.inr huv)
  refine ⟨L, hL, fun f hf hpa => ?_⟩
  exact f.valid hv (hpa.trans (hLf f hf fun h => f.valid hu (hpa.trans h.symm)).symm)

/-- Lists on pairwise disjoint sets can be combined. -/
lemma exists_glue {ι : Type*} (S : ι → Set V) (hS : ∀ i j v, v ∈ S i → v ∈ S j → i = j)
    (L : ι → V → Finset ℕ) (hL : ∀ i v, #(L i v) = 2) :
    ∃ M : V → Finset ℕ, (∀ v, #(M v) = 2) ∧ ∀ i, ∀ v ∈ S i, M v = L i v := by
  classical
  refine ⟨fun v => if h : ∃ i, v ∈ S i then L h.choose v else range 2, fun v => ?_,
    fun i v hv => ?_⟩
  · beta_reduce
    split_ifs
    · exact hL _ _
    · simp
  · have h : ∃ i, v ∈ S i := ⟨i, hv⟩
    beta_reduce
    rw [dite_eq_left h, hS _ _ v h.choose_spec hv]

/-- Two cycles through `p` that are otherwise disjoint. -/
lemma not_choosable_of_two_loops {p u v u' v' : V} (w : G.Walk u v) (w' : G.Walk u' v')
    (hw : w.IsPath) (hw' : w'.IsPath) (huv : u ≠ v) (huv' : u' ≠ v') (hu : G.Adj p u)
    (hv : G.Adj p v) (hu' : G.Adj p u') (hv' : G.Adj p v') (hp : p ∉ w.support)
    (hp' : p ∉ w'.support) (hdisj : ∀ x ∈ w.support, x ∉ w'.support) : ¬ Choosable G 2 := by
  intro hG
  obtain ⟨L, hL, hLf⟩ := exists_forbid w hw huv hu hv 0
  obtain ⟨L', hL', hLf'⟩ := exists_forbid w' hw' huv' hu' hv' 1
  obtain ⟨M, hM, hMS⟩ := exists_glue ![{x | x ∈ w.support}, {x | x ∈ w'.support}, {p}]
    (fun i j x hi hj => by
      fin_cases i <;> fin_cases j <;> simp at hi hj ⊢
      · exact hdisj x hi hj
      · exact hp (hj ▸ hi)
      · exact hdisj x hj hi
      · exact hp' (hj ▸ hi)
      · exact hp (hi ▸ hj)
      · exact hp' (hi ▸ hj)) ![L, L', fun _ => {0, 1}] (fun i => by
      fin_cases i
      · exact hL
      · exact hL'
      · exact fun _ => rfl)
  obtain ⟨f, hf⟩ := hG M hM
  have h1 := hLf f fun x hx => by have := hf x; rwa [hMS 0 x hx] at this
  have h2 := hLf' f fun x hx => by have := hf x; rwa [hMS 1 x hx] at this
  have h3 := hf p
  rw [hMS 2 p rfl] at h3
  have h3 : f p = 0 ∨ f p = 1 := by simpa using h3
  exact h3.elim h1 h2

/-- Two disjoint cycles that are joined by a path. -/
lemma not_choosable_of_dumbbell {p u v p' u' v' z : V} (w : G.Walk u v) (w' : G.Walk u' v')
    (hw : w.IsPath) (hw' : w'.IsPath) (huv : u ≠ v) (huv' : u' ≠ v') (hu : G.Adj p u)
    (hv : G.Adj p v) (hu' : G.Adj p' u') (hv' : G.Adj p' v')
    (hp' : p' ∉ w'.support) (hp'w : p' ∉ w.support)
    (hdisj : ∀ x ∈ w.support, x ∉ w'.support) (hz : G.Adj p' z) (q : G.Walk z p) (hq : q.IsPath)
    (hqp' : p' ∉ q.support) (hqw : ∀ x ∈ q.support, x ∉ w.support)
    (hqw' : ∀ x ∈ q.support, x ∉ w'.support) : ¬ Choosable G 2 := by
  intro hG
  obtain ⟨L, hL, hLf⟩ := exists_forbid w hw huv hu hv 2
  obtain ⟨L', hL', hLf'⟩ := exists_forbid w' hw' huv' hu' hv' 0
  obtain ⟨N, hN, hNf⟩ := exists_force q hq 1 2 (Or.inl (by decide))
  obtain ⟨M, hM, hMS⟩ := exists_glue
    ![{x | x ∈ w.support}, {x | x ∈ w'.support}, {x | x ∈ q.support}, {p'}]
    (fun i j x hi hj => by
      fin_cases i <;> fin_cases j <;> simp at hi hj ⊢
      · exact hdisj x hi hj
      · exact hqw x hj hi
      · exact hp'w (hj ▸ hi)
      · exact hdisj x hj hi
      · exact hqw' x hj hi
      · exact hp' (hj ▸ hi)
      · exact hqw x hi hj
      · exact hqw' x hi hj
      · exact hqp' (hj ▸ hi)
      · exact hp'w (hi ▸ hj)
      · exact hp' (hi ▸ hj)
      · exact hqp' (hi ▸ hj)) ![L, L', N, fun _ => {0, 1}] (fun i => by
      fin_cases i
      · exact hL
      · exact hL'
      · exact hN
      · exact fun _ => rfl)
  obtain ⟨f, hf⟩ := hG M hM
  have h1 := hLf f fun x hx => by have := hf x; rwa [hMS 0 x hx] at this
  have h2 := hLf' f fun x hx => by have := hf x; rwa [hMS 1 x hx] at this
  have h3 := hf p'
  rw [hMS 3 p' rfl] at h3
  have h3 : f p' = 0 ∨ f p' = 1 := by simpa using h3
  refine h1 (hNf f (fun x hx => by have := hf x; rwa [hMS 2 x hx] at this) fun h4 => ?_)
  exact f.valid hz ((h3.resolve_left h2).trans h4.symm)

/-- Two vertices joined by four internally disjoint paths of length at least two. -/
lemma not_choosable_of_four_paths {p q : V} (hpq : p ≠ q) (s t : Fin 2 × Fin 2 → V)
    (w : ∀ i, G.Walk (s i) (t i)) (hw : ∀ i, (w i).IsPath) (hs : ∀ i, G.Adj p (s i))
    (ht : ∀ i, G.Adj q (t i)) (hp : ∀ i, p ∉ (w i).support) (hq : ∀ i, q ∉ (w i).support)
    (hdisj : ∀ i j x, x ∈ (w i).support → x ∈ (w j).support → i = j) : ¬ Choosable G 2 := by
  intro hG
  choose L hL hLf using fun i : Fin 2 × Fin 2 =>
    exists_force (w i) (hw i) (i.1 : ℕ) (i.2 + 2 : ℕ) (Or.inl (by have := i.1.2; omega))
  obtain ⟨M, hM, hMS⟩ := exists_glue
    (Sum.elim (fun i => {x | x ∈ (w i).support}) fun b : Bool => {if b then p else q})
    (fun i j x hi hj => by
      rcases i with i | i <;> rcases j with j | j
      · exact congrArg _ (hdisj i j x hi hj)
      · have hj : x = if j then p else q := hj
        subst hj
        cases j
        · exact absurd hi (hq i)
        · exact absurd hi (hp i)
      · have hi : x = if i then p else q := hi
        subst hi
        cases i
        · exact absurd hj (hq j)
        · exact absurd hj (hp j)
      · have hi : x = if i then p else q := hi
        have hj : x = if j then p else q := hj
        cases i <;> cases j
        · rfl
        · exact absurd (hj.symm.trans hi) hpq
        · exact absurd (hi.symm.trans hj) hpq
        · rfl)
    (Sum.elim L fun b _ => if b then {0, 1} else {2, 3})
    (fun i => by
      rcases i with i | i
      · exact hL i
      · cases i <;> exact fun _ => rfl)
  obtain ⟨f, hf⟩ := hG M hM
  have h1 := hf p
  rw [hMS (Sum.inr true) p rfl] at h1
  have h2 := hf q
  rw [hMS (Sum.inr false) q rfl] at h2
  have h1 : f p = 0 ∨ f p = 1 := by simpa using h1
  have h2 : f q = 2 ∨ f q = 3 := by simpa using h2
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, f p = i := h1.elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, f q = j + 2 := h2.elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
  have := hLf (i, j) f (fun x hx => by
    have := hf x
    rwa [hMS (Sum.inl (i, j)) x hx] at this) fun h => f.valid (hs (i, j)) (hi.trans h.symm)
  exact f.valid (ht (i, j)) (hj.trans this.symm)

/-- A cycle through `p` contains a path between two different neighbours of `p` that avoids `p`. -/
lemma exists_loop {p₀ p : V} (c : G.Walk p₀ p₀) (hc : c.IsCycle) (hp : p ∈ c.support) :
    ∃ (u v : V) (w : G.Walk u v), w.IsPath ∧ u ≠ v ∧ G.Adj p u ∧ G.Adj p v ∧ p ∉ w.support ∧
      ∀ x ∈ w.support, x ∈ c.support := by
  classical
  have hc' := hc.rotate hp
  have hsup : ∀ x ∈ (c.rotate p hp).support, x ∈ c.support := fun x hx =>
    (SimpleGraph.Walk.mem_support_rotate_iff _ _ _).1 hx
  generalize c.rotate p hp = C at hc' hsup
  cases C with
  | nil => exact absurd rfl hc'.ne_nil
  | @cons _ u _ h q =>
    rw [SimpleGraph.Walk.cons_isCycle_iff] at hc'
    obtain ⟨hq, he⟩ := hc'
    have hq' := hq.reverse
    have he' : s(p, u) ∉ q.reverse.edges := by simpa using he
    have hsup' : ∀ x ∈ q.reverse.support, x ∈ c.support := fun x hx => hsup x (by
      rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ (by simpa using hx))
    generalize q.reverse = Q at hq' he' hsup'
    cases Q with
    | nil => exact absurd h (G.loopless.irrefl _)
    | @cons _ v _ h' w =>
      rw [SimpleGraph.Walk.cons_isPath_iff] at hq'
      refine ⟨u, v, w.reverse, hq'.1.reverse, ?_, h, h', by simpa using hq'.2, fun x hx => ?_⟩
      · rintro rfl
        simp at he'
      · exact hsup' x (by
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ (by simpa using hx))

/-- In a connected 2-choosable graph every cycle meets every other cycle. -/
lemma cycles_meet (hG : Choosable G 2) (hconn : G.Connected) {p₀ : V} (c : G.Walk p₀ p₀)
    (hc : c.IsCycle) {q₀ : V} (c' : G.Walk q₀ q₀) (hc' : c'.IsCycle)
    (hdisj : ∀ x ∈ c.support, x ∉ c'.support) : False := by
  classical
  obtain ⟨⟨p', p⟩, hmem, hmin⟩ := exists_min_image (c'.support.toFinset ×ˢ c.support.toFinset)
    (fun q => G.dist q.1 q.2) ⟨(q₀, p₀), by simp⟩
  simp only [mem_product, List.mem_toFinset] at hmem hmin
  obtain ⟨hp', hp⟩ := hmem
  obtain ⟨u, v, w, hw, huv, hu, hv, hpw, hwc⟩ := exists_loop c hc hp
  obtain ⟨u', v', w', hw', huv', hu', hv', hpw', hwc'⟩ := exists_loop c' hc' hp'
  obtain ⟨q, hq, hql⟩ := hconn.exists_path_of_dist p' p
  cases q with
  | nil => exact hdisj _ hp hp'
  | @cons _ z _ hz q =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hq
    rw [SimpleGraph.Walk.length_cons] at hql
    refine not_choosable_of_dumbbell w w' hw hw' huv huv' hu hv hu' hv' hpw'
      (fun h => hdisj _ (hwc _ h) hp') (fun x hx hx' => hdisj x (hwc x hx) (hwc' x hx')) hz q hq.1
      hq.2 (fun x hx hxw => ?_) (fun x hx hxw => ?_) hG
    · have h1 := hmin (p', x) ⟨hp', hwc x hxw⟩
      have h2 := SimpleGraph.dist_le (SimpleGraph.Walk.cons hz (q.takeUntil x hx))
      have hxp : x ≠ p := fun h => hpw (h ▸ hxw)
      have h3 := q.length_takeUntil_lt_length hx hxp
      rw [SimpleGraph.Walk.length_cons] at h2
      simp only at h1
      omega
    · have h1 := hmin (x, p) ⟨hwc' x hxw, hp⟩
      have h2 := SimpleGraph.dist_le (q.dropUntil x hx)
      have h3 := q.length_dropUntil_le_length hx
      simp only at h1
      omega

end ListColourUniversal

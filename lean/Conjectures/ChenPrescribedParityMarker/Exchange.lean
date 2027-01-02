import Conjectures.ChenPrescribedParityMarker.OddPaths
import Conjectures.ChenPrescribedParityMarker.Colour

/-!
# Exchange arguments

A system of disjoint paths is chosen with the fewest steps that leave a given family of disjoint
paths.  A member of the family whose start is not used by the system is then disjoint from it.  This
is applied first to paths from the terminals and the handles, then to both of them and the rows.
-/

namespace ChenPrescribedParityMarker

variable {V : Type}

open Classical in
/-- The number of consecutive pairs of `l` that are not related by `com`. -/
noncomputable def cost (com : V → V → Prop) : List V → ℕ
  | a :: b :: l => (if com a b then 0 else 1) + cost com (b :: l)
  | _ => 0

lemma cost_append (com : V → V → Prop) (w : V) (l2 : List V) : ∀ l1 : List V,
    cost com (l1 ++ w :: l2) = cost com (l1 ++ [w]) + cost com (w :: l2) := by
  intro l1
  induction l1 with
  | nil => simp [cost]
  | cons a l1 ih =>
    cases l1 with
    | nil => simp [cost]
    | cons b l1 =>
      simp only [List.cons_append, cost] at ih ⊢
      rw [ih]; omega

lemma cost_zero (com : V → V → Prop) : ∀ l : List V, (∀ a ∈ l, ∀ b ∈ l, com a b) → cost com l = 0 := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    cases l with
    | nil => rfl
    | cons b l =>
      have h1 := ih (fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
      have h2 := h a (by simp) b (by simp)
      simp [cost, h1, h2]

lemma cost_pos (com : V → V → Prop) (S : Set V) (hS : ∀ a b, com a b → (a ∈ S ↔ b ∈ S)) :
    ∀ l : List V, ∀ a b : V, l.head? = some a → b ∈ l → ¬ (a ∈ S ↔ b ∈ S) → 0 < cost com l := by
  intro l
  induction l with
  | nil => intro a b h; simp at h
  | cons d l ih =>
    intro a b h hb hab
    have h : d = a := by simpa using h
    subst h
    cases l with
    | nil => simp at hb; subst hb; exact absurd Iff.rfl hab
    | cons x l =>
      by_cases hc : com d x
      · have hb' : b ∈ x :: l := by
          refine (List.mem_cons.mp hb).resolve_left ?_
          rintro rfl; exact hab Iff.rfl
        have := ih x b rfl hb' (fun h => hab ((hS d x hc).trans h))
        simp only [cost]; omega
      · simp only [cost, hc, ite_false]; omega

/-- A disjoint valid system of minimum cost avoids every path along which it could be improved. -/
lemma exchange {κ : Type} [Fintype κ] (valid : κ → List V → Prop) (co : List V → ℕ)
    (h0 : ∃ L : κ → List V, (∀ k, valid k (L k)) ∧ ∀ k k', k ≠ k' → ∀ v ∈ L k, v ∉ L k') :
    ∃ L : κ → List V, ((∀ k, valid k (L k)) ∧ ∀ k k', k ≠ k' → ∀ v ∈ L k, v ∉ L k') ∧
      ∀ Q : List V, (∀ k w q1 q2, Q = q1 ++ w :: q2 → w ∈ L k → (∀ v ∈ q1, ∀ k', v ∉ L k') →
        ∃ l', valid k l' ∧ (∀ v ∈ l', v ∈ L k ∨ v ∈ q1) ∧ co l' < co (L k)) →
        ∀ v ∈ Q, ∀ k, v ∉ L k := by
  classical
  let P : ℕ → Prop := fun n => ∃ L : κ → List V, ((∀ k, valid k (L k)) ∧
    ∀ k k', k ≠ k' → ∀ v ∈ L k, v ∉ L k') ∧ ∑ k, co (L k) = n
  have hP : ∃ n, P n := by
    obtain ⟨L, hL⟩ := h0
    exact ⟨_, L, hL, rfl⟩
  obtain ⟨L, hL, hn⟩ := Nat.find_spec hP
  refine ⟨L, hL, fun Q hQ => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨v, hv, k, hk⟩ := hcon
  obtain ⟨q1, w, q2, e, ⟨k, hw⟩, h1⟩ := first_hit {v | ∃ k, v ∈ L k} Q ⟨v, hv, k, hk⟩
  have h1' : ∀ v ∈ q1, ∀ k', v ∉ L k' := fun v hv k' hk' => h1 v hv ⟨k', hk'⟩
  obtain ⟨l', a1, a2, a3⟩ := hQ k w q1 q2 e hw h1'
  refine Nat.find_min hP (m := ∑ j, co (Function.update L k l' j)) ?_
    ⟨Function.update L k l', ⟨?_, ?_⟩, rfl⟩
  · rw [← hn]
    refine Finset.sum_lt_sum ?_ ⟨k, Finset.mem_univ _, by simpa using a3⟩
    intro j _
    by_cases hj : j = k
    · subst hj; simpa using a3.le
    · simp [hj]
  · intro j
    by_cases hj : j = k
    · subst hj; simpa using a1
    · simpa [hj] using hL.1 j
  · intro i j hij v hv hv'
    by_cases hi : i = k
    · subst hi
      have hj : j ≠ i := hij.symm
      simp only [Function.update_self, Function.update_of_ne hj] at hv hv'
      rcases a2 v hv with h | h
      · exact hL.2 i j hij v h hv'
      · exact h1' v h j hv'
    · simp only [Function.update_of_ne hi] at hv
      by_cases hj : j = k
      · subst hj
        simp only [Function.update_self] at hv'
        rcases a2 v hv' with h | h
        · exact hL.2 i j hij v hv h
        · exact h1' v h i hv
      · simp only [Function.update_of_ne hj] at hv'
        exact hL.2 i j hij v hv hv'

/-- A path from `x` to its only vertex in `Po`. -/
def Arm (G : SimpleGraph V) (Po : Set V) (x : V) (l : List V) : Prop :=
  ∃ p, LP G l x p ∧ p ∈ Po ∧ ∀ v ∈ l, v ∈ Po → v = p

/-- A path of odd label between two vertices of `Po`, with no other vertices in `Po`. -/
def Handle (G : SimpleGraph V) (c : V → Bool) (Po : Set V) (l : List V) : Prop :=
  ∃ a b, a ∈ Po ∧ b ∈ Po ∧ a ≠ b ∧ LP G l a b ∧ lab c l a b = 1 ∧ ∀ v ∈ l, v ∈ Po → v = a ∨ v = b

/-- Replace the tail of an arm after `w` by a path to another vertex of `Po`. -/
lemma Arm.reroute {G : SimpleGraph V} {Po : Set V} {x a : V} {l q1 q2 : List V} {w b : V}
    (h : Arm G Po x l) (hw : w ∈ l) (hwP : w ∉ Po) (hQ : LP G (q1 ++ w :: q2) a b) (ha : a ∈ Po)
    (hq : ∀ v ∈ q1, v ∈ Po → v = a) (hq1 : ∀ v ∈ q1, v ∉ l) (com : V → V → Prop)
    (hz : ∀ v ∈ q1 ++ [w], ∀ v' ∈ q1 ++ [w], com v v') (S : Set V)
    (hS : ∀ a b, com a b → (a ∈ S ↔ b ∈ S)) (hwS : w ∈ S) (hlS : ∀ v ∈ l, v ∈ Po → v ∉ S) :
    ∃ l', Arm G Po x l' ∧ (∀ v ∈ l', v ∈ l ∨ v ∈ q1) ∧ cost com l' < cost com l := by
  obtain ⟨p, hl, hp, hlP⟩ := h
  obtain ⟨u1, u2, rfl⟩ := List.append_of_mem hw
  have h1 := hQ.left.rev
  have h1 : LP G (w :: q1.reverse) w a := by simpa using h1
  have hpu : p ∈ u2 := by
    have := hl.right.end_mem
    refine (List.mem_cons.mp this).resolve_left ?_
    rintro rfl; exact hwP hp
  refine ⟨u1 ++ w :: q1.reverse, ⟨a, LP.join hl.left h1 ?_, ha, ?_⟩, ?_, ?_⟩
  · intro v hv hv'
    exact hq1 v (by simpa using hv') (by simp [hv])
  · intro v hv hvP
    simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hv
    rcases hv with hv | rfl | hv
    · have := hlP v (by simp [hv]) hvP
      subst this
      exact absurd rfl ((List.nodup_append.mp hl.1).2.2 v hv v (by simp [hpu]))
    · exact absurd hvP hwP
    · exact hq v hv hvP
  · intro v hv
    simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hv ⊢
    tauto
  · rw [cost_append com w u2, cost_append com w q1.reverse]
    have e1 : cost com (w :: q1.reverse) = 0 := by
      apply cost_zero
      intro v hv v' hv'
      refine hz v ?_ v' ?_
      · simp at hv ⊢; tauto
      · simp at hv' ⊢; tauto
    have e2 := cost_pos com S hS (w :: u2) w p rfl (by simp [hpu])
      (fun h => hlS p (by simp [hpu]) hp (h.mp hwS))
    omega

/-- Arms can be chosen so that they avoid `t` handles. -/
lemma arms_and_handles {α : Type} [Fintype α] [DecidableEq V] {G : SimpleGraph V} {c : V → Bool}
    {Po : Finset V} (s : α → V)
    (h0 : ∃ L : α → List V, (∀ k, Arm G Po (s k) (L k)) ∧ ∀ k k', k ≠ k' → ∀ v ∈ L k, v ∉ L k')
    (R : Finset V) (F : Finset (List V)) (hF : OddFam G c R Po F) (t : ℕ)
    (hc : Fintype.card α + t ≤ F.card) :
    ∃ L : α → List V, (∀ k, Arm G Po (s k) (L k)) ∧ (∀ k k', k ≠ k' → ∀ v ∈ L k, v ∉ L k') ∧
      ∃ F' ⊆ F, F'.card = t ∧ ∀ H ∈ F', ∀ v ∈ H, ∀ k, v ∉ L k := by
  classical
  let com : V → V → Prop := fun a b => ∃ H ∈ F, a ∈ H ∧ b ∈ H
  obtain ⟨L, ⟨hL, hLd⟩, hmin⟩ := exchange (fun k => Arm G Po (s k)) (cost com) h0
  have hcom : ∀ H ∈ F, ∀ a b, com a b → (a ∈ {v | v ∈ H} ↔ b ∈ {v | v ∈ H}) := by
    rintro H hH a b ⟨H', hH', ha, hb⟩
    by_cases e : H = H'
    · subst e; exact ⟨fun _ => hb, fun _ => ha⟩
    · exact ⟨fun h => absurd ha (hF.2 H hH H' hH' e a h), fun h => absurd hb (hF.2 H hH H' hH' e b h)⟩
  have key : ∀ H ∈ F, (∃ v ∈ H, ∃ k, v ∈ L k) → ∃ v ∈ H, v ∈ Po ∧ ∃ k, v ∈ L k := by
    intro H hH hv
    by_contra hcon
    push Not at hcon
    obtain ⟨a, b, ha, hb, hab, hl, _, _, hport⟩ := hF.1 H hH
    obtain ⟨v, hv, k, hk⟩ := hv
    refine hmin H ?_ v hv k hk
    intro k w q1 q2 e hw hq
    have hwH : w ∈ H := by rw [e]; simp
    have hq1H : ∀ v ∈ q1, v ∈ H := fun v hv => by rw [e]; simp [hv]
    have hbq : b ∈ w :: q2 := (show LP G (q1 ++ w :: q2) a b from e ▸ hl).right.end_mem
    refine (hL k).reroute hw (fun h => hcon w hwH h k hw) (e ▸ hl) ha ?_ (fun v hv => hq v hv k) com
      ?_ {v | v ∈ H} (hcom H hH) hwH (fun v hv hvP hvH => hcon v hvH hvP k hv)
    · intro v hv hvP
      refine (hport v (hq1H v hv) hvP).resolve_right ?_
      rintro rfl
      have hn := hl.1
      rw [e] at hn
      exact (List.nodup_append.mp hn).2.2 v hv v hbq rfl
    · intro v hv v' hv'
      refine ⟨H, hH, ?_, ?_⟩
      · rcases List.mem_append.mp hv with h | h
        · exact hq1H v h
        · rw [List.mem_singleton.mp h]; exact hwH
      · rcases List.mem_append.mp hv' with h | h
        · exact hq1H v' h
        · rw [List.mem_singleton.mp h]; exact hwH
  have hend : ∀ k, ∃ p, ∀ v ∈ L k, v ∈ Po → v = p := by
    intro k; obtain ⟨p, _, _, h⟩ := hL k; exact ⟨p, h⟩
  choose en hen using hend
  have hbad : (F.filter (fun H => ∃ v ∈ H, ∃ k, v ∈ L k)).card ≤ Fintype.card α := by
    refine le_trans (card_hit (Finset.univ.image en) (fun H : List V => {v | v ∈ H}) _ ?_ ?_)
      (Finset.card_image_le.trans (by simp))
    · intro H hH H' hH' hne
      exact Set.disjoint_left.mpr (hF.2 H (Finset.mem_filter.mp hH).1 H' (Finset.mem_filter.mp hH').1 hne)
    · intro H hH
      obtain ⟨hH, h⟩ := Finset.mem_filter.mp hH
      obtain ⟨v, hv, hvP, k, hk⟩ := key H hH h
      exact ⟨v, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, (hen k v hk hvP).symm⟩, hv⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := F) (fun H => ∃ v ∈ H, ∃ k, v ∈ L k)
  obtain ⟨F', hF', hF'c⟩ := Finset.exists_subset_card_eq
    (show t ≤ (F.filter (fun H => ¬ ∃ v ∈ H, ∃ k, v ∈ L k)).card by omega)
  refine ⟨L, hL, hLd, F', hF'.trans (Finset.filter_subset _ _), hF'c, ?_⟩
  intro H hH v hv k hk
  exact (Finset.mem_filter.mp (hF' hH)).2 ⟨v, hv, k, hk⟩

lemma bic_lab {G : SimpleGraph V} {c : V → Bool} : ∀ (l : List V) (a b : V), LP (Bic G c) l a b →
    lab c l a b = 0 := by
  intro l
  induction l with
  | nil => intro a b h; simp [LP] at h
  | cons d l ih =>
    intro a b h
    have hd : d = a := by simpa using h.2.2.1
    subst hd
    cases l with
    | nil =>
      have : d = b := by simpa using h.2.2.2
      subst this
      simp [lab]; omega
    | cons x l =>
      have h1 := (List.isChain_cons_cons.mp h.2.1).1
      have h2 := ih x b (LP.right (l1 := [d]) h)
      have h3 := h1.2
      simp only [lab, List.length_cons] at h2 ⊢
      revert h2 h3
      cases c d <;> cases c x <;> simp; omega

lemma bic_lp {G : SimpleGraph V} {c : V → Bool} {l : List V} {a b : V} (h : LP (Bic G c) l a b) :
    LP G l a b := ⟨h.1, h.2.1.imp (fun _ _ h => h.1), h.2.2⟩

/-- Replace a part of a handle by a path of even label to another vertex of `Po`. -/
lemma Handle.reroute {G : SimpleGraph V} {c : V → Bool} {Po : Set V} {a : V} {l q1 q2 : List V}
    {w b : V} (h : Handle G c Po l) (hw : w ∈ l) (hwP : w ∉ Po)
    (hQ : LP (Bic G c) (q1 ++ w :: q2) a b) (ha : a ∈ Po) (haq : a ∈ q1)
    (hq : ∀ v ∈ q1, v ∈ Po → v = a) (hq1 : ∀ v ∈ q1, v ∉ l) (com : V → V → Prop)
    (hz : ∀ v ∈ q1 ++ [w], ∀ v' ∈ q1 ++ [w], com v v') (S : Set V)
    (hS : ∀ a b, com a b → (a ∈ S ↔ b ∈ S)) (hwS : w ∈ S) (hlS : ∀ v ∈ l, v ∈ Po → v ∉ S) :
    ∃ l', Handle G c Po l' ∧ (∀ v ∈ l', v ∈ l ∨ v ∈ q1) ∧ cost com l' < cost com l := by
  obtain ⟨x, y, hx, hy, hxy, hl, hlab, hlP⟩ := h
  have hxl := hl.start_mem
  have hyl := hl.end_mem
  have hax : a ≠ x := fun e => hq1 a haq (e ▸ hxl)
  have hay : a ≠ y := fun e => hq1 a haq (e ▸ hyl)
  obtain ⟨u1, u2, rfl⟩ := List.append_of_mem hw
  have b1 := bic_lab _ _ _ hQ.left
  have g1 := bic_lp hQ.left
  have h1 : LP G (w :: q1.reverse) w a := by simpa using g1.rev
  have hyu : y ∈ u2 := by
    have := hl.right.end_mem
    refine (List.mem_cons.mp this).resolve_left ?_
    rintro rfl; exact hwP hy
  have hxu : x ∈ u1 := by
    have := hl.left.start_mem
    rcases List.mem_append.mp this with h | h
    · exact h
    · rw [List.mem_singleton] at h; subst h; exact absurd hx hwP
  have hnd := (List.nodup_append.mp hl.1).2.2
  have ecom : ∀ r : List V, (∀ v ∈ r, v ∈ q1 ++ [w]) → cost com r = 0 := fun r hr =>
    cost_zero com r (fun v hv v' hv' => hz v (hr v hv) v' (hr v' hv'))
  by_cases hpar : lab c (u1 ++ [w]) x w = 1
  · refine ⟨u1 ++ w :: q1.reverse, ⟨x, a, hx, ha, hax.symm, LP.join hl.left h1 ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro v hv hv'
      exact hq1 v (by simpa using hv') (by simp [hv])
    · simp only [lab, List.length_append, List.length_cons, List.length_nil,
        List.length_reverse] at b1 hpar ⊢
      omega
    · intro v hv hvP
      simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hv
      rcases hv with hv | rfl | hv
      · refine Or.inl ((hlP v (by simp [hv]) hvP).resolve_right ?_)
        rintro rfl; exact hnd v hv v (by simp [hyu]) rfl
      · exact absurd hvP hwP
      · exact Or.inr (hq v hv hvP)
    · intro v hv
      simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hv ⊢
      tauto
    · rw [cost_append com w u2, cost_append com w q1.reverse,
        ecom (w :: q1.reverse) (by intro v; simp; tauto)]
      have e2 := cost_pos com S hS (w :: u2) w y rfl (by simp [hyu])
        (fun h => hlS y (by simp [hyu]) hy (h.mp hwS))
      omega
  · refine ⟨q1 ++ w :: u2, ⟨a, y, ha, hy, hay, LP.join g1 hl.right ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro v hv hv'
      exact hq1 v hv (by simp [hv'])
    · simp only [lab, List.length_append, List.length_cons, List.length_nil] at b1 hpar hlab ⊢
      omega
    · intro v hv hvP
      simp only [List.mem_append, List.mem_cons] at hv
      rcases hv with hv | rfl | hv
      · exact Or.inl (hq v hv hvP)
      · exact absurd hvP hwP
      · refine Or.inr ((hlP v (by simp [hv]) hvP).resolve_left ?_)
        rintro rfl; exact hnd v hxu v (by simp [hv]) rfl
    · intro v hv
      simp only [List.mem_append, List.mem_cons] at hv ⊢
      tauto
    · rw [cost_append com w u2 u1, cost_append com w u2 q1, ecom (q1 ++ [w]) (fun v h => h)]
      have e2 := cost_pos com S hS (u1 ++ [w]) x w hl.left.2.2.1 (by simp)
        (fun h => hlS x (by simp [hxu]) hx (h.mpr hwS))
      omega

/-- The ports of a mesh, as a finite set. -/
def portSet [DecidableEq V] {G : SimpleGraph V} {M L : ℕ} {m : Mesh G M} (p : Ports m L) : Finset V :=
  (Finset.range M).image p.a

lemma mem_portSet [DecidableEq V] {G : SimpleGraph V} {M L : ℕ} {m : Mesh G M} {p : Ports m L}
    {v : V} : v ∈ portSet p ↔ ∃ u < M, p.a u = v := by simp [portSet]

/-- Arms and handles can be chosen so that they avoid every row whose port they do not use. -/
lemma clean_rows {α τ : Type} [Fintype α] [Fintype τ] [DecidableEq V] {G : SimpleGraph V}
    {c : V → Bool} {M N : ℕ} {m : Mesh (Bic G c) M} (p : Ports m N) (s : α → V)
    (h0 : ∃ L : α ⊕ τ → List V, (∀ k, Arm G (portSet p) (s k) (L (.inl k))) ∧
      (∀ j, Handle G c (portSet p) (L (.inr j))) ∧ ∀ k k', k ≠ k' → ∀ v ∈ L k, v ∉ L k') :
    ∃ L : α ⊕ τ → List V, (∀ k, Arm G (portSet p) (s k) (L (.inl k))) ∧
      (∀ j, Handle G c (portSet p) (L (.inr j))) ∧ (∀ k k', k ≠ k' → ∀ v ∈ L k, v ∉ L k') ∧
      ∀ u < M, (∀ k, p.a u ∉ L k) → ∀ v ∈ m.A u, ∀ k, v ∉ L k := by
  classical
  let com : V → V → Prop := fun a b => ∃ i < M, a ∈ m.A i ∧ b ∈ m.A i
  let valid : α ⊕ τ → List V → Prop := fun k l => match k with
    | .inl k => Arm G (portSet p) (s k) l
    | .inr _ => Handle G c (portSet p) l
  obtain ⟨L, ⟨hL, hLd⟩, hmin⟩ := exchange valid (cost com) (by
    obtain ⟨L, h1, h2, h3⟩ := h0
    refine ⟨L, ?_, h3⟩
    rintro (k | j)
    · exact h1 k
    · exact h2 j)
  refine ⟨L, fun k => hL (.inl k), fun j => hL (.inr j), hLd, fun u hu hun => ?_⟩
  have hcom : ∀ a b, com a b → (a ∈ {v | v ∈ m.A u} ↔ b ∈ {v | v ∈ m.A u}) := by
    rintro a b ⟨i, hi, ha, hb⟩
    by_cases e : i = u
    · subst e; exact ⟨fun _ => hb, fun _ => ha⟩
    · exact ⟨fun h => absurd h (m.rowDisj i hi u hu e a ha), fun h => absurd h (m.rowDisj i hi u hu e b hb)⟩
  have hportu : ∀ v ∈ m.A u, v ∈ portSet p → v = p.a u := by
    intro v hv hvP
    obtain ⟨u', hu', rfl⟩ := mem_portSet.mp hvP
    by_contra hne
    exact m.rowDisj u hu u' hu' (fun e => hne (by rw [e])) _ hv (p.mem hu')
  have side : ∀ b, ∀ v ∈ p.a u :: p.side u b, ∀ k, v ∉ L k := by
    intro b
    have hQ0 := p.side_path hu b
    have hrow : ∀ v ∈ p.a u :: p.side u b, v ∈ m.A u := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact p.mem hu
      · exact p.side_sub hu hv
    obtain ⟨z, hQ⟩ : ∃ z, LP (Bic G c) (p.a u :: p.side u b) (p.a u) z :=
      ⟨_, hQ0.1, hQ0.2, rfl, List.getLast?_eq_getLast_of_ne_nil (by simp)⟩
    refine hmin _ ?_
    intro k w q1 q2 e hw hq
    have hwr : w ∈ m.A u := hrow w (by rw [e]; simp)
    have hq1r : ∀ v ∈ q1, v ∈ m.A u := fun v hv => hrow v (by rw [e]; simp [hv])
    have hwP : w ∉ portSet p := fun h => hun k (hportu w hwr h ▸ hw)
    have hz : ∀ v ∈ q1 ++ [w], ∀ v' ∈ q1 ++ [w], com v v' := by
      have : ∀ v ∈ q1 ++ [w], v ∈ m.A u := by
        intro v hv
        rcases List.mem_append.mp hv with h | h
        · exact hq1r v h
        · rw [List.mem_singleton.mp h]; exact hwr
      exact fun v hv v' hv' => ⟨u, hu, this v hv, this v' hv'⟩
    have hlS : ∀ v ∈ L k, v ∈ portSet p → v ∉ {v | v ∈ m.A u} := by
      intro v hv hvP hvu
      exact hun k (hportu v hvu hvP ▸ hv)
    have haq : p.a u ∈ q1 := by
      cases q1 with
      | nil =>
        have : p.a u = w := by simpa using (List.cons.inj e).1
        exact absurd (this ▸ hw) (hun k)
      | cons d q1 => have := (List.cons.inj e).1; simp [this]
    have haP : p.a u ∈ portSet p := mem_portSet.mpr ⟨u, hu, rfl⟩
    rw [e] at hQ
    rcases k with k | j
    · exact (show Arm G (portSet p) (s k) (L (.inl k)) from hL (.inl k)).reroute hw hwP (bic_lp hQ) haP
        (fun v hv => hportu v (hq1r v hv)) (fun v hv => hq v hv _) com hz _ hcom hwr hlS
    · exact (show Handle G c (portSet p) (L (.inr j)) from hL (.inr j)).reroute hw hwP hQ haP haq
        (fun v hv => hportu v (hq1r v hv)) (fun v hv => hq v hv _) com hz _ hcom hwr hlS
  intro v hv
  rw [p.row u hu] at hv
  simp only [List.mem_append, List.mem_reverse, List.mem_cons] at hv
  rcases hv with hv | rfl | hv
  · exact side false v (by simp [hv])
  · exact hun
  · exact side true v (by simp [hv])

end ChenPrescribedParityMarker

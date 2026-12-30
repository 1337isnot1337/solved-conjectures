import Conjectures.FaithfulUniversalGraphs.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Theorem 1

For a word `u` the graph `wordGraph k n u` starts with a clique `0, …, k`. In step `s` one of the `k` older
vertices of the current clique is replaced by the new vertex `k + s + 1`. The clique after `s` steps consists of
`slot k u s i` for `i < k` and of `k + s`. (The slot of the removed vertex is reused, so the slots are not
ordered by index. This only renames the letters.)

* `claim`: the images of the first clique and of the last vertex determine the word.
* `theorem_one`: the lower bound of Theorem 1.
-/

namespace FaithfulUniversalGraphs

open Finset SimpleGraph TreePartitionsPathwidth
open scoped Classical

universe u

open PathwidthFourBlowups KrillMinorClass

variable {V : Type u} {G : SimpleGraph V} {k n : ℕ}

/-- The older vertices of the clique after `s` steps. -/
def slot (k : ℕ) (u : ℕ → Fin k) : ℕ → Fin k → ℕ
  | 0 => fun i => i
  | s + 1 => Function.update (slot k u s) (u s) (k + s)

lemma slot_lt (u : ℕ → Fin k) (s : ℕ) (i : Fin k) : slot k u s i < k + s := by
  induction s with
  | zero => exact i.2
  | succ s ih =>
    rw [slot, Function.update_apply]
    split_ifs <;> omega

lemma slot_injective (u : ℕ → Fin k) (s : ℕ) : Function.Injective (slot k u s) := by
  induction s with
  | zero => exact Fin.val_injective
  | succ s ih =>
    intro i j h
    have hi := slot_lt u s i
    have hj := slot_lt u s j
    rw [slot, Function.update_apply, Function.update_apply] at h
    split_ifs at h with h1 h2 h2
    · exact h1.trans h2.symm
    · omega
    · omega
    · exact ih h

lemma slot_congr {u u' : ℕ → Fin k} {s : ℕ} (h : ∀ j < s, u j = u' j) : slot k u s = slot k u' s := by
  induction s with
  | zero => rfl
  | succ s ih => rw [slot, slot, ih fun j hj => h j (by omega), h s (by omega)]

/-- `a` is an earlier neighbour of `b`. -/
def Earlier (k : ℕ) (u : ℕ → Fin k) (a b : ℕ) : Prop := a < b ∧ (b < k ∨ ∃ i, a = slot k u (b - k) i)

/-- The graph `G_u` with the vertices `0, …, n - 1`. -/
def wordGraph (k n : ℕ) (u : ℕ → Fin k) : SimpleGraph (Fin n) where
  Adj a b := Earlier k u a b ∨ Earlier k u b a
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun h => lt_irrefl _ h.1) fun h => lt_irrefl _ h.1⟩

lemma earlier_slot (u : ℕ → Fin k) (s : ℕ) (i : Fin k) : Earlier k u (slot k u s i) (k + s) :=
  ⟨slot_lt u s i, .inr ⟨i, by rw [Nat.add_sub_cancel_left]⟩⟩

lemma slot_succ_self (u : ℕ → Fin k) (s : ℕ) : slot k u (s + 1) (u s) = k + s :=
  Function.update_self ..

lemma slot_succ_of_ne (u : ℕ → Fin k) (s : ℕ) {i : Fin k} (h : i ≠ u s) :
    slot k u (s + 1) i = slot k u s i := Function.update_of_ne h ..

/-- Two vertices of the clique after `s` steps are adjacent. -/
lemma earlier_slot_slot (u : ℕ → Fin k) (s : ℕ) {i j : Fin k} (h : i ≠ j) :
    Earlier k u (slot k u s i) (slot k u s j) ∨ Earlier k u (slot k u s j) (slot k u s i) := by
  induction s with
  | zero =>
    rcases lt_or_gt_of_ne (Fin.val_injective.ne h) with h | h
    · exact .inl ⟨h, .inl j.2⟩
    · exact .inr ⟨h, .inl i.2⟩
  | succ s ih =>
    by_cases hi : i = u s
    · have hj : j ≠ u s := fun hj => h (hi.trans hj.symm)
      rw [hi, slot_succ_self, slot_succ_of_ne u s hj]
      exact .inr (earlier_slot u s j)
    · by_cases hj : j = u s
      · rw [hj, slot_succ_self, slot_succ_of_ne u s hi]
        exact .inl (earlier_slot u s i)
      · rwa [slot_succ_of_ne u s hi, slot_succ_of_ne u s hj]

/-- `G_u` has pathwidth at most `k`. -/
lemma pathwidthLE_wordGraph (hkn : k < n) (u : ℕ → Fin k) : PathwidthLE (wordGraph k n u) k := by
  have hback : ∀ (v s d : ℕ), v ≤ k + s → (v = k + (s + d) ∨ ∃ i, v = slot k u (s + d) i) →
      v = k + s ∨ ∃ i, v = slot k u s i := by
    intro v s d hv
    induction d with
    | zero => exact id
    | succ d ih =>
      intro h
      refine ih ?_
      rcases h with h | ⟨i, h⟩
      · omega
      · rw [← add_assoc] at h
        by_cases hi : i = u (s + d)
        · rw [hi, slot_succ_self] at h
          exact .inl h
        · rw [slot_succ_of_ne u _ hi] at h
          exact .inr ⟨i, h⟩
  refine ⟨n - k - 1, fun s => univ.filter fun v => v.1 = k + s ∨ ∃ i, v.1 = slot k u s i,
    ⟨fun v => ?_, ?_, ?_⟩, fun s => ?_⟩
  · by_cases hv : v.1 < k
    · exact ⟨0, mem_filter.2 ⟨mem_univ _, .inr ⟨⟨v, hv⟩, rfl⟩⟩⟩
    · exact ⟨⟨v - k, by omega⟩, mem_filter.2 ⟨mem_univ _, .inl (by simp only; omega)⟩⟩
  · have key : ∀ a b : Fin n, Earlier k u a b → ∃ s : Fin (n - k - 1 + 1),
        (a.1 = k + s ∨ ∃ i, a.1 = slot k u s i) ∧ (b.1 = k + s ∨ ∃ i, b.1 = slot k u s i) := by
      rintro a b ⟨h1, h | ⟨i, h⟩⟩
      · exact ⟨0, .inr ⟨⟨a, by omega⟩, rfl⟩, .inr ⟨⟨b, h⟩, rfl⟩⟩
      · by_cases hb : b.1 < k
        · exact ⟨0, .inr ⟨⟨a, by omega⟩, rfl⟩, .inr ⟨⟨b, hb⟩, rfl⟩⟩
        · exact ⟨⟨b - k, by omega⟩, .inr ⟨i, h⟩, .inl (by simp only; omega)⟩
    rintro a b (h | h)
    · obtain ⟨s, h1, h2⟩ := key a b h
      exact ⟨s, mem_filter.2 ⟨mem_univ _, h1⟩, mem_filter.2 ⟨mem_univ _, h2⟩⟩
    · obtain ⟨s, h1, h2⟩ := key b a h
      exact ⟨s, mem_filter.2 ⟨mem_univ _, h2⟩, mem_filter.2 ⟨mem_univ _, h1⟩⟩
  · intro v i j l hij hjl hi hl
    rw [Fin.le_def] at hij hjl
    have h1 : v.1 ≤ k + i := by
      rcases (mem_filter.1 hi).2 with h | ⟨a, h⟩
      · exact h.le
      · exact h ▸ (slot_lt u _ a).le
    refine mem_filter.2 ⟨mem_univ _, hback v j (l - j) (by omega) ?_⟩
    rw [Nat.add_sub_cancel' hjl]
    exact (mem_filter.1 hl).2
  · have h1 : (univ.filter fun v : Fin n => v.1 = k + s ∨ ∃ i, v.1 = slot k u s i).card ≤
        (insert (k + s.1) (univ.image (slot k u s))).card :=
      card_le_card_of_injOn Fin.val (fun v hv => by
        rcases (mem_filter.1 hv).2 with h | ⟨i, h⟩
        · exact mem_coe.2 (mem_insert.2 (.inl h))
        · exact mem_coe.2 (mem_insert_of_mem (mem_image.2 ⟨i, mem_univ _, h.symm⟩)))
        Fin.val_injective.injOn
    refine h1.trans ((card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans ?_)))
    simp

/-- The image of an interval under a map that follows edges is connected. -/
lemma conn_image_Icc {f : ℕ → V} {a b : ℕ} (hab : a ≤ b)
    (h : ∀ j, a ≤ j → j < b → G.Adj (f j) (f (j + 1))) : Conn G (f '' Set.Icc a b) := by
  induction b, hab using Nat.le_induction with
  | base => rw [Set.Icc_self, Set.image_singleton]; exact conn_singleton _
  | succ b hab ih =>
    have h1 : Set.Icc a (b + 1) = Set.Icc a b ∪ {b + 1} := by
      ext x; simp only [Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff]; omega
    rw [h1, Set.image_union, Set.image_singleton]
    exact (ih fun j h1 h2 => h j h1 (by omega)).union (conn_singleton _)
      ⟨_, ⟨b, ⟨hab, le_rfl⟩, rfl⟩, _, rfl, .inr (h b hab (by omega))⟩

/-- A connected set with two marked vertices splits into two connected sets that touch. -/
lemma exists_split {W : Set V} (hW : Conn G W) {x y : V} (hx : x ∈ W) (hy : y ∈ W) (hxy : x ≠ y) :
    ∃ A ⊆ W, Conn G A ∧ x ∈ A ∧ y ∉ A ∧ ∃ a ∈ A, G.Adj a y := by
  have hx' : x ∈ W \ {y} := ⟨hx, hxy⟩
  refine ⟨comp G (W \ {y}) x, comp_subset.trans Set.sdiff_subset, conn_comp hx', self_mem_comp hx',
    fun h => (comp_subset h).2 rfl, ?_⟩
  obtain ⟨a, -, ha, b, hb, hb', hab⟩ := hW.exists_adj (A := comp G (W \ {y}) x)
    ⟨x, hx, self_mem_comp hx'⟩ ⟨y, hy, fun h => (comp_subset h).2 rfl⟩
  have : b = y := by
    by_contra h
    exact hb' (comp_closed ha hab ⟨hb, h⟩)
  exact ⟨a, ha, this ▸ hab⟩

/-- **The claim in the proof of Theorem 1.** Two copies of word graphs in a graph without a `K_{k+2}` minor
that agree on the first clique and on the last vertex belong to the same word. -/
theorem claim (hG : NoMinor (k + 2) G) {u u' : ℕ → Fin k} {f f' : ℕ → V}
    (hf : ∀ a b, a < n → b < n → Earlier k u a b → G.Adj (f a) (f b))
    (hf' : ∀ a b, a < n → b < n → Earlier k u' a b → G.Adj (f' a) (f' b))
    (hi : ∀ a b, a < n → b < n → f a = f b → a = b) (hi' : ∀ a b, a < n → b < n → f' a = f' b → a = b)
    (h0 : ∀ i ≤ k, f i = f' i) (h1 : f (n - 1) = f' (n - 1)) (s : ℕ) :
    k + s < n → (∀ j < s, u j = u' j) ∧ ∀ i ≤ k + s, f i = f' i := by
  induction s with
  | zero => exact fun _ => ⟨by simp, h0⟩
  | succ s ih =>
    intro hs
    obtain ⟨hu, hff⟩ := ih (by omega)
    have hslot := slot_congr hu
    suffices H : u s = u' s ∧ f (k + s + 1) = f' (k + s + 1) by
      refine ⟨fun j hj => ?_, fun i hi => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
        exacts [hu j h, H.1]
      · rcases Nat.le_succ_iff.1 hi with h | rfl
        exacts [hff i h, H.2]
    let W : Set V := f '' Set.Icc (k + s + 1) (n - 1) ∪ f' '' Set.Icc (k + s + 1) (n - 1)
    have hstep : ∀ (v : ℕ → Fin k) j, k ≤ j → Earlier k v j (j + 1) := fun v j hj => by
      have := earlier_slot v (j - k + 1) (v (j - k))
      rw [slot_succ_self] at this
      convert this using 1 <;> omega
    have hW : Conn G W := (conn_image_Icc (by omega) fun j h1 h2 =>
        hf j (j + 1) (by omega) (by omega) (hstep u j (by omega))).union
      (conn_image_Icc (by omega) fun j h1 h2 =>
        hf' j (j + 1) (by omega) (by omega) (hstep u' j (by omega)))
      ⟨_, ⟨n - 1, ⟨by omega, le_rfl⟩, rfl⟩, _, ⟨n - 1, ⟨by omega, le_rfl⟩, rfl⟩, .inl h1⟩
    have hx : f (k + s + 1) ∈ W := .inl ⟨_, ⟨le_rfl, by omega⟩, rfl⟩
    have hx' : f' (k + s + 1) ∈ W := .inr ⟨_, ⟨le_rfl, by omega⟩, rfl⟩
    have hdis : ∀ a ≤ k + s, f a ∉ W := by
      rintro a ha (⟨b, hb, h⟩ | ⟨b, hb, h⟩)
      · have := hi b a (by have := hb.2; omega) (by omega) h
        have := hb.1; omega
      · rw [hff a ha] at h
        have := hi' b a (by have := hb.2; omega) (by omega) h
        have := hb.1; omega
    have hlt : ∀ i, slot k u s i < k + s := slot_lt u s
    have hlt' : ∀ i, slot k u (s + 1) i < k + s + 1 := slot_lt u (s + 1)
    -- the neighbours of the two new vertices
    have hnew : ∀ i, G.Adj (f (slot k u (s + 1) i)) (f (k + s + 1)) := fun i =>
      hf _ _ (by have := hlt' i; omega) (by omega) (earlier_slot u (s + 1) i)
    have hnew' : ∀ i, G.Adj (f' (slot k u' (s + 1) i)) (f' (k + s + 1)) := fun i =>
      hf' _ _ (by have := slot_lt u' (s + 1) i; omega) (by omega) (earlier_slot u' (s + 1) i)
    by_contra H
    by_cases huu : u s = u' s
    · have hx2 : f (k + s + 1) ≠ f' (k + s + 1) := fun h => H ⟨huu, h⟩
      obtain ⟨A, hAW, hA, hxA, hyA, a, ha, hay⟩ := exists_split hW hx hx' hx2
      have hslot' : slot k u (s + 1) = slot k u' (s + 1) := by rw [slot, slot, hslot, huu]
      have hd : ∀ i, f (slot k u (s + 1) i) ∉ W := fun i => hdis _ (by have := hlt' i; omega)
      refine not_noMinor (ι := Option (Option (Fin k))) (G := G) (by simp) (fun o => match o with
        | none => A
        | some none => {f' (k + s + 1)}
        | some (some i) => {f (slot k u (s + 1) i)}) ?_ ?_ ?_ hG
      · rintro (_ | _ | i)
        exacts [hA, conn_singleton _, conn_singleton _]
      · have e1 : Disjoint A {f' (k + s + 1)} := Set.disjoint_singleton_right.2 hyA
        have e2 : ∀ i, Disjoint A {f (slot k u (s + 1) i)} := fun i =>
          Set.disjoint_singleton_right.2 fun h => hd i (hAW h)
        have e3 : ∀ i, Disjoint ({f' (k + s + 1)} : Set V) {f (slot k u (s + 1) i)} := fun i =>
          Set.disjoint_singleton.2 fun h => hd i (h ▸ hx')
        rintro (_ | _ | i) (_ | _ | j) hij
        · exact absurd rfl hij
        · exact e1
        · exact e2 j
        · exact e1.symm
        · exact absurd rfl hij
        · exact e3 j
        · exact (e2 i).symm
        · exact (e3 i).symm
        · refine Set.disjoint_singleton.2 fun h => hij ?_
          rw [slot_injective u _ (hi _ _ (by have := hlt' i; omega) (by have := hlt' j; omega) h)]
      · have e2 : ∀ i, G.Adj (f (slot k u (s + 1) i)) (f' (k + s + 1)) := fun i => by
          have h := hnew' i
          rw [← hslot'] at h
          rwa [hff _ (by have := hlt' i; omega)]
        rintro (_ | _ | i) (_ | _ | j) hij
        · exact absurd rfl hij
        · exact ⟨a, ha, _, rfl, hay⟩
        · exact ⟨_, hxA, _, rfl, (hnew j).symm⟩
        · exact ⟨_, rfl, a, ha, hay.symm⟩
        · exact absurd rfl hij
        · exact ⟨_, rfl, _, rfl, (e2 j).symm⟩
        · exact ⟨_, rfl, _, hxA, hnew i⟩
        · exact ⟨_, rfl, _, rfl, e2 i⟩
        · refine ⟨_, rfl, _, rfl, ?_⟩
          have hij' : i ≠ j := fun h => hij (by rw [h])
          have l1 := hlt' i
          have l2 := hlt' j
          rcases earlier_slot_slot u (s + 1) hij' with h | h
          · exact hf _ _ (by omega) (by omega) h
          · exact (hf _ _ (by omega) (by omega) h).symm
    · -- every vertex of the clique has a neighbour in `W`
      have hold : ∀ i, ∃ w ∈ W, G.Adj (f (slot k u s i)) w := by
        intro i
        by_cases h : i = u s
        · have h2 : i ≠ u' s := fun h' => huu (h.symm.trans h')
          have h3 := hnew' i
          rw [slot_succ_of_ne u' s h2, ← hslot, ← hff _ (hlt i).le] at h3
          exact ⟨_, hx', h3⟩
        · have h3 := hnew i
          rw [slot_succ_of_ne u s h] at h3
          exact ⟨_, hx, h3⟩
      have hlast : G.Adj (f (k + s)) (f (k + s + 1)) :=
        hf _ _ (by omega) (by omega) (hstep u _ (by omega))
      refine not_noMinor (ι := Option (Option (Fin k))) (G := G) (by simp) (fun o => match o with
        | none => W
        | some none => {f (k + s)}
        | some (some i) => {f (slot k u s i)}) ?_ ?_ ?_ hG
      · rintro (_ | _ | i)
        exacts [hW, conn_singleton _, conn_singleton _]
      · have e1 : Disjoint W {f (k + s)} := Set.disjoint_singleton_right.2 (hdis _ le_rfl)
        have e2 : ∀ i, Disjoint W {f (slot k u s i)} := fun i =>
          Set.disjoint_singleton_right.2 (hdis _ (hlt i).le)
        have e3 : ∀ i, Disjoint ({f (k + s)} : Set V) {f (slot k u s i)} := fun i =>
          Set.disjoint_singleton.2 fun h => by
            have := hi _ _ (by omega) (by have := hlt i; omega) h
            have := hlt i; omega
        rintro (_ | _ | i) (_ | _ | j) hij
        · exact absurd rfl hij
        · exact e1
        · exact e2 j
        · exact e1.symm
        · exact absurd rfl hij
        · exact e3 j
        · exact (e2 i).symm
        · exact (e3 i).symm
        · refine Set.disjoint_singleton.2 fun h => hij ?_
          rw [slot_injective u _ (hi _ _ (by have := hlt i; omega) (by have := hlt j; omega) h)]
      · have e3 : ∀ i, G.Adj (f (slot k u s i)) (f (k + s)) := fun i =>
          hf _ _ (by have := hlt i; omega) (by omega) (earlier_slot u s i)
        rintro (_ | _ | i) (_ | _ | j) hij
        · exact absurd rfl hij
        · exact ⟨_, hx, _, rfl, hlast.symm⟩
        · obtain ⟨w, hw, h⟩ := hold j
          exact ⟨w, hw, _, rfl, h.symm⟩
        · exact ⟨_, rfl, _, hx, hlast⟩
        · exact absurd rfl hij
        · exact ⟨_, rfl, _, rfl, (e3 j).symm⟩
        · obtain ⟨w, hw, h⟩ := hold i
          exact ⟨_, rfl, w, hw, h⟩
        · exact ⟨_, rfl, _, rfl, e3 i⟩
        · refine ⟨_, rfl, _, rfl, ?_⟩
          have hij' : i ≠ j := fun h => hij (by rw [h])
          have l1 := hlt i
          have l2 := hlt j
          rcases earlier_slot_slot u s hij' with h | h
          · exact hf _ _ (by omega) (by omega) h
          · exact (hf _ _ (by omega) (by omega) h).symm

/-- The number of words of length `m` is at most the number of possible ends. -/
lemma card_words_le [Fintype V] (hk : 1 ≤ k) (hkn : k + 1 < n) (hG : NoMinor (k + 2) G)
    (h : ∀ H : SimpleGraph (Fin n), PathwidthLE H k → H ⊑ G) :
    k ^ (n - k - 1) ≤ 2 ^ 2 ^ (k + 2) * (k + 1) ^ (k + 1) * Fintype.card V ^ 2 := by
  -- words of length `n - k - 1`, continued by a constant
  let ext : (Fin (n - k - 1) → Fin k) → ℕ → Fin k := fun u s =>
    if h : s < n - k - 1 then u ⟨s, h⟩ else ⟨0, hk⟩
  have hcopy : ∀ u : ℕ → Fin k, ∃ f : Fin n → V, Function.Injective f ∧
      ∀ a b, (wordGraph k n u).Adj a b → G.Adj (f a) (f b) := fun u => by
    obtain ⟨c⟩ := h _ (pathwidthLE_wordGraph (by omega) u)
    exact ⟨c, c.injective, fun a b hab => c.toHom.map_adj hab⟩
  choose φ hφ hφadj using hcopy
  let F : (ℕ → Fin k) → ℕ → V := fun u a => if h : a < n then φ u ⟨a, h⟩ else φ u ⟨0, by omega⟩
  have hF : ∀ u a (h : a < n), F u a = φ u ⟨a, h⟩ := fun u a h => dite_eq_left h
  have hF1 : ∀ u a b, a < n → b < n → Earlier k u a b → G.Adj (F u a) (F u b) := by
    intro u a b ha hb hab
    rw [hF u a ha, hF u b hb]
    exact hφadj u _ _ (.inl hab)
  have hF2 : ∀ u a b, a < n → b < n → F u a = F u b → a = b := by
    intro u a b ha hb hab
    rw [hF u a ha, hF u b hb] at hab
    exact Fin.mk.inj (hφ u hab)
  let 𝓢 : Finset (Finset V) := (cliquesIn G univ).filter fun S => S.card ≤ k + 1
  let 𝓔 : Finset ((Fin (k + 1) → V) × V) :=
    (𝓢.biUnion fun S => Fintype.piFinset fun _ => S) ×ˢ univ
  have hcard : 𝓔.card ≤ 2 ^ 2 ^ (k + 2) * (k + 1) ^ (k + 1) * Fintype.card V ^ 2 := by
    have h1 : (𝓢.biUnion fun S => Fintype.piFinset fun _ : Fin (k + 1) => S).card ≤
        𝓢.card * (k + 1) ^ (k + 1) := by
      refine card_biUnion_le_card_mul _ _ _ fun S hS => ?_
      rw [Fintype.card_piFinset_const]
      exact Nat.pow_le_pow_left (mem_filter.1 hS).2 _
    have h2 : 𝓢.card ≤ 2 ^ 2 ^ (k + 2) * Fintype.card V :=
      (card_le_card (filter_subset _ _)).trans (card_cliques_le hG)
    rw [card_product, card_univ]
    calc _ ≤ 2 ^ 2 ^ (k + 2) * Fintype.card V * (k + 1) ^ (k + 1) * Fintype.card V :=
          Nat.mul_le_mul_right _ (h1.trans (Nat.mul_le_mul_right _ h2))
      _ = _ := by ring
  refine le_trans ?_ hcard
  have hw : (univ : Finset (Fin (n - k - 1) → Fin k)).card = k ^ (n - k - 1) := by simp
  rw [← hw]
  refine card_le_card_of_injOn (fun u => (fun i => F (ext u) i, F (ext u) (n - 1))) (fun u _ => ?_) ?_
  · refine mem_coe.2 (mem_product.2 ⟨mem_biUnion.2 ⟨univ.image fun i : Fin (k + 1) => F (ext u) i,
      mem_filter.2 ⟨mem_cliquesIn.2 ⟨subset_univ _, ⟨_, mem_image_of_mem _ (mem_univ 0)⟩, ?_⟩, ?_⟩, ?_⟩,
      mem_univ _⟩)
    · rw [coe_image, coe_univ, Set.image_univ]
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      have key : ∀ i j : Fin (k + 1), i < j → G.Adj (F (ext u) i) (F (ext u) j) := fun i j hij => by
        refine hF1 _ _ _ (by omega) (by omega) ⟨hij, ?_⟩
        by_cases hj : j.1 < k
        · exact .inl hj
        · have h1 : j.1 - k = 0 := by omega
          exact .inr ⟨⟨i, by omega⟩, by rw [h1]; rfl⟩
      rcases lt_trichotomy i j with h | rfl | h
      · exact key i j h
      · exact absurd rfl hij
      · exact (key j i h).symm
    · exact card_image_le.trans (by simp)
    · exact Fintype.mem_piFinset.2 fun i => mem_image_of_mem _ (mem_univ i)
  · intro u _ u' _ huu
    obtain ⟨h1, h2⟩ := Prod.mk.inj huu
    have h3 := (claim hG (hF1 (ext u)) (hF1 (ext u')) (hF2 (ext u)) (hF2 (ext u'))
      (fun i hi => congrFun h1 ⟨i, by omega⟩) h2 (n - k - 1) (by omega)).1
    funext s
    have h4 := h3 s s.2
    simp only [ext, s.2, dite_true, Fin.eta] at h4
    exact h4

/-- **Theorem 1.** For every `t ≥ 4` there is a constant `C_t` such that for every `n ≥ t` every graph
without a `K_t` minor that contains all graphs with `n` vertices and pathwidth at most `t - 2` has at least
`C_t⁻¹ (t - 2) ^ ((n - t + 1) / 2)` vertices. -/
theorem theorem_one : ∀ t : ℕ, 4 ≤ t → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, t ≤ n →
    ∀ {V : Type u} [Fintype V] (U : SimpleGraph V), NoMinor t U →
      (∀ G : SimpleGraph (Fin n), PathwidthLE G (t - 2) → G ⊑ U) →
        C⁻¹ * ((t : ℝ) - 2) ^ (((n : ℝ) - t + 1) / 2) ≤ Fintype.card V := by
  intro t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ t)
  let D : ℕ := 2 ^ 2 ^ (k + 2) * (k + 1) ^ (k + 1)
  have hD : (0 : ℝ) < D := by positivity
  refine ⟨√D, Real.sqrt_pos.2 hD, fun n hn V _ U hU h => ?_⟩
  have h1 := card_words_le (k := k) (by omega) (by omega) hU h
  have h2 : ((k : ℝ) ^ (n - k - 1)) ≤ D * (Fintype.card V : ℝ) ^ 2 := by exact_mod_cast h1
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h3 : (((k + 2 : ℕ) : ℝ) - 2) ^ (((n : ℝ) - (k + 2 : ℕ) + 1) / 2) = √((k : ℝ) ^ (n - k - 1)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hk, Nat.cast_sub (by omega),
      Nat.cast_sub (by omega)]
    push_cast
    congr 1 <;> ring
  rw [h3, inv_mul_le_iff₀ (Real.sqrt_pos.2 hD)]
  calc _ ≤ √(D * (Fintype.card V : ℝ) ^ 2) := Real.sqrt_le_sqrt h2
    _ = _ := by rw [Real.sqrt_mul hD.le, Real.sqrt_sq (Nat.cast_nonneg _)]

end FaithfulUniversalGraphs

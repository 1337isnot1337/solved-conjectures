import Conjectures.ChromaticTuranSecondLayer.Paths
import Conjectures.ChromaticTuranSecondLayer.Joins

/-!
# Identification of the equality case with a join of path blocks
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset
open scoped Classical

variable {P R : Type*} [Fintype P] [Fintype R] {T : SimpleGraph P} {root : R → P}
  {S : R → Finset (Sym2 P)}

/-- The positions on the path `v` of the edges missed by `x`. -/
noncomputable def missPos (S : R → Finset (Sym2 P)) (c : ℕ) (v : ℕ → P) (x : R) : Finset (Fin 3) :=
  univ.filter fun e => e.val < c ∧ edgeAt v e.val ∈ S x

lemma mem_missPos {c : ℕ} {v : ℕ → P} {x : R} {e : Fin 3} :
    e ∈ missPos S c v x ↔ e.val < c ∧ edgeAt v e.val ∈ S x := by simp [missPos]

/-- The path is oriented so that, for two edges, the charged vertex sits at the last root. -/
def Oriented (T : SimpleGraph P) (root : R → P) (S : R → Finset (Sym2 P)) (c : ℕ) (v : ℕ → P) :
    Prop := (c = 2 → ∀ x, v 1 ∈ charged T root S x → root x = v 2) ∧
  (c = 3 → (∀ x, v 1 ∈ charged T root S x → root x = v 0) ∧
    ∀ x, v 2 ∈ charged T root S x → root x = v 3)

section Local

variable {p : Picks T root S} (ht : Tightened p) (h : RuleSys T root S) {C : Finset P}
  (hC : C ∈ comps T) {c : ℕ} {v : ℕ → P} (hv : PathOn T C c v)

include ht hC

lemma exists_oriented (h : RuleSys T root S) (hc : #C = c + 1) (hc3 : c ≤ 3)
    (hdeg : ∀ i ∈ C, #(inc T i) ≤ 2) : ∃ v, PathOn T C c v ∧ Oriented T root S c v := by
  obtain ⟨v, hv⟩ := exists_pathOn h.acyclic hC hc hc3 hdeg
  by_cases h2 : c = 2
  · subst h2
    obtain ⟨x, hx, hux⟩ := ht.exists_charged hC hv (a := 1) (by omega) (by omega)
    obtain ⟨b, hb, hxb, hb1⟩ := Tightened.root_charged hC hv (by omega) hx
    have hb02 : b = 2 ∨ b = 0 := by omega
    rcases hb02 with rfl | rfl
    · exact ⟨v, hv, fun _ y hy => by rw [hux y hy, hxb], fun h => by omega⟩
    · exact ⟨_, hv.reverse, fun _ y hy => by rw [hux y hy, hxb], fun h => by omega⟩
  · refine ⟨v, hv, fun h3 => absurd h3 h2, fun h3 => ?_⟩
    subst h3
    exact ⟨fun x hx => ht.middle_end h hC hv hx, fun x hx => ht.middle_end h hC hv.reverse hx⟩

include hv

lemma missPos_eq {x : R} {B : Finset (Fin 3)}
    (hB : ∀ e : Fin 3, e.val < c → (edgeAt v e.val ∈ S x ↔ e ∈ B)) (hB' : ∀ e ∈ B, e.val < c) :
    missPos S c v x = B := by
  ext e
  rw [mem_missPos]
  exact ⟨fun h1 => (hB e h1.1).1 h1.2, fun h1 => ⟨hB' e h1, (hB e (hB' e h1)).2 h1⟩⟩

include h in
lemma rest_far {x : R} (hr : x ∈ p.rest) {a : ℕ} (ha : a ≤ c) (hx : root x = v a) {e : ℕ}
    (he : e < c) (h1 : a ≠ e) (h2 : a ≠ e + 1) :
    edgeAt v e ∈ S x ↔ ∃ b, (b = e ∨ b = e + 1) ∧ (a + 1 = b ∨ b + 1 = a) ∧ s(v a, v b) ∉ S x := by
  have h3 : root x ∉ edgeAt v e := by rw [hx, hv.mem_edgeAt he ha]; omega
  rw [ht.mem_far h hr (hv.edge_mem he) h3, hx]
  constructor
  · rintro ⟨m, hm, h4, h5⟩
    rcases Sym2.mem_iff.1 hm with rfl | rfl
    · exact ⟨e, Or.inl rfl, (hv.adj a ha e he.le).1 h4, h5⟩
    · exact ⟨e + 1, Or.inr rfl, (hv.adj a ha (e + 1) he).1 h4, h5⟩
  · rintro ⟨b, hb, h4, h5⟩
    refine ⟨v b, ?_, (hv.adj a ha b (by omega)).2 h4, h5⟩
    exact (hv.mem_edgeAt he (by omega)).2 hb

lemma edge_swap {a b : ℕ} (h1 : a + 1 = b ∨ b + 1 = a) :
    s(v a, v b) = edgeAt v (min a b) := by
  rcases h1 with rfl | rfl
  · rw [min_eq_left (by omega)]; rfl
  · rw [min_eq_right (by omega), Sym2.eq_swap]; rfl

include h in
/-- A vertex that charges no neighbor has the ordinary type. -/
lemma missPos_ord {x : R} (hr : x ∈ p.rest) {a : Fin 4} (ha : a.val ≤ c) (hx : root x = v a)
    (hn : ∀ b ≤ c, v b ∉ charged T root S x) : missPos S c v x = ends c a := by
  have h1 : ∀ b ≤ c, (a.val + 1 = b ∨ b + 1 = a.val) → s(v a, v b) ∈ S x := by
    intro b hb hab
    by_contra h2
    exact hn b hb (ht.mem_charged hr (by rw [hx]; exact (hv.adj a ha b hb).2 hab) (by rwa [hx]))
  refine missPos_eq ht hC hv (fun e he => ?_) fun e he => (mem_filter.1 he).2.1
  by_cases h2 : a.val = e.val ∨ a.val = e.val + 1
  · refine iff_of_true ?_ (mem_filter.2 ⟨mem_univ _, he, by omega⟩)
    rcases h2 with h2 | h2
    · have := h1 (e.val + 1) he (by omega)
      rw [h2] at this; exact this
    · have := h1 e.val he.le (by omega)
      rw [h2, Sym2.eq_swap] at this; exact this
  · push Not at h2
    refine iff_of_false ?_ fun h3 => by have := (mem_filter.1 h3).2; omega
    rw [rest_far ht h hC hv hr ha hx he h2.1 h2.2]
    rintro ⟨b, hb, h3, h4⟩
    exact h4 (h1 b (by omega) h3)

include h in
/-- The type of a charged vertex: it misses exactly the further edge at the charged root. -/
lemma missPos_charged (hc3 : c ≤ 3) (ho : Oriented T root S c v) {x : R} {b : ℕ}
    (hb : b ≤ c) (hx : v b ∈ charged T root S x) :
    (c = 2 ∧ b = 1 ∧ root x = v 2 ∧ missPos S c v x = {0}) ∨
      (c = 3 ∧ b = 1 ∧ root x = v 0 ∧ missPos S c v x = {1}) ∨
      (c = 3 ∧ b = 2 ∧ root x = v 3 ∧ missPos S c v x = {1}) := by
  have hr := p.charged_rest hx
  have hne : ¬ (b = 0 ∨ b = c) := fun h1 => ht.not_charged_end hC hv h1 x hx
  obtain ⟨-, h1, h2, -⟩ := mem_filter.1 hx
  have hcb : (c = 2 ∧ b = 1) ∨ (c = 3 ∧ b = 1) ∨ (c = 3 ∧ b = 2) := by omega
  rcases hcb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hx2 := ho.1 rfl x hx
    rw [hx2] at h2
    refine Or.inl ⟨rfl, rfl, hx2, missPos_eq ht hC hv (fun e he => ?_) (by simp)⟩
    have he2 : e = 0 ∨ e = 1 := by omega
    rcases he2 with rfl | rfl
    · refine iff_of_true ?_ (by simp)
      rw [rest_far ht h hC hv hr le_rfl hx2 (by simp) (by simp) (by simp)]
      exact ⟨1, by simp, by simp, by rw [Sym2.eq_swap]; exact h2⟩
    · exact iff_of_false h2 (by simp)
  · have hx2 := (ho.2 rfl).1 x hx
    rw [hx2] at h2
    refine Or.inr (Or.inl ⟨rfl, rfl, hx2,
      missPos_eq ht hC hv (fun e he => ?_) (by simp)⟩)
    have he2 : e = 0 ∨ e = 1 ∨ e = 2 := by omega
    rcases he2 with rfl | rfl | rfl
    · exact iff_of_false (by rw [Sym2.eq_swap] at h2; exact h2) (by simp)
    · refine iff_of_true ?_ (by simp)
      rw [rest_far ht h hC hv hr (by omega) hx2 (by simp) (by simp) (by simp)]
      exact ⟨1, by simp, by simp, by rw [Sym2.eq_swap]; exact h2⟩
    · refine iff_of_false ?_ (by simp)
      rw [rest_far ht h hC hv hr (by omega) hx2 (by simp) (by simp) (by simp)]
      rintro ⟨b, hb, h3, -⟩
      simp at hb; omega
  · have hx2 := (ho.2 rfl).2 x hx
    rw [hx2] at h2
    refine Or.inr (Or.inr ⟨rfl, rfl, hx2,
      missPos_eq ht hC hv (fun e he => ?_) (by simp)⟩)
    have he2 : e = 0 ∨ e = 1 ∨ e = 2 := by omega
    rcases he2 with rfl | rfl | rfl
    · refine iff_of_false ?_ (by simp)
      rw [rest_far ht h hC hv hr le_rfl hx2 (by simp) (by simp) (by simp)]
      rintro ⟨b, hb, h3, -⟩
      simp at hb; omega
    · refine iff_of_true ?_ (by simp)
      rw [rest_far ht h hC hv hr le_rfl hx2 (by simp) (by simp) (by simp)]
      exact ⟨2, by simp, by simp, by rw [Sym2.eq_swap]; exact h2⟩
    · exact iff_of_false h2 (by simp)

include h in
lemma missed_subset {x : R} (hx : root x ∈ C) {e : Sym2 P} (he : e ∈ S x) :
    ∃ a < c, e = edgeAt v a := by
  obtain ⟨m, hm, h1⟩ := sat_missed h.acyclic h.sat h.sub he
  refine hv.eq_edgeAt (h.sub x e he) (j := m) ?_ (fun i hi l h => comps_closed hC hi h) hm
  obtain ⟨i₀, -, rfl⟩ := mem_image.1 hC
  exact mem_comp.2 ((mem_comp.1 hx).trans (mem_sub.1 h1).reachable)

include h in
lemma missPos_inj (hc3 : c ≤ 3) {x y : R} (hx : root x ∈ C) (hy : root y ∈ C)
    (hxy : missPos S c v x = missPos S c v y) : S x = S y := by
  have key : ∀ x y : R, root x ∈ C → missPos S c v x = missPos S c v y → S x ⊆ S y := by
    intro x y hx hxy e he
    obtain ⟨a, ha, rfl⟩ := missed_subset ht h hC hv hx he
    have h1 : (⟨a, by omega⟩ : Fin 3) ∈ missPos S c v x := mem_missPos.2 ⟨ha, he⟩
    rw [hxy] at h1
    exact (mem_missPos.1 h1).2
  exact (key x y hx hxy).antisymm (key y x hy hxy.symm)

include h in
/-- Every vertex has one of the listed types. -/
lemma type_mem (hc3 : c ≤ 3) (ho : Oriented T root S c v) {x : R} {a : Fin 4} (ha : a.val ≤ c)
    (hx : root x = v a) : missPos S c v x = ends c a ∨ (a, missPos S c v x) ∈ marks c := by
  rcases Nat.eq_zero_or_pos c with h0 | h0
  · left
    subst h0
    ext e; simp [missPos, ends]
  by_cases hr : x ∈ p.rest
  · by_cases hn : ∀ b ≤ c, v b ∉ charged T root S x
    · exact Or.inl (missPos_ord ht h hC hv hr ha hx hn)
    · right
      push Not at hn
      obtain ⟨b, hb, h1⟩ := hn
      have hval : ∀ m ≤ c, root x = v m → a = Fin.ofNat 4 m := fun m hm h2 => by
        have := hv.inj _ ha m hm (hx.symm.trans h2)
        ext; simp only [Fin.val_ofNat]; omega
      rcases missPos_charged ht h hC hv hc3 ho hb h1 with ⟨rfl, -, h2, h3⟩ | ⟨rfl, -, h2, h3⟩ |
        ⟨rfl, -, h2, h3⟩
      · rw [h3, hval 2 (by omega) h2]; decide
      · rw [h3, hval 0 (by omega) h2]; decide
      · rw [h3, hval 3 (by omega) h2]; decide
  · have h1 : x ∈ p.sel (root x) := by
      by_contra h2; exact hr (mem_filter.2 ⟨mem_univ _, h2⟩)
    rcases mem_insert.1 h1 with h2 | h2
    · right
      have h3 : missPos S c v x = ∅ := by
        ext e; rw [mem_missPos, h2, p.miss_f]; simp
      rw [h3]
      interval_cases c <;> fin_cases a <;> first | decide | (simp at ha)
    · obtain ⟨e, he, h3⟩ := mem_image.1 h2
      have h4 := p.miss_g _ e he
      rw [h3] at h4
      obtain ⟨h5, h6⟩ := mem_inc.1 he
      obtain ⟨b, hb, rfl⟩ := hv.eq_edgeAt h5 ((hv.mem _).2 ⟨a, ha, hx.symm⟩)
        (fun i hi l h => comps_closed hC hi h) h6
      rw [hx, hv.mem_edgeAt hb ha] at h6
      have h7 : missPos S c v x = {⟨b, by omega⟩} := by
        ext e
        rw [mem_missPos, h4, mem_singleton, mem_singleton]
        constructor
        · rintro ⟨h8, h9⟩; exact Fin.ext (hv.edgeAt_inj h8 hb h9)
        · rintro rfl; exact ⟨hb, rfl⟩
      rw [h7]
      have hdec : ∀ c ≤ 3, 0 < c → ∀ a : Fin 4, a.val ≤ c → ∀ b : Fin 3, b.val < c →
          (a.val = b.val ∨ a.val = b.val + 1) → {b} = ends c a ∨ (a, {b}) ∈ marks c := by
        intro c hc hc0; interval_cases c <;> decide
      exact hdec c hc3 h0 a ha ⟨b, by omega⟩ hb h6

include h in
/-- Every marked type occurs exactly once. -/
lemma mark_unique (hc3 : c ≤ 3) (ho : Oriented T root S c v) {a : Fin 4} {B : Finset (Fin 3)}
    (hB : (a, B) ∈ marks c) :
    ∃ x, (root x = v a ∧ missPos S c v x = B) ∧
      ∀ y, root y = v a ∧ missPos S c v y = B → y = x := by
  have hcases : ∀ c ≤ 3, ∀ q ∈ marks c, 0 < c ∧ q.1.val ≤ c ∧ (q.2 = ∅ ∨
      (∃ e : Fin 3, q.2 = {e} ∧ e.val < c ∧ 0 < q.1.val ∧ q.1.val < c ∧
        (q.1.val = e.val ∨ q.1.val = e.val + 1)) ∨
      (c = 2 ∧ q = (2, {0})) ∨ (c = 3 ∧ q = (0, {1})) ∨ (c = 3 ∧ q = (3, {1}))) := by
    intro c hc; interval_cases c <;> decide
  obtain ⟨h0, ha, hq⟩ := hcases c hc3 _ hB
  have hmem : ∀ b ≤ c, v b ∈ C := fun b hb => (hv.mem _).2 ⟨b, hb, rfl⟩
  have wit : ∀ b, 0 < b → b < c → ∀ a : Fin 4, a.val ≤ c → (∀ x, v b ∈ charged T root S x →
      root x = v a ∧ missPos S c v x = B) →
      (∀ x, root x = v a → missPos S c v x = B → v b ∈ charged T root S x) →
      ∃ x, (root x = v a ∧ missPos S c v x = B) ∧
        ∀ y, root y = v a ∧ missPos S c v y = B → y = x := by
    intro b hb hb' a _ h1 h2
    obtain ⟨x, hx, hu⟩ := ht.exists_charged hC hv hb hb'
    exact ⟨x, h1 x hx, fun y hy => hu y (h2 y hy.1 hy.2)⟩
  have back : ∀ x (a b : ℕ), a ≤ c → b ≤ c → root x = v a → (a + 1 = b ∨ b + 1 = a) →
      missPos S c v x ≠ ∅ → (∀ e ∈ missPos S c v x, a ≠ e.val ∧ a ≠ e.val + 1) →
      v b ∈ charged T root S x := by
    intro x a b ha hb hx hab h1 h2
    have h3 : ∀ e < c, (a = e ∨ a = e + 1) → edgeAt v e ∉ S x := fun e he h3 h4 => by
      have := h2 ⟨e, by omega⟩ (mem_missPos.2 ⟨he, h4⟩)
      simp only at this; omega
    have h4 : s(v a, v b) ∉ S x := by
      rw [edge_swap ht hC hv hab]; exact h3 _ (by omega) (by omega)
    rcases ht.seen_cases hC hv ha hx with h5 | ⟨e, he, h5, h6⟩ | h5
    · refine absurd ?_ h1
      ext e; rw [mem_missPos, h5]; simp
    · exact absurd (by rw [h6]; exact mem_singleton_self _) (h3 e he (by omega))
    · exact h5 b hb hab h4
  simp only [Prod.mk.injEq] at hq ha
  rcases hq with h1 | ⟨e, rfl, he, h1, h2, h3⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · subst h1
    refine ⟨p.f (v a), ⟨p.root_f _, ?_⟩, fun y ⟨hy1, hy2⟩ => ?_⟩
    · ext e; rw [mem_missPos, p.miss_f]; simp
    · rw [← hy1]
      refine ht.eq_f h ?_ (by_contra fun hne => ?_)
      · rw [hy1, hv.card_inc hC ha]; split_ifs <;> omega
      · obtain ⟨e, he⟩ := nonempty_iff_ne_empty.2 hne
        obtain ⟨b, hb, rfl⟩ := missed_subset ht h hC hv (by rw [hy1]; exact hmem a ha) he
        have : (⟨b, by omega⟩ : Fin 3) ∈ missPos S c v y := mem_missPos.2 ⟨hb, he⟩
        rw [hy2] at this; simp at this
  · have hinc : edgeAt v e.val ∈ inc T (v a) :=
      mem_inc.2 ⟨hv.edge_mem he, (hv.mem_edgeAt he ha).2 h3⟩
    have hpos : ∀ y, S y = {edgeAt v e.val} → missPos S c v y = {e} := fun y hy => by
      ext e'
      rw [mem_missPos, hy, mem_singleton, mem_singleton]
      constructor
      · rintro ⟨h8, h9⟩; exact Fin.ext (hv.edgeAt_inj h8 he h9)
      · rintro rfl; exact ⟨he, rfl⟩
    refine ⟨p.g (v a) (edgeAt v e.val), ⟨p.root_g _ _ hinc, hpos _ (p.miss_g _ _ hinc)⟩,
      fun y ⟨hy1, hy2⟩ => ?_⟩
    have hSy : S y = {edgeAt v e.val} := by
      rw [← p.miss_g _ _ hinc]
      refine missPos_inj ht h hC hv hc3 (by rw [hy1]; exact hmem a ha)
        (by rw [p.root_g _ _ hinc]; exact hmem a ha) ?_
      rw [hy2, hpos _ (p.miss_g _ _ hinc)]
    obtain ⟨m, m', hmm, hm, hm', h4⟩ : ∃ m m', m ≠ m' ∧ T.Adj (v a) m ∧ T.Adj (v a) m' ∧
        edgeAt v e.val = s(v a, m) := by
      rcases h3 with h3 | h3
      · refine ⟨v (a.val + 1), v (a.val - 1), fun h => ?_, (hv.adj _ ha _ (by omega)).2 (by omega),
          (hv.adj _ ha _ (by omega)).2 (by omega), by rw [h3]; rfl⟩
        have := hv.inj _ (by omega) _ (by omega) h; omega
      · refine ⟨v e.val, v (a.val + 1), fun h => ?_, (hv.adj _ ha _ (by omega)).2 (by omega),
          (hv.adj _ ha _ (by omega)).2 (by omega), by rw [h3, Sym2.eq_swap]; rfl⟩
        have := hv.inj _ (by omega) _ (by omega) h; omega
    have h5 := ht.eq_g h (x := y) (a := m) (b := m') (by rw [hy1]; exact hm') hmm
      (by rw [hSy, h4, hy1])
    rw [h5, hy1, h4]
  · refine wit 1 (by omega) (by omega) 2 (by simp) (fun x hx => ?_) fun x h1 h2 =>
      back x 2 1 (by omega) (by omega) h1 (by omega) (by rw [h2]; simp) (by rw [h2]; simp)
    rcases missPos_charged ht h hC hv hc3 ho (by omega) hx with ⟨-, -, h2, h3⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact ⟨h2, h3⟩
    · omega
    · omega
  · refine wit 1 (by omega) (by omega) 0 (by simp) (fun x hx => ?_) fun x h1 h2 =>
      back x 0 1 (by omega) (by omega) h1 (by omega) (by rw [h2]; simp) (by rw [h2]; simp)
    rcases missPos_charged ht h hC hv hc3 ho (by omega) hx with ⟨h1, -⟩ | ⟨-, -, h2, h3⟩ |
      ⟨-, h1, -⟩
    · omega
    · exact ⟨h2, h3⟩
    · omega
  · refine wit 2 (by omega) (by omega) 3 (by simp) (fun x hx => ?_) fun x h1 h2 =>
      back x 3 2 (by omega) (by omega) h1 (by omega) (by rw [h2]; simp) (by rw [h2]; simp)
    rcases missPos_charged ht h hC hv hc3 ho (by omega) hx with ⟨h1, -⟩ | ⟨-, h1, -⟩ |
      ⟨-, -, h2, h3⟩
    · omega
    · omega
    · exact ⟨h2, h3⟩

end Local

end ChromaticTuranSecondLayer

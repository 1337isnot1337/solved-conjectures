import Conjectures.ChromaticTuranSecondLayer.Global
import Conjectures.ChromaticTuranSecondLayer.Extremal

/-!
# Arranging a tight rule system along the extremal block lengths
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset
open scoped Classical

/-- Functions with equal fiber sizes differ by a bijection. -/
lemma exists_equiv_of_fibers {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ] (f : α → γ) (g : β → γ)
    (h : ∀ c, #(univ.filter fun a => f a = c) = #(univ.filter fun b => g b = c)) :
    ∃ e : α ≃ β, ∀ a, g (e a) = f a := by
  have e1 : ∀ c, {a // f a = c} ≃ {b // g b = c} := fun c =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; convert h c)
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight e1).trans
    (Equiv.sigmaFiberEquiv g)), fun a => ?_⟩
  exact (e1 (f a) ⟨a, rfl⟩).2

lemma two_values {δ : Type*} [Fintype δ] {f : δ → ℕ} {q : ℕ} (hf : ∀ a, f a = q ∨ f a = q + 1) :
    ∑ a, f a = Fintype.card δ * q + #(univ.filter fun a => f a = q + 1) ∧
      #(univ.filter fun a => f a = q) + #(univ.filter fun a => f a = q + 1) = Fintype.card δ ∧
      ∀ c, c ≠ q → c ≠ q + 1 → #(univ.filter fun a => f a = c) = 0 := by
  refine ⟨?_, ?_, fun c h1 h2 =>
    card_eq_zero.2 (filter_eq_empty_iff.2 fun a _ h => by have := hf a; omega)⟩
  · rw [card_filter, ← smul_eq_mul, ← card_univ, ← sum_const, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rcases hf a with h | h <;> simp [h]
  · rw [← card_univ, ← card_filter_add_card_filter_not (s := univ) fun a => f a = q]
    congr 2
    refine filter_congr fun a _ => ?_
    have := hf a; omega

/-- Two families with values `q`, `q + 1`, equal sizes and equal sums differ by a bijection. -/
lemma exists_equiv_two {α β : Type*} [Fintype α] [Fintype β] {f : α → ℕ} {g : β → ℕ} {q : ℕ}
    (hf : ∀ a, f a = q ∨ f a = q + 1) (hg : ∀ b, g b = q ∨ g b = q + 1)
    (hc : Fintype.card α = Fintype.card β) (hs : ∑ a, f a = ∑ b, g b) :
    ∃ e : α ≃ β, ∀ a, g (e a) = f a := by
  obtain ⟨a1, a2, a3⟩ := two_values hf
  obtain ⟨b1, b2, b3⟩ := two_values hg
  rw [hc] at a1 a2
  refine exists_equiv_of_fibers f g fun c => ?_
  by_cases h1 : c = q
  · subst h1; omega
  · by_cases h2 : c = q + 1
    · subst h2; omega
    · rw [a3 c h1 h2, b3 c h1 h2]

/-- The orientation of a block with one or three exceptional vertices is normalized: the first
half is at least as large as the second half. -/
def Normal (c : ℕ) (f : ℕ → ℕ) : Prop :=
  (c = 1 → f 1 ≤ f 0) ∧ (c = 3 → f 3 < f 0 ∨ f 3 = f 0 ∧ f 2 ≤ f 1)

lemma normal_or (c : ℕ) (f : ℕ → ℕ) : Normal c f ∨ (c ≠ 2 ∧ Normal c fun a => f (c - a)) := by
  unfold Normal
  by_cases h1 : c = 1
  · subst h1; simp; omega
  · by_cases h3 : c = 3
    · subst h3; simp; omega
    · left; exact ⟨fun h => absurd h h1, fun h => absurd h h3⟩

variable {P R : Type*} [Fintype P] [Fintype R] {T : SimpleGraph P} {root : R → P}
  {S : R → Finset (Sym2 P)} {p : Picks T root S}

lemma exists_normal (ht : Tightened p) (h : RuleSys T root S) {C : Finset P} (hC : C ∈ comps T)
    {c : ℕ} (hc : #C = c + 1) (hc3 : c ≤ 3) (hdeg : ∀ i ∈ C, #(inc T i) ≤ 2) (f : P → ℕ) :
    ∃ v, PathOn T C c v ∧ Oriented T root S c v ∧ Normal c fun a => f (v a) := by
  obtain ⟨v, hv, ho⟩ := exists_oriented ht hC h hc hc3 hdeg
  rcases normal_or c fun a => f (v a) with h1 | ⟨h2, h1⟩
  · exact ⟨v, hv, ho, h1⟩
  · refine ⟨_, hv.reverse, ⟨fun h3 => absurd h3 h2, fun h3 => ?_⟩, h1⟩
    subst h3
    exact ⟨fun x hx => (ho.2 rfl).2 x hx, fun x hx => (ho.2 rfl).1 x hx⟩

/-- The size of a part is the number of its ordinary vertices plus the number of its marks. -/
lemma size_eq (ht : Tightened p) (h : RuleSys T root S) {C : Finset P} (hC : C ∈ comps T) {c : ℕ}
    (hc3 : c ≤ 3) {v : ℕ → P} (hv : PathOn T C c v) (ho : Oriented T root S c v) {a : Fin 4}
    (ha : a.val ≤ c) : size root (v a)
      = #(univ.filter fun x => root x = v a ∧ missPos S c v x = ends c a) + mk c a := by
  rw [size, ← card_filter_add_card_filter_not (s := univ.filter fun x => root x = v a)
    fun x => missPos S c v x = ends c a, filter_filter, filter_filter, mk]
  congr 1
  refine card_bij (fun x _ => (a, missPos S c v x)) (fun x hx => ?_) (fun x hx y hy hxy => ?_)
    fun y hy => ?_
  · obtain ⟨h1, h2⟩ := (mem_filter.1 hx).2
    exact mem_filter.2 ⟨(type_mem ht h hC hv hc3 ho ha h1).resolve_left h2, rfl⟩
  · obtain ⟨h1, h2⟩ := (mem_filter.1 hx).2
    obtain ⟨z, -, hu⟩ := mark_unique ht h hC hv hc3 ho
      ((type_mem ht h hC hv hc3 ho ha h1).resolve_left h2)
    rw [hu x ⟨h1, rfl⟩, hu y ⟨(mem_filter.1 hy).2.1, (Prod.ext_iff.1 hxy).2.symm⟩]
  · obtain ⟨h1, h2⟩ := mem_filter.1 hy
    obtain ⟨b, B⟩ := y
    simp only at h2
    subst h2
    obtain ⟨x, ⟨h3, h4⟩, -⟩ := mark_unique ht h hC hv hc3 ho h1
    refine ⟨x, mem_filter.2 ⟨mem_univ _, h3, ?_⟩, by rw [h4]⟩
    rw [h4]; exact (marks_ord hc3 h1).2

/-- **Arrangement.** A tight rule system whose components have the extremal sizes is the join of
path blocks with the extremal lengths. -/
theorem exists_arranged (ht : Tightened p) (h : RuleSys T root S) {r k : ℕ} (hk : 4 * k ≤ 3 * r)
    (hr : 0 < r) (hP : Fintype.card P = r) (hT : #T.edgeFinset = k)
    (hsize : ∀ C ∈ comps T, #C - 1 = k / (r - k) ∨ #C - 1 = k / (r - k) + 1)
    (hdeg : ∀ i, #(inc T i) ≤ 2) :
    ∃ v : Fin (r - k) → ℕ → P, (∀ b, Normal (len r k b) fun a => size root (v b a)) ∧
      (∀ b, ∀ a ∈ parts (len r k b), #(inc T (v b a)) = dg (len r k b) a ∧
        mk (len r k b) a < size root (v b a)) ∧
      Nonempty (ruleGraph T root S ≃g blow (joinGraph (len r k))
        (joinWeight (len r k) fun b a => size root (v b a) - mk (len r k b) a)) := by
  have hcard := card_comps h.acyclic
  rw [hT, hP] at hcard
  obtain ⟨e, he⟩ := exists_equiv_two (f := len r k) (g := fun C : {C // C ∈ comps T} => #C.1 - 1)
    len_cases (fun C => hsize C.1 C.2) (by rw [Fintype.card_fin, Fintype.card_coe]; omega) (by
      rw [len_sum (by omega), sum_coe_sort (comps T) fun C => #C - 1, sum_size_comps h.acyclic, hT])
  have hpos : ∀ C ∈ comps T, 0 < #C := fun C hC => by
    obtain ⟨j, -, rfl⟩ := mem_image.1 hC
    exact card_pos.2 ⟨j, comp_self j⟩
  have hC : ∀ b, #(e b).1 = len r k b + 1 := fun b => by
    have := he b; have := hpos _ (e b).2; omega
  choose v hv ho hn using fun b => exists_normal ht h (e b).2 (hC b) (len_le hk b)
    (fun i _ => hdeg i) (size root)
  have L : Layout T root S (len r k) (fun b => (e b).1) v :=
    { le := len_le hk
      mem := fun b => (e b).2
      inj := fun b b' hb => e.injective (Subtype.ext hb)
      cover := fun i => ⟨e.symm ⟨comp T i, comp_mem_comps i⟩, by
        rw [Equiv.apply_symm_apply]; exact comp_self i⟩
      path := hv
      oriented := ho }
  refine ⟨v, hn, fun b a ha => ?_, L.exists_iso_join ht h fun b a ha => ?_⟩
  · have ha' := mem_parts.1 ha
    constructor
    · rw [(hv b).card_inc (e b).2 ha']
      have h1 : ∀ c ≤ 3, ∀ a : Fin 4, a.val ≤ c →
          ((if a.val < c then 1 else 0) + if 0 < a.val then 1 else 0) = dg c a := by
        intro c hc; interval_cases c <;> decide
      exact h1 _ (len_le hk b) a ha'
    · rw [size_eq ht h (e b).2 (len_le hk b) (hv b) (ho b) ha']
      obtain ⟨x, hx, hS⟩ := h.ord (v b a)
      have h2 : 0 < #(univ.filter fun x => root x = v b a ∧ missPos S (len r k b) (v b) x
          = ends (len r k b) a) := by
        refine card_pos.2 ⟨x, mem_filter.2 ⟨mem_univ _, hx, missPos_eq ht (e b).2 (hv b)
          (fun e' he' => ?_) fun e' he' => (mem_filter.1 he').2.1⟩⟩
        rw [hS _ ((hv b).edge_mem he')]
        constructor
        · intro h3
          refine mem_filter.2 ⟨mem_univ _, he', ?_⟩
          rcases Sym2.mem_iff.1 h3 with h4 | h4
          · exact Or.inl ((hv b).inj _ ha' _ (by omega) h4).symm
          · exact Or.inr ((hv b).inj _ ha' _ (by omega) h4).symm
        · intro h3
          rcases (mem_filter.1 h3).2.2 with h4 | h4
          · unfold edgeAt; rw [h4]; exact Sym2.mem_mk_left _ _
          · unfold edgeAt; rw [h4]; exact Sym2.mem_mk_right _ _
      omega
  · rw [size_eq ht h (e b).2 (len_le hk b) (hv b) (ho b) ha]; omega

end ChromaticTuranSecondLayer

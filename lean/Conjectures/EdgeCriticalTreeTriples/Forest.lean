import Conjectures.EdgeCriticalTreeTriples.Failures
import Mathlib.Combinatorics.Pigeonhole

/-!
# The repeated forest lemma
-/

namespace EdgeCriticalTreeTriples

open Finset

universe u

section local_
variable {V : Type*} [DecidableEq V]

/-- Average degree above `i` persists in a subgraph whose degrees all exceed `i / 2`. -/
lemma exists_core (N : V → Finset V) (hN : ∀ x y, y ∈ N x → x ∈ N y) (hirr : ∀ x, x ∉ N x)
    (i : ℕ) (L : Finset V) (h : i * #L < ∑ x ∈ L, #(N x ∩ L)) :
    ∃ L' ⊆ L, i * #L' < ∑ x ∈ L', #(N x ∩ L') ∧ ∀ x ∈ L', i < 2 * #(N x ∩ L') := by
  induction hm : #L generalizing L with
  | zero =>
    rw [card_eq_zero] at hm
    subst hm; simp at h
  | succ m ih =>
    by_cases hd : ∀ x ∈ L, i < 2 * #(N x ∩ L)
    · exact ⟨L, subset_rfl, h, hd⟩
    push Not at hd
    obtain ⟨x, hx, hxd⟩ := hd
    have hc : #(L.erase x) = m := by rw [card_erase_of_mem hx, hm]; rfl
    have e1 := add_sum_erase L (fun y => #(N y ∩ L)) hx
    have e2 : ∑ y ∈ L.erase x, #(N y ∩ L) =
        ∑ y ∈ L.erase x, #(N y ∩ L.erase x) + #(N x ∩ L) := by
      have : #(N x ∩ L) = ∑ y ∈ L.erase x, if x ∈ N y then 1 else 0 := by
        rw [← card_filter]
        congr 1; ext y
        simp only [mem_inter, mem_filter, mem_erase]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨fun h => hirr x (h ▸ h1), h2⟩, hN _ _ h1⟩
        · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨hN _ _ h3, h2⟩
      rw [this, ← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      by_cases hxy : x ∈ N y
      · rw [inter_erase, ite_eq_left hxy, card_erase_add_one (mem_inter.2 ⟨hxy, hx⟩)]
      · rw [inter_erase, ite_eq_right hxy, erase_eq_of_notMem (by simp [hxy])]; rfl
    rw [hm, mul_add, mul_one] at h
    obtain ⟨L', h1, h2⟩ := ih (L.erase x) (by rw [hc]; omega) hc
    exact ⟨L', h1.trans (erase_subset _ _), h2⟩

/-- A graph of average degree above `i` contains every double star with at most `i` leaves. -/
lemma exists_doubleStar (N : V → Finset V) (hN : ∀ x y, y ∈ N x → x ∈ N y)
    (hirr : ∀ x, x ∉ N x) (i : ℕ) (L : Finset V) (h : i * #L < ∑ x ∈ L, #(N x ∩ L)) (d₁ d₂ : ℕ)
    (hd : d₁ + d₂ ≤ i) :
    ∃ x ∈ L, ∃ z ∈ N x ∩ L, ∃ A ⊆ N x ∩ L, ∃ B ⊆ N z ∩ L, #A = d₁ ∧ #B = d₂ ∧ z ∉ A ∧ x ∉ B ∧
      Disjoint A B := by
  obtain ⟨L', hL', h1, h2⟩ := exists_core N hN hirr i L h
  have hsub : ∀ x, N x ∩ L' ⊆ N x ∩ L := fun x => inter_subset_inter_left hL'
  obtain ⟨x, hx, hxd⟩ : ∃ x ∈ L', i < #(N x ∩ L') := by
    by_contra! hcon
    have := sum_le_card_nsmul _ _ _ hcon
    rw [smul_eq_mul, mul_comm] at this; omega
  obtain ⟨z, hz⟩ := card_pos.1 (by omega : 0 < #(N x ∩ L'))
  have hzL := (mem_inter.1 hz).2
  have hxz : x ∈ N z ∩ L' := mem_inter.2 ⟨hN _ _ (mem_inter.1 hz).1, hx⟩
  have hzd := h2 z hzL
  -- the smaller group of leaves goes to `z`
  have key : ∀ s l, s ≤ l → s + l ≤ i → ∃ A ⊆ N x ∩ L', ∃ B ⊆ N z ∩ L', #A = l ∧ #B = s ∧
      z ∉ A ∧ x ∉ B ∧ Disjoint A B := by
    intro s l hsl hsi
    obtain ⟨B, hB, hBc⟩ := exists_subset_card_eq (s := (N z ∩ L').erase x) (n := s)
      (by rw [card_erase_of_mem hxz]; omega)
    obtain ⟨A, hA, hAc⟩ := exists_subset_card_eq (s := (N x ∩ L').erase z \ B) (n := l) (by
      have := le_card_sdiff B ((N x ∩ L').erase z)
      rw [card_erase_of_mem hz] at this; omega)
    refine ⟨A, (hA.trans sdiff_subset).trans (erase_subset _ _), B, hB.trans (erase_subset _ _),
      hAc, hBc, fun h => ?_, fun h => ?_, ?_⟩
    · exact (mem_erase.1 (mem_sdiff.1 (hA h)).1).1 rfl
    · exact (mem_erase.1 (hB h)).1 rfl
    · exact disjoint_left.2 fun a ha => (mem_sdiff.1 (hA ha)).2
  rcases le_total d₂ d₁ with hle | hle
  · obtain ⟨A, hA, B, hB, h3⟩ := key d₂ d₁ hle (by omega)
    exact ⟨x, hL' hx, z, hsub x hz, A, hA.trans (hsub x), B, hB.trans (hsub z), h3⟩
  · obtain ⟨A, hA, B, hB, h3, h4, h5, h6, h7⟩ := key d₁ d₂ hle hd
    exact ⟨z, hL' hzL, x, hsub z hxz, B, hB.trans (hsub z), A, hA.trans (hsub x), h4, h3, h6, h5,
      h7.symm⟩

end local_

variable {α : Type*} [Fintype α] [DecidableEq α] {T : SimpleGraph α} [DecidableRel T.Adj] {M t : ℕ}

namespace TreeData
variable (D : TreeData T t)

/-- The vertex carries a matching edge. -/
def Dbl (a : α) : Prop := a ∉ D.I ∧ D.mate a ≠ a

instance (a : α) : Decidable (D.Dbl a) := inferInstanceAs (Decidable (_ ∧ _))

/-- The vertices of the component at `a`: the centre `(false, none)` and its leaves, and for a
matching edge also the second centre `(true, none)` and its leaves. -/
def keys (a : α) : Finset (Bool × Option α) :=
  insert (false, none) ((D.dg a).image (fun b => (false, some b)) ∪
    if D.Dbl a then insert (true, none) ((D.dg (D.mate a)).image fun b => (true, some b)) else ∅)

lemma mem_keys {a : α} {s : Bool} {o : Option α} : (s, o) ∈ D.keys a ↔
    (s = false ∧ (o = none ∨ ∃ b ∈ D.dg a, o = some b)) ∨
      (s = true ∧ D.Dbl a ∧ (o = none ∨ ∃ b ∈ D.dg (D.mate a), o = some b)) := by
  by_cases h : D.Dbl a <;> cases s <;> cases o <;> simp [keys, h, eq_comm]

/-- `Φ` is a copy of the component at `a` in the graph with neighbourhoods `G`. -/
def IsComp (a : α) (G : V → Finset V) (Φ : Bool × Option α → V) : Prop :=
  Set.InjOn Φ (D.keys a) ∧ (∀ b ∈ D.dg a, Φ (false, some b) ∈ G (Φ (false, none))) ∧
    (D.Dbl a → Φ (true, none) ∈ G (Φ (false, none)) ∧
      ∀ b ∈ D.dg (D.mate a), Φ (true, some b) ∈ G (Φ (true, none)))

lemma dg_card_le (a : α) : #(D.dg a) ≤ #D.I := card_le_card fun _ hb => (mem_dg.1 hb).1

lemma dg_mate_card_le {a : α} (h : D.Dbl a) : #(D.dg a) + #(D.dg (D.mate a)) ≤ #D.I := by
  rw [← card_union_of_disjoint]
  · exact card_le_card (union_subset (fun _ hb => (mem_dg.1 hb).1) fun _ hb => (mem_dg.1 hb).1)
  · exact disjoint_left.2 fun _ hb hb' =>
      D.nbr_disj a h.1 h.2 _ (mem_dg.1 hb).2 (mem_dg.1 hb').2

/-- A graph of average degree above `|I|` contains the component at `a`, inside the ball of
radius two about its centre. -/
lemma exists_isComp {V : Type*} [DecidableEq V] (N : V → Finset V)
    (hN : ∀ x y, y ∈ N x → x ∈ N y) (hirr : ∀ x, x ∉ N x) (L : Finset V)
    (h : #D.I * #L < ∑ x ∈ L, #(N x ∩ L)) (a : α) :
    ∃ Φ : Bool × Option α → V, Φ (false, none) ∈ L ∧ D.IsComp a (fun x => N x ∩ L) Φ ∧
      ∀ s, Φ s ∈ ball N (Φ (false, none)) := by
  classical
  obtain ⟨x, hx, z, hz, A, hA, B, hB, hAc, hBc, hzA, hxB, hAB⟩ := exists_doubleStar N hN hirr
    #D.I L h #(D.dg a) (if D.Dbl a then #(D.dg (D.mate a)) else 0) (by
      split_ifs with hd
      · exact D.dg_mate_card_le hd
      · simpa using D.dg_card_le a)
  have : Nonempty V := ⟨x⟩
  obtain ⟨l, hl, hlA⟩ := exists_injOn (D.dg a) A hAc.ge
  obtain ⟨l', hl'⟩ : ∃ l' : α → V, D.Dbl a → Set.InjOn l' (D.dg (D.mate a)) ∧
      ∀ b ∈ D.dg (D.mate a), l' b ∈ B := by
    by_cases hd : D.Dbl a
    · rw [ite_eq_left hd] at hBc
      obtain ⟨l', h1, h2⟩ := exists_injOn _ B hBc.ge
      exact ⟨l', fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ => x, fun h => absurd h hd⟩
  let Φ : Bool × Option α → V := fun p => match p with
    | (false, none) => x
    | (false, some b) => if b ∈ D.dg a then l b else x
    | (true, none) => z
    | (true, some b) => if D.Dbl a ∧ b ∈ D.dg (D.mate a) then l' b else x
  have Φ1 : ∀ b ∈ D.dg a, Φ (false, some b) = l b := fun b hb => ite_eq_left hb
  have Φ2 : D.Dbl a → ∀ b ∈ D.dg (D.mate a), Φ (true, some b) = l' b := fun hd b hb =>
    ite_eq_left ⟨hd, hb⟩
  have hxA : x ∉ A := fun h => hirr x (mem_inter.1 (hA h)).1
  have hzB : z ∉ B := fun h => hirr z (mem_inter.1 (hB h)).1
  have hxz : x ≠ z := fun h => hirr x (by rw [← h] at hz; exact (mem_inter.1 hz).1)
  have hAB' : ∀ b ∈ A, ∀ c ∈ B, b ≠ c := fun b hb c hc h => disjoint_left.1 hAB hb (h ▸ hc)
  have nm : ∀ {u w : V} {B : Finset V}, u ∉ B → w ∈ B → u ≠ w := fun h h' h'' => h (h'' ▸ h')
  refine ⟨Φ, hx, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨s, o⟩ hp ⟨s', o'⟩ hp' heq
    rcases D.mem_keys.1 (mem_coe.1 hp) with ⟨rfl, rfl | ⟨b, hb, rfl⟩⟩ |
        ⟨rfl, hd, rfl | ⟨b, hb, rfl⟩⟩ <;>
      rcases D.mem_keys.1 (mem_coe.1 hp') with ⟨rfl, rfl | ⟨c, hc, rfl⟩⟩ |
        ⟨rfl, hd', rfl | ⟨c, hc, rfl⟩⟩
    · rfl
    · rw [Φ1 c hc] at heq; exact absurd heq (nm hxA (hlA c hc))
    · exact absurd heq hxz
    · rw [Φ2 hd' c hc] at heq; exact absurd heq (nm hxB ((hl' hd').2 c hc))
    · rw [Φ1 b hb] at heq; exact absurd heq (nm hxA (hlA b hb)).symm
    · rw [Φ1 b hb, Φ1 c hc] at heq; rw [hl hb hc heq]
    · rw [Φ1 b hb] at heq; exact absurd heq (nm hzA (hlA b hb)).symm
    · rw [Φ1 b hb, Φ2 hd' c hc] at heq
      exact absurd heq (hAB' _ (hlA b hb) _ ((hl' hd').2 c hc))
    · exact absurd heq.symm hxz
    · rw [Φ1 c hc] at heq; exact absurd heq (nm hzA (hlA c hc))
    · rfl
    · rw [Φ2 hd' c hc] at heq; exact absurd heq (nm hzB ((hl' hd').2 c hc))
    · rw [Φ2 hd b hb] at heq; exact absurd heq (nm hxB ((hl' hd).2 b hb)).symm
    · rw [Φ2 hd b hb, Φ1 c hc] at heq
      exact absurd heq.symm (hAB' _ (hlA c hc) _ ((hl' hd).2 b hb))
    · rw [Φ2 hd b hb] at heq; exact absurd heq (nm hzB ((hl' hd).2 b hb)).symm
    · rw [Φ2 hd b hb, Φ2 hd c hc] at heq; rw [(hl' hd).1 hb hc heq]
  · intro b hb; rw [Φ1 b hb]; exact hA (hlA b hb)
  · intro hd
    exact ⟨hz, fun b hb => by rw [Φ2 hd b hb]; exact hB ((hl' hd).2 b hb)⟩
  · have hzb : z ∈ ball N x := nbr_mem_ball (mem_inter.1 hz).1
    rintro ⟨_ | _, _ | b⟩
    · exact self_mem_ball x
    · by_cases hb : b ∈ D.dg a
      · rw [Φ1 b hb]; exact nbr_mem_ball (mem_inter.1 (hA (hlA b hb))).1
      · simp only [Φ, hb, ite_false]; exact self_mem_ball x
    · exact hzb
    · by_cases hb : D.Dbl a ∧ b ∈ D.dg (D.mate a)
      · rw [Φ2 hb.1 b hb.2]
        exact nbr2_mem_ball (mem_inter.1 hz).1 (mem_inter.1 (hB ((hl' hb.1).2 b hb.2))).1
      · simp only [Φ, hb, ite_false]; exact self_mem_ball x

/-- The excess of a graph inside `L` over average degree `|I|`, in ordered pairs. -/
def gexcess {V : Type*} [DecidableEq V] (G : V → Finset V) (L : Finset V) : ℕ :=
  ∑ x ∈ L, #(G x ∩ L) - #D.I * #L

/-- The excess of the graph at `y` inside `L y`. -/
def excess {V : Type*} [Fintype V] [DecidableEq V] (H : Finset (Finset V)) (M : ℕ)
    (U : Finset V) (L : V → Finset V) (y : V) : ℕ :=
  D.gexcess (fun x => oneHv H M U x y) (L y)

omit [Fintype α] [DecidableEq α] in
/-- The graphs `G y`, given by their neighbourhoods, lie in one graph `N`, and every edge of
`G y` forms a triple with `y`. -/
def LinkFam {V : Type*} [DecidableEq V] (H : Finset (Finset V)) (N : V → Finset V)
    (G : V → V → Finset V) : Prop :=
  (∀ x y, y ∈ N x → x ∈ N y) ∧ (∀ y x z, z ∈ G y x → x ∈ G y z) ∧
    ∀ y x z, z ∈ G y x → z ∈ N x ∧ {x, z, y} ∈ H

/-- Copies of all components, at centres that are far apart, occurring for `t + 1` common indices
give the expansion. -/
theorem of_common_forest {V : Type*} [Fintype V] [DecidableEq V] {H : Finset (Finset V)}
    {N : V → Finset V} {G : V → V → Finset V} (hG : LinkFam H N G)
    (hH : IsTripleSystem H) (hM : Big α M) (Φ : α → Bool × Option α → V)
    (hball : ∀ a s, Φ a s ∈ ball N (Φ a (false, none)))
    (hfar : ∀ a b, a ≠ b → Φ b (false, none) ∉ farBall N (Φ a (false, none)))
    (Y : Finset V) (hY : t + 1 ≤ #Y)
    (hΦ : ∀ a, ∀ y ∈ Y, D.IsComp a (G y) (Φ a)) :
    ContainsExpansion T H := by
  classical
  obtain ⟨e, he, heu⟩ := exists_order D.u
  have : Nonempty V := ⟨Φ D.u (false, none)⟩
  have hsym := hG.1
  obtain ⟨ω, hω, hωY⟩ := exists_injOn (D.I ∪ D.heads e) Y
    (by rw [card_I_union_heads he]; exact hY)
  -- the component and the side of a vertex outside `I`
  let κ : α → α × Bool := fun x => if x ∈ D.heads e then (D.mate x, true) else (x, false)
  have κh : ∀ x ∈ D.heads e, κ x = (D.mate x, true) := fun x hx => ite_eq_left hx
  have κn : ∀ x, x ∉ D.heads e → κ x = (x, false) := fun x hx => ite_eq_right hx
  let loc : α → Option α → V := fun x o => Φ (κ x).1 ((κ x).2, o)
  have hdbl : ∀ x ∈ D.heads e, D.Dbl (D.mate x) := by
    intro x hx
    have hxI := (mem_heads.1 hx).1
    refine ⟨D.mate_notMem x hxI, ?_⟩
    rw [D.mate_mate x hxI]; exact (mate_ne hx).symm
  -- valid keys
  let K : α → Finset (Option α) := fun x => insert none ((D.dg x).image some)
  have hK : ∀ x o, o ∈ K x ↔ o = none ∨ ∃ b ∈ D.dg x, o = some b := by
    intro x o; simp [K, eq_comm]
  have hkeys : ∀ x, x ∉ D.I → ∀ o ∈ K x, ((κ x).2, o) ∈ D.keys (κ x).1 := by
    intro x hx o ho
    rw [hK] at ho
    by_cases h : x ∈ D.heads e
    · rw [κh x h, D.mem_keys]
      refine .inr ⟨rfl, hdbl x h, ?_⟩
      simp only [D.mate_mate x hx]; exact ho
    · rw [κn x h, D.mem_keys]; exact .inl ⟨rfl, ho⟩
  have hleaf : ∀ x, x ∉ D.I → ∀ b ∈ D.dg x, ∀ y ∈ Y,
      loc x (some b) ∈ G y (loc x none) := by
    intro x hx b hb y hy
    by_cases h : x ∈ D.heads e
    · simp only [loc, κh x h]
      refine ((hΦ (D.mate x) y hy).2.2 (hdbl x h)).2 b ?_
      rwa [D.mate_mate x hx]
    · simp only [loc, κn x h]; exact (hΦ x y hy).2.1 b hb
  obtain ⟨y₀, hy₀⟩ : Y.Nonempty := card_pos.1 (by omega)
  have hloc : ∀ x, x ∉ D.I → ∀ x', x' ∉ D.I → ∀ o ∈ K x, ∀ o' ∈ K x', loc x o = loc x' o' →
      x = x' ∧ o = o' := by
    intro x hx x' hx' o ho o' ho' h
    have hc : (κ x).1 = (κ x').1 := by
      by_contra hne
      have h' := hball (κ x').1 ((κ x').2, o')
      change Φ _ _ = Φ _ _ at h
      rw [← h] at h'
      exact hfar _ _ hne (mem_farBall_of_common hsym (hball _ _) h')
    have h1 := hkeys x hx o ho
    have h2 := hkeys x' hx' o' ho'
    simp only [loc] at h
    rw [← hc] at h h2
    have h3 := (hΦ _ y₀ hy₀).1 h1 h2 h
    simp only [Prod.mk.injEq] at h3
    refine ⟨?_, h3.2⟩
    by_cases hh : x ∈ D.heads e <;> by_cases hh' : x' ∈ D.heads e
    · rw [κh x hh, κh x' hh'] at hc
      rw [← D.mate_mate x hx, ← D.mate_mate x' hx']; exact congrArg _ hc
    · rw [κh x hh, κn x' hh'] at h3; simp at h3
    · rw [κn x hh, κh x' hh'] at h3; simp at h3
    · rw [κn x hh, κn x' hh'] at hc; exact hc
  have hlocY : ∀ x, x ∉ D.I → ∀ o ∈ K x, ∀ y ∈ Y, y ≠ loc x o := by
    intro x hx o ho y hy
    rcases (hK x o).1 ho with rfl | ⟨b, hb, rfl⟩
    · obtain ⟨b, hb⟩ := card_pos.1 (D.dg_pos hx)
      exact (triple_ne hH (hG.2.2 _ _ _ (hleaf x hx b hb y hy)).2).2.1.symm
    · exact (triple_ne hH (hG.2.2 _ _ _ (hleaf x hx b hb y hy)).2).2.2.symm
  have hnone : ∀ x, none ∈ K x := fun x => (hK x _).2 (.inl rfl)
  have hsome : ∀ x, ∀ b ∈ D.dg x, some b ∈ K x := fun x b hb => (hK x _).2 (.inr ⟨b, hb, rfl⟩)
  let S : Finset (α × α) := {q | q.1 ∈ D.I ∧ q.2 ∉ D.I ∧ T.Adj q.1 q.2}
  have hS : ∀ q ∈ S, q.1 ∈ D.I ∧ q.2 ∉ D.I ∧ T.Adj q.1 q.2 := fun q hq => by
    simpa [S] using hq
  have hSd : ∀ q ∈ S, q.1 ∈ D.dg q.2 := fun q hq => mem_dg.2 ⟨(hS q hq).1, (hS q hq).2.2⟩
  let F : α → V := fun a => if a ∈ D.I then ω a else loc a none
  have FI : ∀ a ∈ D.I, F a = ω a := fun a ha => ite_eq_left ha
  have FJ : ∀ a, a ∉ D.I → F a = loc a none := fun a ha => ite_eq_right ha
  refine D.embed e he hM F ?_ ω (hω.mono (by simp)) ?_ ?_ S (fun q => loc q.2 (some q.1)) ?_ hS
    ?_ ?_ ?_ ?_
  · refine glue_injective D.I (hω.mono (by simp)) ?_ ?_
    · intro a ha b hb h
      exact (hloc a ha b hb _ (hnone a) _ (hnone b) h).1
    · intro a ha b hb
      exact hlocY b hb _ (hnone b) _ (hωY a (mem_union_left _ ha))
  · intro x hx a
    by_cases ha : a ∈ D.I
    · rw [FI a ha]
      intro h
      have := hω (mem_coe.2 (mem_union_right _ hx)) (mem_coe.2 (mem_union_left _ ha)) h
      exact (mem_heads.1 hx).1 (this ▸ ha)
    · rw [FJ a ha]; exact hlocY a ha _ (hnone a) _ (hωY x (mem_union_right _ hx))
  · intro x hx
    have hxI := (mem_heads.1 hx).1
    have hm := D.mate_notMem x hxI
    rw [FJ x hxI, FJ _ hm]
    simp only [loc, κh x hx, κn _ (mate_notMem_heads hxI hx)]
    rw [Finset.insert_comm]
    exact (hG.2.2 _ _ _ ((hΦ (D.mate x) _ (hωY x (mem_union_right _ hx))).2.2 (hdbl x hx)).1).2
  · intro q hq q' hq' h
    have h1 := hloc _ (hS q hq).2.1 _ (hS q' hq').2.1 _ (hsome _ _ (hSd q hq)) _
      (hsome _ _ (hSd q' hq')) h
    exact Prod.ext (Option.some_injective _ h1.2) h1.1
  · intro q hq a
    by_cases ha : a ∈ D.I
    · rw [FI a ha]
      exact (hlocY _ (hS q hq).2.1 _ (hsome _ _ (hSd q hq)) _ (hωY a (mem_union_left _ ha))).symm
    · rw [FJ a ha]
      intro h
      have := (hloc _ (hS q hq).2.1 _ ha _ (hsome _ _ (hSd q hq)) _ (hnone a) h).2
      simp at this
  · intro q hq x hx
    exact (hlocY _ (hS q hq).2.1 _ (hsome _ _ (hSd q hq)) _ (hωY x (mem_union_right _ hx))).symm
  · intro q hq
    rw [FI _ (hS q hq).1, FJ _ (hS q hq).2.1]
    have := (hG.2.2 _ _ _ (hleaf _ (hS q hq).2.1 _ (hSd q hq) _
      (hωY _ (mem_union_left _ (hS q hq).1)))).2
    rwa [Finset.pair_comm, Finset.insert_comm] at this
  · intro a ha x hx hax h
    exact absurd (by simp [S, ha, hx, hax]) h

/-- The possible centres `x` of a copy of the component at `a` in the graph `G`. -/
def Avail {V : Type*} [DecidableEq V] (N G : V → Finset V) (a : α) (x : V) : Prop :=
  ∃ Φ : Bool × Option α → V, Φ (false, none) = x ∧ D.IsComp a G Φ ∧ ∀ s, Φ s ∈ ball N x

omit [Fintype α] [DecidableEq α] in
lemma ball_mono' {V : Type*} [DecidableEq V] {N N' : V → Finset V} (h : ∀ x, N x ⊆ N' x) (x : V) :
    ball N x ⊆ ball N' x := by
  intro z hz
  simp only [ball, mem_insert, mem_union, mem_biUnion] at hz ⊢
  rcases hz with hz | hz | ⟨w, h1, h2⟩
  exacts [.inl hz, .inr (.inl (h _ hz)), .inr (.inr ⟨w, h _ h1, h _ h2⟩)]

open scoped Classical in
/-- A graph with large excess has many possible centres for every component. -/
theorem excess_le {V : Type*} [Fintype V] [DecidableEq V] {H : Finset (Finset V)}
    {N : V → Finset V} {G : V → V → Finset V} (hG : LinkFam H N G) {K : ℕ}
    (hH : IsTripleSystem H) (hK : ∀ x, #(N x) ≤ K) (L : Finset V) (y : V) (a : α) :
    D.gexcess (G y) L ≤ 2 * K * #{x ∈ L | D.Avail N (G y) a x} := by
  set S : Finset V := {x ∈ L | D.Avail N (G y) a x}
  have hN : ∀ x z, z ∈ G y x → x ∈ G y z := hG.2.1 y
  have hNh : ∀ x, G y x ⊆ N x := fun x z hz => (hG.2.2 y x z hz).1
  have hirr : ∀ x, x ∉ G y x := fun x hx => (triple_ne hH (hG.2.2 y x x hx).2).1 rfl
  have hNK : ∀ x, #(G y x) ≤ K := fun x => (card_le_card (hNh x)).trans (hK x)
  have hsmall : ∑ x ∈ L \ S, #(G y x ∩ (L \ S)) ≤ #D.I * #(L \ S) := by
    by_contra! hcon
    obtain ⟨Φ, h1, ⟨h2, h3, h4⟩, h5⟩ := D.exists_isComp (G y) hN hirr (L \ S) hcon a
    refine (mem_sdiff.1 h1).2 (mem_filter.2 ⟨(mem_sdiff.1 h1).1, Φ, rfl, ⟨h2, fun b hb =>
      (mem_inter.1 (h3 b hb)).1, fun hd => ⟨(mem_inter.1 (h4 hd).1).1, fun b hb =>
      (mem_inter.1 ((h4 hd).2 b hb)).1⟩⟩, fun s => ball_mono' hNh _ (h5 s)⟩)
  have e1 : ∑ x ∈ L, #(G y x ∩ L) ≤ ∑ x ∈ L \ S, #(G y x ∩ (L \ S)) + 2 * K * #S := by
    have h1 : ∑ x ∈ L, #(G y x ∩ L) = ∑ x ∈ L ∩ S, #(G y x ∩ L) +
        ∑ x ∈ L \ S, #(G y x ∩ L) := (sum_inter_add_sum_sdiff _ _ _).symm
    have h2 : ∑ x ∈ L ∩ S, #(G y x ∩ L) ≤ #S * K :=
      (sum_le_card_nsmul _ _ K fun x _ => (card_le_card inter_subset_left).trans (hNK x)).trans
        (by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_le_card inter_subset_right))
    have h3 : ∑ x ∈ L \ S, #(G y x ∩ L) ≤ ∑ x ∈ L \ S, #(G y x ∩ (L \ S)) +
        ∑ x ∈ L \ S, #(G y x ∩ S) := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      refine le_trans (card_le_card ?_) (card_union_le _ _)
      intro z hz
      simp only [mem_inter, mem_union, mem_sdiff] at hz ⊢
      tauto
    have h4 : ∑ x ∈ L \ S, #(G y x ∩ S) ≤ #S * K := by
      calc ∑ x ∈ L \ S, #(G y x ∩ S) ≤ ∑ x, #(G y x ∩ S) :=
            sum_le_sum_of_subset (subset_univ _)
        _ = ∑ z ∈ S, #(G y z) := by
            have : ∀ x, #(G y x ∩ S) = ∑ z ∈ S, if z ∈ G y x then 1 else 0 := by
              intro x; rw [inter_comm, ← filter_mem_eq_inter, card_filter]
            simp only [this]
            rw [Finset.sum_comm]
            refine sum_congr rfl fun z _ => ?_
            rw [← card_filter]
            congr 1; ext x
            simp only [mem_filter, mem_univ, true_and]
            exact ⟨hN _ _, hN _ _⟩
        _ ≤ #S * K := by
            rw [← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun x _ => hNK x
    have : 2 * K * #S = #S * K + #S * K := by ring
    omega
  have e2 : #D.I * #(L \ S) ≤ #D.I * #(L) := Nat.mul_le_mul_left _ (card_le_card sdiff_subset)
  change ∑ x ∈ L, #(G y x ∩ L) - #D.I * #(L) ≤ _
  omega

/-- Far apart centres of all components, available at sufficiently many common indices, give the
expansion. -/
theorem of_common_centres {V : Type*} [Fintype V] [DecidableEq V] {H : Finset (Finset V)}
    {N : V → Finset V} {G : V → V → Finset V} (hG : LinkFam H N G)
    (hH : IsTripleSystem H) (hM : Big α M) {K : ℕ} (hK : ∀ x, #(N x) ≤ K) (c : α → V)
    (Y : Finset V) (h2 : ∀ a, ∀ y ∈ Y, D.Avail N (G y) a (c a))
    (h3 : ∀ a b, a ≠ b → c b ∉ farBall N (c a))
    (h4 : ((1 + K + K * K) ^ Fintype.card (Bool × Option α)) ^ Fintype.card α * (t + 1) ≤ #Y) :
    ContainsExpansion T H := by
  classical
  obtain ⟨a₀⟩ : Nonempty α := ⟨D.u⟩
  have : Nonempty V := ⟨c a₀⟩
  choose! Φ hΦ1 hΦ2 hΦ3 using fun a y hy => h2 a y hy
  let C := ((1 + K + K * K) ^ Fintype.card (Bool × Option α)) ^ Fintype.card α
  let B : Finset (α → Bool × Option α → V) :=
    Fintype.piFinset fun a => Fintype.piFinset fun _ => ball N (c a)
  have hBC : #B ≤ C := by
    rw [Fintype.card_piFinset]
    refine (prod_le_pow_card _ _ ((1 + K + K * K) ^ Fintype.card (Bool × Option α))
      fun a _ => ?_).trans_eq (by rw [card_univ])
    rw [Fintype.card_piFinset]
    exact (prod_le_pow_card _ _ _ fun _ _ => card_ball_le hK _).trans_eq
      (by rw [card_univ])
  obtain ⟨Ψ, hΨB, hΨ⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := Y) (t := B) (f := fun y a => Φ a y) (n := t + 1)
    (fun y hy => Fintype.mem_piFinset.2 fun a => Fintype.mem_piFinset.2 fun s => hΦ3 a y hy s)
    ⟨fun a _ => c a, Fintype.mem_piFinset.2 fun a => Fintype.mem_piFinset.2 fun _ =>
      self_mem_ball _⟩ ((Nat.mul_le_mul_right _ hBC).trans h4)
  obtain ⟨y₀, hy₀⟩ := card_pos.1 (lt_of_lt_of_le (Nat.succ_pos _) hΨ)
  have hΨc : ∀ a, Ψ a (false, none) = c a := by
    intro a
    have := mem_filter.1 hy₀
    rw [← this.2]; exact hΦ1 a y₀ this.1
  refine D.of_common_forest hG hH hM Ψ ?_ ?_ _ hΨ ?_
  · intro a s
    rw [hΨc]; exact Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 hΨB a) s
  · intro a b hab; rw [hΨc, hΨc]; exact h3 a b hab
  · intro a y hy
    have := mem_filter.1 hy
    rw [← this.2]; exact hΦ2 a y this.1

/-- A form of the repeated forest lemma: the graphs at the vertices `y`, all contained in one graph of
bounded degree, have total excess `o(n²)` over average degree `|I|`. -/
theorem sum_excess_small (hM : Big α M) (K : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
      ∀ (H : Finset (Finset V)) (U : Finset V), ExpansionFree T H → BddHv H M K U →
      ∀ L : V → Finset V, ((∑ y, D.excess H M U L y : ℕ) : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 2 := by
  classical
  let C := ((1 + K + K * K) ^ Fintype.card (Bool × Option α)) ^ Fintype.card α
  obtain ⟨n₀, hn₀⟩ := dense_select'.{u} α (δ / (4 * (K + 1))) (by positivity) (farBound K)
    (C * (t + 1))
  refine ⟨n₀ + 1, fun V _ _ hn H U hfree hU L => ?_⟩
  by_contra! hcon
  set n := Fintype.card V
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hKpos : (0 : ℝ) < K + 1 := by positivity
  have hsym : ∀ x y, y ∈ hnbr H M U x → x ∈ hnbr H M U y := fun _ _ => hnbr_symm
  have hG : LinkFam H (hnbr H M U) fun y x => oneHv H M U x y :=
    ⟨hsym, fun _ _ _ => oneHv_symm, fun _ _ _ h => ⟨(mem_oneHv.1 h).1, (mem_oneHv.1 h).2.1⟩⟩
  let Y₀ : Finset V := {y | δ / 2 * n ≤ (D.excess H M U L y : ℝ)}
  have hup : ∀ y, D.excess H M U L y ≤ K * n := by
    intro y
    refine (Nat.sub_le _ _).trans ((sum_le_card_nsmul _ _ K fun x _ => ?_).trans ?_)
    · exact (card_le_card (inter_subset_left.trans fun z hz => (mem_oneHv.1 hz).1)).trans
        (hU.card_hnbr x)
    · rw [smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left _ (card_le_univ _)
  have hY₀ : δ / (4 * (K + 1)) * n ≤ #Y₀ := by
    have h1 : ((∑ y, D.excess H M U L y : ℕ) : ℝ) ≤
        ∑ y, ((if y ∈ Y₀ then (K * n : ℝ) else 0) + δ / 2 * n) := by
      push_cast
      refine sum_le_sum fun y _ => ?_
      by_cases hy : y ∈ Y₀
      · rw [ite_eq_left hy]
        have : (D.excess H M U L y : ℝ) ≤ K * n := by exact_mod_cast hup y
        have : 0 ≤ δ / 2 * n := by positivity
        linarith
      · rw [ite_eq_right hy]
        simp only [Y₀, mem_filter, mem_univ, true_and, not_le] at hy
        linarith
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_mem, univ_inter, sum_const,
      nsmul_eq_mul] at h1
    have h2 := hcon.le.trans h1
    change δ * (n : ℝ) ^ 2 ≤ #Y₀ * (K * n) + n * (δ / 2 * n) at h2
    have h3 : δ / 2 * n ≤ #Y₀ * (K + 1) := by
      refine le_of_mul_le_mul_right ?_ hnpos
      have : (0 : ℝ) ≤ #Y₀ * n := by positivity
      nlinarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : 0 ≤ δ * n := by positivity
    nlinarith
  obtain ⟨c, Y, h1, h2, h3, h4⟩ := hn₀ V (by omega) (fun a x y => D.Avail (hnbr H M U) (fun x => oneHv H M U x y) a x)
    (farBall (hnbr H M U)) (fun _ _ => mem_farBall_symm hsym) (card_farBall_le hU.card_hnbr) Y₀ hY₀
    (by
      intro a y hy
      simp only [Y₀, mem_filter, mem_univ, true_and] at hy
      have := (D.excess_le hG hfree.1 hU.card_hnbr (L y) y a).trans (Nat.mul_le_mul_left _
        (card_le_card (filter_subset_filter _ (subset_univ (L y)))))
      have h5 : (D.excess H M U L y : ℝ) ≤ 2 * K * #{x | D.Avail (hnbr H M U)
          (fun x => oneHv H M U x y) a x} := by
        exact_mod_cast this
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ #{x | D.Avail (hnbr H M U)
          (fun x => oneHv H M U x y) a x} := by positivity
      nlinarith)
  exact hfree.2 (D.of_common_centres hG hfree.1 hM hU.card_hnbr c Y h2 h3 h4)

lemma gexcess_le {V : Type*} [Fintype V] [DecidableEq V] {H : Finset (Finset V)}
    {N : V → Finset V} {G : V → V → Finset V} (hG : LinkFam H N G) {K : ℕ}
    (hK : ∀ x, #(N x) ≤ K) {Z : Finset V} {L : Finset V} (hL : L ⊆ Z) (y : V) :
    D.gexcess (G y) L ≤ K * #Z := by
  refine (Nat.sub_le _ _).trans ((sum_le_card_nsmul _ _ K fun x _ =>
    (card_le_card (inter_subset_left.trans fun z hz => (hG.2.2 y x z hz).1)).trans (hK x)).trans ?_)
  rw [smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left _ (card_le_card hL)

/-- Only boundedly many of the graphs have a linear excess. -/
theorem card_large_gexcess_le (hM : Big α M) (K : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ q s₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] (H : Finset (Finset V)),
      ExpansionFree T H → ∀ (N : V → Finset V) (G : V → V → Finset V), LinkFam H N G →
      (∀ x, #(N x) ≤ K) → ∀ Z : Finset V, s₀ ≤ #Z → ∀ L : V → Finset V, (∀ y, L y ⊆ Z) →
      #{y | δ * #Z ≤ (D.gexcess (G y) (L y) : ℝ)} ≤ q := by
  classical
  set k := Fintype.card α
  let β : ℝ := δ / (2 * (K + 1))
  have hβ : 0 < β := by positivity
  let C₀ := ((1 + K + K * K) ^ Fintype.card (Bool × Option α)) ^ k * (t + 1)
  obtain ⟨q, hq⟩ := exists_nat_ge ((C₀ : ℝ) / (β / 2) ^ k)
  obtain ⟨s₀, hs₀⟩ := exists_nat_ge ((2 * (farBound K * k) + 1 : ℝ) / β)
  refine ⟨q, s₀, fun V _ _ H hfree N G hG hK Z hs L hLZ => ?_⟩
  set Y₀ : Finset V := {y | δ * #Z ≤ (D.gexcess (G y) (L y) : ℝ)}
  have hsZ : (s₀ : ℝ) ≤ #Z := by exact_mod_cast hs
  have hbig : (2 * (farBound K * k) + 1 : ℝ) ≤ β * #Z := by
    have := (div_le_iff₀ hβ).1 (hs₀.trans hsZ); linarith
  have hZpos : (0 : ℝ) < #Z := by
    by_contra! h
    have : (0 : ℝ) ≤ farBound K * k := by positivity
    nlinarith
  by_contra! hcon
  obtain ⟨z₀, -⟩ : Z.Nonempty := card_pos.1 (by exact_mod_cast hZpos)
  have : Nonempty V := ⟨z₀⟩
  obtain ⟨c, Y, h1, h2, h3, h4⟩ := dense_select (fun a x y => x ∈ Z ∧ D.Avail N (G y) a x)
    (farBall N) (fun _ _ => mem_farBall_symm hG.1) (farBound K) (card_farBall_le hK) Z Y₀
    ⌈β * #Z⌉₊ (by
      exact fun _ _ _ _ h => h.1) (by
      intro a y hy
      refine Nat.ceil_le.2 ?_
      have h5 := (mem_filter.1 hy).2
      have h6 : (D.gexcess (G y) (L y) : ℝ) ≤
          2 * K * #{x | x ∈ Z ∧ D.Avail N (G y) a x} := by
        have hs : ({x ∈ L y | D.Avail N (G y) a x} : Finset V) ⊆
            ({x | x ∈ Z ∧ D.Avail N (G y) a x} : Finset V) := fun x hx =>
          mem_filter.2 ⟨mem_univ _, hLZ y (mem_filter.1 hx).1, (mem_filter.1 hx).2⟩
        exact_mod_cast (D.excess_le hG hfree.1 hK (L y) y a).trans
          (Nat.mul_le_mul_left _ (card_le_card hs))
      simp only [β]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ #{x | x ∈ Z ∧ D.Avail N (G y) a x} := by positivity
      nlinarith) (by
      have := hbig.trans (Nat.le_ceil _)
      have : 2 * (farBound K * k) + 1 ≤ ⌈β * #Z⌉₊ := by exact_mod_cast this
      change 2 * (farBound K * k) ≤ _
      omega) (Nat.ceil_pos.2 (by positivity)) (card_pos.1 (by omega))
  refine hfree.2 (D.of_common_centres hG hfree.1 hM hK c Y
    (fun a y hy => (h2 a y hy).2) h3 ?_)
  have h5 : (#Y₀ : ℝ) * (⌈β * #Z⌉₊ : ℝ) ^ k ≤ #Y * (2 * #Z) ^ k := by exact_mod_cast h4
  have h6 : (#Y₀ : ℝ) * (β * #Z) ^ k ≤ #Y * (2 * #Z) ^ k := by
    refine le_trans ?_ h5
    gcongr
    exact Nat.le_ceil _
  have h7 : (#Y₀ : ℝ) * (β / 2) ^ k ≤ #Y := by
    have h8 : (0 : ℝ) < (2 * #Z) ^ k := by positivity
    refine le_of_mul_le_mul_right ?_ h8
    have e : (β * #Z) ^ k = (β / 2) ^ k * (2 * #Z) ^ k := by rw [← mul_pow]; congr 1; ring
    rw [e] at h6; linarith
  have h8 : (C₀ : ℝ) ≤ q * (β / 2) ^ k := (div_le_iff₀ (by positivity)).1 hq
  have h9 : (q : ℝ) * (β / 2) ^ k ≤ #Y₀ * (β / 2) ^ k := by
    gcongr
  exact_mod_cast h8.trans (h9.trans h7)

/-- The forest lemma for an ambient graph of bounded degree on a set `Z` that may be much smaller
than the set of indices. -/
theorem forest_sum (hM : Big α M) (K : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] (H : Finset (Finset V)),
      ExpansionFree T H → ∀ (N : V → Finset V) (G : V → V → Finset V), LinkFam H N G →
      (∀ x, #(N x) ≤ K) → ∀ Z : Finset V, (∀ y x, (G y x).Nonempty → x ∈ Z) →
      ((∑ y, ∑ x, #(G y x) : ℕ) : ℝ) ≤ #D.I * (∑ y, #{x | (G y x).Nonempty} : ℕ) +
        δ * #Z * Fintype.card V + C * Fintype.card V := by
  classical
  obtain ⟨q, s₀, hmain⟩ := D.card_large_gexcess_le.{u} hM K δ hδ
  refine ⟨q * K + K * s₀, fun V _ _ H hfree N G hG hK Z hZ => ?_⟩
  set n := Fintype.card V
  let L : V → Finset V := fun y => {x | (G y x).Nonempty}
  have hLZ : ∀ y, L y ⊆ Z := fun y x hx => hZ y x (mem_filter.1 hx).2
  have hGK : ∀ y x, #(G y x) ≤ K := fun y x =>
    (card_le_card fun z hz => (hG.2.2 y x z hz).1).trans (hK x)
  have hGL : ∀ y x, G y x ⊆ L y := fun y x z hz =>
    mem_filter.2 ⟨mem_univ _, x, hG.2.1 y x z hz⟩
  have e1 : ∀ y, ∑ x, #(G y x) = ∑ x ∈ L y, #(G y x ∩ L y) := by
    intro y
    rw [sum_congr rfl fun x _ => congrArg card (inter_eq_left.2 (hGL y x)).symm]
    refine (sum_subset (subset_univ _) fun x _ hx => ?_).symm
    rw [card_eq_zero, ← not_nonempty_iff_eq_empty]
    exact fun h => hx (mem_filter.2 ⟨mem_univ _, h.mono inter_subset_left⟩)
  have e2 : ∀ y, ∑ x, #(G y x) ≤ #D.I * #(L y) + D.gexcess (G y) (L y) := by
    intro y; rw [e1, gexcess]; omega
  have hup : ∀ y, D.gexcess (G y) (L y) ≤ K * #Z := fun y => D.gexcess_le hG hK (hLZ y) y
  have hZn : #Z ≤ n := card_le_univ _
  have main : ((∑ y, D.gexcess (G y) (L y) : ℕ) : ℝ) ≤
      δ * #Z * n + (q * K + K * s₀ : ℕ) * n := by
    rcases lt_or_ge #Z s₀ with hs | hs
    · have h1 : ∑ y, D.gexcess (G y) (L y) ≤ K * s₀ * n := by
        refine (sum_le_card_nsmul _ _ (K * s₀) fun y _ => (hup y).trans
          (Nat.mul_le_mul_left _ hs.le)).trans ?_
        rw [smul_eq_mul, card_univ, mul_comm]
      have h2 : ((∑ y, D.gexcess (G y) (L y) : ℕ) : ℝ) ≤ K * s₀ * n := by exact_mod_cast h1
      have h3 : 0 ≤ δ * #Z * n := by positivity
      have h4 : (0 : ℝ) ≤ q * K * n := by positivity
      push_cast at h2 ⊢; linarith
    · let Y₀ : Finset V := {y | δ * #Z ≤ (D.gexcess (G y) (L y) : ℝ)}
      have hY₀ : #Y₀ ≤ q := hmain V H hfree N G hG hK Z hs L hLZ
      have h1 : ((∑ y, D.gexcess (G y) (L y) : ℕ) : ℝ) ≤
          ∑ y, ((if y ∈ Y₀ then (K * #Z : ℝ) else 0) + δ * #Z) := by
        push_cast
        refine sum_le_sum fun y _ => ?_
        by_cases hy : y ∈ Y₀
        · rw [ite_eq_left hy]
          have : (D.gexcess (G y) (L y) : ℝ) ≤ K * #Z := by exact_mod_cast hup y
          have : 0 ≤ δ * #Z := by positivity
          linarith
        · rw [ite_eq_right hy]
          simp only [Y₀, mem_filter, mem_univ, true_and, not_le] at hy
          linarith
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_mem, univ_inter, sum_const,
        nsmul_eq_mul] at h1
      have h2 : (#Y₀ * (K * #Z) : ℝ) ≤ q * (K * n) := by
        have a1 : (#Y₀ : ℝ) ≤ q := by exact_mod_cast hY₀
        have a2 : (#Z : ℝ) ≤ n := by exact_mod_cast hZn
        gcongr
      have h3 : (0 : ℝ) ≤ K * s₀ * n := by positivity
      change _ ≤ _ + (n : ℝ) * _ at h1
      push_cast at h1 ⊢; linarith
  have h1 : ∑ y, ∑ x, #(G y x) ≤ #D.I * ∑ y, #(L y) + ∑ y, D.gexcess (G y) (L y) := by
    rw [mul_sum, ← sum_add_distrib]; exact sum_le_sum fun y _ => e2 y
  have h2 : ((∑ y, ∑ x, #(G y x) : ℕ) : ℝ) ≤
      #D.I * (∑ y, #(L y) : ℕ) + (∑ y, D.gexcess (G y) (L y) : ℕ) := by exact_mod_cast h1
  linarith

end TreeData

end EdgeCriticalTreeTriples

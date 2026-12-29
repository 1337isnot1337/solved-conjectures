import Conjectures.EdgeCriticalTreeTriples.Select

/-!
# The restrictions on pairs of vertices of bounded heavy degree
-/

namespace EdgeCriticalTreeTriples

open Finset

universe u

variable {α : Type*} [Fintype α] [DecidableEq α] {T : SimpleGraph α} [DecidableRel T.Adj] {M t : ℕ}

section defs
variable {V : Type*} [Fintype V] [DecidableEq V] (H : Finset (Finset V)) (M : ℕ) (U X : Finset V)

/-- Heavy neighbours inside `U`. -/
def hnbr (x : V) : Finset V := {y | x ∈ U ∧ y ∈ U ∧ Hv H M x y}

/-- For `y`, the heavy neighbours `z` of `x` for which `{x, z, y}` is a triple with exactly one
heavy pair. -/
def oneHv (x y : V) : Finset V :=
  {z | z ∈ hnbr H M U x ∧ {x, z, y} ∈ H ∧ ¬ Hv H M x y ∧ ¬ Hv H M z y}

/-- The members of `X` completing `x, y` to a triple by two heavy pairs. -/
def twoHv (x y : V) : Finset V := {w ∈ X | {x, y, w} ∈ H ∧ Hv H M x w ∧ Hv H M y w}

variable {H M U X}

lemma mem_hnbr {x y : V} : y ∈ hnbr H M U x ↔ x ∈ U ∧ y ∈ U ∧ Hv H M x y := by simp [hnbr]

lemma mem_oneHv {x y z : V} : z ∈ oneHv H M U x y ↔
    z ∈ hnbr H M U x ∧ {x, z, y} ∈ H ∧ ¬ Hv H M x y ∧ ¬ Hv H M z y := by simp [oneHv]

lemma mem_twoHv {x y w : V} : w ∈ twoHv H M X x y ↔
    w ∈ X ∧ {x, y, w} ∈ H ∧ Hv H M x w ∧ Hv H M y w := by simp [twoHv]

lemma twoHv_comm (x y : V) : twoHv H M X x y = twoHv H M X y x := by
  ext w; rw [mem_twoHv, mem_twoHv, Finset.insert_comm]; tauto

lemma hnbr_symm {x y : V} (h : y ∈ hnbr H M U x) : x ∈ hnbr H M U y := by
  rw [mem_hnbr] at h ⊢; exact ⟨h.2.1, h.1, h.2.2.symm⟩

lemma oneHv_symm {x y z : V} (h : z ∈ oneHv H M U x y) : x ∈ oneHv H M U z y := by
  rw [mem_oneHv] at h ⊢
  exact ⟨hnbr_symm h.1, by rw [Finset.insert_comm]; exact h.2.1, h.2.2.2, h.2.2.1⟩

lemma card_oneHv_lt {x y : V} (h : (oneHv H M U x y).Nonempty) : #(oneHv H M U x y) < M := by
  obtain ⟨z, hz⟩ := h
  have := (mem_oneHv.1 hz).2.2.1
  refine lt_of_le_of_lt (card_le_card ?_) (not_le.1 this)
  intro z hz
  have := (mem_oneHv.1 hz).2.1
  rw [mem_filter]
  refine ⟨mem_univ _, ?_⟩
  rwa [Finset.pair_comm]

end defs

/-- The vertices of `U` have at most `K` heavy partners. -/
def BddHv {V : Type*} [Fintype V] [DecidableEq V] (H : Finset (Finset V)) (M K : ℕ)
    (U : Finset V) : Prop := ∀ x ∈ U, #{y | Hv H M x y} ≤ K

section
variable {V : Type*} [Fintype V] [DecidableEq V] {H : Finset (Finset V)} {U X : Finset V} {K : ℕ}

lemma BddHv.card_hnbr (h : BddHv H M K U) (x : V) : #(hnbr H M U x) ≤ K := by
  by_cases hx : x ∈ U
  · refine (card_le_card ?_).trans (h x hx)
    intro y hy; rw [mem_hnbr] at hy; simpa using hy.2.2
  · rw [hnbr, filter_eq_empty_iff.2 (by tauto)]; simp

/-- The size of the sets of excluded vertices. -/
def farBound (K : ℕ) : ℕ := (1 + K + K * K) * (1 + K + K * K)

omit [DecidableRel T.Adj] in
/-- There are `O(n)` pairs for which both directions occur. -/
theorem card_bothDirections_le (hT : T.IsTree) (hfree : ExpansionFree T H) (hM : 0 < M)
    (hU : BddHv H M K U) :
    #{p : V × V | (oneHv H M U p.1 p.2).Nonempty ∧ (oneHv H M U p.2 p.1).Nonempty} ≤
      2 * (Fintype.card α * farBound K + 1) * Fintype.card V := by
  classical
  refine card_le_of_degenerate _ (fun x y h => ?_) _ fun S hS => ?_
  · simp only [mem_filter, mem_univ, true_and] at h ⊢; exact h.symm
  by_contra! hcon
  simp only [mem_filter, mem_univ, true_and] at hcon
  obtain ⟨ρ, par, f, -, h1, h2, h3⟩ := tree_greedy hT (S : Set V) (by simpa using hS)
    (fun x y => (oneHv H M U x y).Nonempty ∧ (oneHv H M U y x).Nonempty)
    (fun x y => y ∈ farBall (hnbr H M U) x)
    (fun _ _ => mem_farBall_symm fun _ _ => hnbr_symm) (by
      intro s hs used hu _
      have : #(used.biUnion (farBall (hnbr H M U))) ≤ Fintype.card α * farBound K :=
        (card_biUnion_le_card_mul _ _ _ fun y _ => card_farBall_le hU.card_hnbr y).trans
          (Nat.mul_le_mul_right _ hu)
      obtain ⟨y, hy, hy'⟩ := exists_mem_notMem_of_card_lt_card
        (this.trans_lt (Nat.lt_of_succ_le (hcon s hs)))
      rw [mem_filter] at hy
      exact ⟨y, hy.1, hy.2, fun u hu h => hy' (mem_biUnion.2 ⟨u, hu, h⟩)⟩)
  have : Nonempty V := ⟨f ρ⟩
  choose! q hq using fun b hb => (h1 b hb).2
  have hq' : ∀ b, b ≠ ρ → q b ∈ ball (hnbr H M U) (f b) := fun b hb =>
    nbr_mem_ball (mem_oneHv.1 (hq b hb)).1
  refine hfree.2 (containsExpansion_of_parent ρ par h2 f q ?_ ?_ ?_ fun b hb => ?_)
  · intro a b hab
    by_contra h
    exact h3 a b h (hab ▸ ball_subset_farBall _ (self_mem_ball _))
  · intro a b ha hb hab
    by_contra h
    exact h3 a b h (mem_farBall_of_common (fun _ _ => hnbr_symm) (hq' a ha) (hab ▸ hq' b hb))
  · intro a ha b hab
    by_cases h : a = b
    · subst h
      have := (mem_hnbr.1 (mem_oneHv.1 (hq a ha)).1).2.2
      exact Hv.ne hfree.1 hM this hab.symm
    · exact h3 a b h (ball_subset_farBall _ (hab ▸ hq' a ha))
  · have := (mem_oneHv.1 (hq b hb)).2.1
    rw [Finset.pair_comm, Finset.insert_comm] at this
    exact this

/-- A label set with `t + 1` members belongs to `O(n)` pairs. -/
theorem card_label_le (D : TreeData T t) (hfree : ExpansionFree T H) (hM : Big α M)
    (hUX : Disjoint U X) {A : Finset V} (hA : t + 1 ≤ #A) (hAX : A ⊆ X) :
    #{p : V × V | p.1 ∈ U ∧ p.2 ∈ U ∧ A ⊆ twoHv H M X p.1 p.2} ≤
      2 * (4 * Fintype.card α + 1) * Fintype.card V := by
  set Γ : Finset (V × V) := {p | p.1 ∈ U ∧ p.2 ∈ U ∧ A ⊆ twoHv H M X p.1 p.2}
  have hΓ : ∀ x y, (x, y) ∈ Γ → (y, x) ∈ Γ := by
    intro x y h
    simp only [Γ, mem_filter, mem_univ, true_and] at h ⊢
    rw [twoHv_comm]; tauto
  obtain ⟨S, h1, h2⟩ := exists_prune Γ hΓ (4 * Fintype.card α + 1)
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simpa using h2
  exfalso
  refine hfree.2 (D.of_large_label hM hA (Γ := Γ) (S := S) ?_ hS h1 ?_)
  · intro x y h w hw
    have := mem_twoHv.1 ((mem_filter.1 h).2.2.2 hw)
    exact this.2
  · rw [disjoint_left]
    intro w hw hwS
    obtain ⟨y, hy⟩ := card_pos.1 (lt_of_lt_of_le (Nat.succ_pos _) (h1 w hwS))
    exact disjoint_left.1 hUX (mem_filter.1 (mem_filter.1 hy).2).2.1 (hAX hw)

end

namespace TreeData

omit [DecidableRel T.Adj] in
/-- A copy in which all matching edges are heavy pairs. -/
theorem embed_heavy [DecidableRel T.Adj] {V : Type*} [Fintype V] [DecidableEq V]
    {H : Finset (Finset V)}
    (D : TreeData T t) (e : α → ℕ) (he : Function.Injective e) (hM : Big α M)
    (f : α → V) (hf : Function.Injective f)
    (S : Finset (α × α)) (g : α × α → V) (hg : Set.InjOn g S)
    (hS : ∀ p ∈ S, p.1 ∈ D.I ∧ p.2 ∉ D.I ∧ T.Adj p.1 p.2)
    (hgf : ∀ p ∈ S, ∀ a, g p ≠ f a)
    (hgH : ∀ p ∈ S, {f p.1, f p.2, g p} ∈ H)
    (hh : ∀ x ∈ D.heads e, Hv H M (f x) (f (D.mate x)))
    (heavy : ∀ a ∈ D.I, ∀ x, x ∉ D.I → T.Adj a x → (a, x) ∉ S → Hv H M (f a) (f x)) :
    ContainsExpansion T H := by
  let E₀ : Finset (α × α) := {p | p.1 ∈ D.I ∧ p.2 ∉ D.I ∧ T.Adj p.1 p.2}
  let E₁ : Finset (α × α) := (D.heads e).image fun x => (x, D.mate x)
  refine complete (H := H) f hf (E₀ ∪ E₁) S ?_ ?_ g hg hgf hgH ?_
  · intro a b hab
    by_cases ha : a ∈ D.I
    · refine .inl (mem_union_left _ ?_)
      simp only [E₀, mem_filter, mem_univ, true_and]
      exact ⟨ha, fun hb => D.indep a ha b hb hab, hab⟩
    by_cases hb : b ∈ D.I
    · refine .inr (mem_union_left _ ?_)
      simp only [E₀, mem_filter, mem_univ, true_and]
      exact ⟨hb, ha, hab.symm⟩
    have h1 := ((D.adj_iff a ha b hb).1 hab)
    have h2 := ((D.adj_iff b hb a ha).1 hab.symm)
    rcases lt_or_gt_of_ne (he.ne hab.ne) with h | h
    · refine .inr (mem_union_right _ (mem_image.2 ⟨b, mem_heads.2 ⟨hb, ?_⟩, by rw [← h2.1]⟩))
      rwa [← h2.1]
    · refine .inl (mem_union_right _ (mem_image.2 ⟨a, mem_heads.2 ⟨ha, ?_⟩, by rw [← h1.1]⟩))
      rwa [← h1.1]
  · exact fun p hp => mem_union_left _ (by simpa [E₀] using hS p hp)
  · intro p hp hp'
    refine le_trans (Nat.add_le_add_left ?_ _) (hM.trans ?_)
    · refine (card_le_univ _).trans ?_
      rw [Fintype.card_prod]
    · rcases mem_union.1 hp with hp | hp
      · simp only [E₀, mem_filter, mem_univ, true_and] at hp
        exact heavy p.1 hp.1 p.2 hp.2.1 hp.2.2 hp'
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
        exact hh x hx

/-- The number of members of `I` adjacent to `x`. -/
def dg (D : TreeData T t) (x : α) : Finset α := {a | a ∈ D.I ∧ T.Adj a x}

lemma mem_dg {D : TreeData T t} {x a : α} : a ∈ D.dg x ↔ a ∈ D.I ∧ T.Adj a x := by simp [dg]

lemma dg_pos (D : TreeData T t) {x : α} (hx : x ∉ D.I) : 1 ≤ #(D.dg x) := by
  obtain ⟨a, ha, h⟩ := D.pos x hx
  exact card_pos.2 ⟨a, mem_dg.2 ⟨ha, h⟩⟩

/-- After serving `p` edges at every vertex, at most `a - r` edges to `I` remain. -/
lemma sum_excess_le (D : TreeData T t) {p a : ℕ} (hp : 1 ≤ p) (hpa : p + a = t + 1)
    (hr : D.r ≤ a) : ∑ x ∈ D.Iᶜ, (#(D.dg x) - p) + D.r ≤ a := by
  have hcount := D.count
  change ∑ x ∈ D.Iᶜ, #(D.dg x) + D.r + 1 = _ at hcount
  have hc := D.card_eq
  by_cases h : ∀ x ∈ D.Iᶜ, #(D.dg x) ≤ p
  · rw [sum_eq_zero fun x hx => Nat.sub_eq_zero_of_le (h x hx)]; omega
  · push Not at h
    obtain ⟨x, hx, hpx⟩ := h
    have e1 := add_sum_erase D.Iᶜ (fun x => #(D.dg x) - p) hx
    have e2 := add_sum_erase D.Iᶜ (fun x => #(D.dg x)) hx
    have e3 : ∑ y ∈ D.Iᶜ.erase x, (#(D.dg y) - p) + #(D.Iᶜ.erase x) ≤
        ∑ y ∈ D.Iᶜ.erase x, #(D.dg y) := by
      rw [card_eq_sum_ones, ← sum_add_distrib]
      refine sum_le_sum fun y hy => ?_
      have := D.dg_pos (mem_compl.1 (mem_of_mem_erase hy))
      omega
    have e4 := card_erase_add_one hx
    omega

end TreeData

/-- Common right partners, with a common label set of size at least `r`, and lists that are too
long for it, give the expansion. -/
theorem TreeData.of_long_lists {V : Type*} [Fintype V] [DecidableEq V] {H : Finset (Finset V)}
    {U A : Finset V} (D : TreeData T t) (hH : IsTripleSystem H) (hM : Big α M)
    {p : ℕ} (hp : 1 ≤ p) (hpA : p + #A = t + 1) (hr : D.r ≤ #A) (hUA : Disjoint U A)
    (f : α → V) (Y : Finset V) (hY : Fintype.card α ≤ #Y) (hYU : Y ⊆ U) (hfU : ∀ a, f a ∈ U)
    (hA : ∀ a, ∀ y ∈ Y, ∀ w ∈ A, {f a, y, w} ∈ H ∧ Hv H M (f a) w ∧ Hv H M y w)
    (hL : ∀ a, ∀ y ∈ Y, p ≤ #(oneHv H M U (f a) y))
    (hfar : ∀ a b, a ≠ b → f b ∉ farBall (hnbr H M U) (f a)) : ContainsExpansion T H := by
  classical
  obtain ⟨e, he, heu⟩ := exists_order D.u
  let a₀ := D.u
  have : Nonempty V := ⟨f a₀⟩
  have : Nonempty α := ⟨a₀⟩
  have hsym : ∀ x y, y ∈ hnbr H M U x → x ∈ hnbr H M U y := fun _ _ => hnbr_symm
  obtain ⟨ψ, hψ, hψY⟩ := exists_injOn D.I Y ((card_le_univ _).trans hY)
  have hrc : #(D.heads e) = D.r := D.heads_card e he
  obtain ⟨ω, hω, hωA⟩ := exists_injOn (D.heads e) A (by rw [hrc]; exact hr)
  -- the vertices outside `I` that are not heads
  let J := D.Iᶜ \ D.heads e
  have hJ : ∀ {x}, x ∈ J ↔ x ∉ D.I ∧ x ∉ D.heads e := by simp [J]
  -- edges served by the lists
  have hP : ∀ x, ∃ P ⊆ D.dg x, #P = min p #(D.dg x) := fun x =>
    exists_subset_card_eq (min_le_right _ _)
  choose P hPd hPc using hP
  have hlist : ∀ x, ∃ g : α → V, Set.InjOn g (P x) ∧ ∀ a ∈ P x, g a ∈ oneHv H M U (f x) (ψ a) := by
    intro x
    obtain ⟨g, h1, h2⟩ := sdr (P x) (fun a => oneHv H M U (f x) (ψ a)) ∅ (by
      intro a ha
      have := hL x (ψ a) (hψY a (mem_dg.1 (hPd x ha)).1)
      rw [hPc, card_empty]
      exact (min_le_left _ _).trans this)
    exact ⟨g, h1, fun a ha => (h2 a ha).1⟩
  choose g₁ hg₁ hg₁L using hlist
  -- the remaining edges are served by unused labels
  let R : Finset (α × α) := (J.sigma fun x => D.dg x \ P x).image fun s => (s.2, s.1)
  have hR : ∀ {q : α × α}, q ∈ R ↔ q.2 ∈ J ∧ q.1 ∈ D.dg q.2 ∧ q.1 ∉ P q.2 := by
    rintro ⟨a, x⟩
    simp only [R, mem_image, mem_sigma, mem_sdiff, Sigma.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨x', a', h, rfl, rfl⟩; exact h
    · intro h; exact ⟨x, a, h, rfl, rfl⟩
  have hRc : #R ≤ #(A \ (D.heads e).image ω) := by
    have e1 : #R ≤ ∑ x ∈ J, #(D.dg x \ P x) := card_image_le.trans (card_sigma _ _).le
    have e2 : ∑ x ∈ J, #(D.dg x \ P x) ≤ ∑ x ∈ D.Iᶜ, (#(D.dg x) - p) := by
      refine (sum_le_sum fun x _ => ?_).trans
        (sum_le_sum_of_subset (f := fun x => #(D.dg x) - p) sdiff_subset)
      rw [card_sdiff_of_subset (hPd x), hPc]
      omega
    have e3 := D.sum_excess_le hp hpA hr
    have e4 := le_card_sdiff ((D.heads e).image ω) A
    have e5 : #((D.heads e).image ω) = D.r := by rw [card_image_of_injOn hω, hrc]
    omega
  obtain ⟨τ, hτ, hτA⟩ := exists_injOn R _ hRc
  have hτA' : ∀ q ∈ R, τ q ∈ A ∧ ∀ x ∈ D.heads e, ω x ≠ τ q := by
    intro q hq
    have := mem_sdiff.1 (hτA q hq)
    exact ⟨this.1, fun x hx h => this.2 (mem_image.2 ⟨x, hx, h⟩)⟩
  let F : α → V := fun a => if a ∈ D.I then ψ a else if a ∈ D.heads e then ω a else f a
  have FI : ∀ a ∈ D.I, F a = ψ a := fun a ha => ite_eq_left ha
  have FH : ∀ a ∈ D.heads e, F a = ω a := fun a ha => by
    simp only [F, (mem_heads.1 ha).1, ha, ite_true, ite_false]
  have FJ : ∀ a ∈ J, F a = f a := fun a ha => by
    simp only [F, (hJ.1 ha).1, (hJ.1 ha).2, ite_false]
  have tri : ∀ a, a ∈ D.I ∨ a ∈ D.heads e ∨ a ∈ J := fun a => by rw [hJ]; tauto
  have hfinj : ∀ a b, f a = f b → a = b := by
    intro a b h
    by_contra hab
    exact hfar a b hab (h ▸ ball_subset_farBall _ (self_mem_ball _))
  have hψf : ∀ a ∈ D.I, ∀ b, ψ a ≠ f b := by
    intro a ha b h
    have := (mem_oneHv.1 (card_pos.1 (lt_of_lt_of_le hp (hL b _ (hψY a ha)))).choose_spec).2.1
    exact (triple_ne hH this).2.1 h.symm
  have hAU : ∀ w ∈ A, ∀ y ∈ U, w ≠ y := fun w hw y hy h => disjoint_left.1 hUA hy (h ▸ hw)
  have hFinj : Function.Injective F := by
    intro a b hab
    rcases tri a with ha | ha | ha <;> rcases tri b with hb | hb | hb
    · rw [FI a ha, FI b hb] at hab; exact hψ ha hb hab
    · rw [FI a ha, FH b hb] at hab
      exact absurd hab.symm (hAU _ (hωA b hb) _ (hYU (hψY a ha)))
    · rw [FI a ha, FJ b hb] at hab; exact absurd hab (hψf a ha b)
    · rw [FH a ha, FI b hb] at hab
      exact absurd hab (hAU _ (hωA a ha) _ (hYU (hψY b hb)))
    · rw [FH a ha, FH b hb] at hab; exact hω ha hb hab
    · rw [FH a ha, FJ b hb] at hab; exact absurd hab (hAU _ (hωA a ha) _ (hfU b))
    · rw [FJ a ha, FI b hb] at hab; exact absurd hab.symm (hψf b hb a)
    · rw [FJ a ha, FH b hb] at hab; exact absurd hab.symm (hAU _ (hωA b hb) _ (hfU a))
    · rw [FJ a ha, FJ b hb] at hab; exact hfinj a b hab
  let S : Finset (α × α) := {q | q.1 ∈ D.I ∧ q.2 ∈ J ∧ T.Adj q.1 q.2}
  have hS : ∀ q ∈ S, q.1 ∈ D.I ∧ q.2 ∈ J ∧ T.Adj q.1 q.2 := fun q hq => by simpa [S] using hq
  have hSR : ∀ q ∈ S, q.1 ∉ P q.2 → q ∈ R := fun q hq h =>
    hR.2 ⟨(hS q hq).2.1, mem_dg.2 ⟨(hS q hq).1, (hS q hq).2.2⟩, h⟩
  let g : α × α → V := fun q => if q.1 ∈ P q.2 then g₁ q.2 q.1 else τ q
  have g1 : ∀ q : α × α, q.1 ∈ P q.2 → g q = g₁ q.2 q.1 := fun q h => ite_eq_left h
  have g2 : ∀ q : α × α, q.1 ∉ P q.2 → g q = τ q := fun q h => ite_eq_right h
  have hLU : ∀ x a, a ∈ P x → g₁ x a ∈ U := fun x a h =>
    (mem_hnbr.1 (mem_oneHv.1 (hg₁L x a h)).1).2.1
  have hLb : ∀ x a, a ∈ P x → g₁ x a ∈ ball (hnbr H M U) (f x) := fun x a h =>
    nbr_mem_ball (mem_oneHv.1 (hg₁L x a h)).1
  refine D.embed_heavy e he hM F hFinj S g ?_ (fun q hq => ⟨(hS q hq).1, (hJ.1 (hS q hq).2.1).1,
    (hS q hq).2.2⟩) ?_ ?_ ?_ ?_
  · intro q hq q' hq' h
    have hq := mem_coe.1 hq
    have hq' := mem_coe.1 hq'
    by_cases h1 : q.1 ∈ P q.2 <;> by_cases h2 : q'.1 ∈ P q'.2
    · rw [g1 q h1, g1 q' h2] at h
      have : q.2 = q'.2 := by
        by_contra hne
        exact hfar _ _ hne (mem_farBall_of_common hsym (hLb _ _ h1) (h ▸ hLb _ _ h2))
      rw [← this] at h h2
      exact Prod.ext (hg₁ _ h1 h2 h) this
    · rw [g1 q h1, g2 q' h2] at h
      exact absurd h.symm (hAU _ (hτA' q' (hSR q' hq' h2)).1 _ (hLU _ _ h1))
    · rw [g2 q h1, g1 q' h2] at h
      exact absurd h (hAU _ (hτA' q (hSR q hq h1)).1 _ (hLU _ _ h2))
    · rw [g2 q h1, g2 q' h2] at h
      exact hτ (hSR q hq h1) (hSR q' hq' h2) h
  · intro q hq b
    by_cases h1 : q.1 ∈ P q.2
    · rw [g1 q h1]
      have hm := mem_oneHv.1 (hg₁L _ _ h1)
      rcases tri b with hb | hb | hb
      · rw [FI b hb]
        intro h
        obtain ⟨z, hz⟩ := card_pos.1 (lt_of_lt_of_le hp (hL q.2 _ (hψY b hb)))
        exact (mem_oneHv.1 hz).2.2.1 (h ▸ (mem_hnbr.1 hm.1).2.2)
      · rw [FH b hb]; exact fun h => hAU _ (hωA b hb) _ (hLU _ _ h1) h.symm
      · rw [FJ b hb]
        intro h
        by_cases hbq : q.2 = b
        · rw [hbq] at h hm
          exact (triple_ne hH hm.2.1).1 h.symm
        · exact hfar _ _ hbq (ball_subset_farBall _ (h ▸ hLb _ _ h1))
    · rw [g2 q h1]
      have hm := hτA' q (hSR q hq h1)
      rcases tri b with hb | hb | hb
      · rw [FI b hb]; exact hAU _ hm.1 _ (hYU (hψY b hb))
      · rw [FH b hb]; exact (hm.2 b hb).symm
      · rw [FJ b hb]; exact hAU _ hm.1 _ (hfU b)
  · intro q hq
    have hq' := hS q hq
    rw [FI _ hq'.1, FJ _ hq'.2.1]
    by_cases h1 : q.1 ∈ P q.2
    · rw [g1 q h1]
      have := (mem_oneHv.1 (hg₁L _ _ h1)).2.1
      rwa [Finset.pair_comm, Finset.insert_comm] at this
    · rw [g2 q h1, Finset.insert_comm]
      exact (hA _ _ (hψY _ hq'.1) _ (hτA' q (hSR q hq h1)).1).1
  · intro x hx
    have hxI := (mem_heads.1 hx).1
    rw [FH x hx, FJ _ (hJ.2 ⟨D.mate_notMem x hxI, mate_notMem_heads hxI hx⟩)]
    obtain ⟨y, hy⟩ : Y.Nonempty := card_pos.1 (lt_of_lt_of_le Fintype.card_pos hY)
    exact (hA _ y hy _ (hωA x hx)).2.1.symm
  · intro a ha x hx hax haS
    have hxh : x ∈ D.heads e := by
      by_contra h
      exact haS (by simp [S, ha, hax, hJ.2 ⟨hx, h⟩])
    rw [FI a ha, FH x hxh]
    exact (hA a₀ _ (hψY a ha) _ (hωA x hxh)).2.2

/-- Pairs whose list is longer than the allowance left by their label set have density zero. -/
theorem card_longLists_le (D : TreeData T t) (hM : Big α M) (K : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
      ∀ (H : Finset (Finset V)) (U X A : Finset V) (p : ℕ), ExpansionFree T H →
      BddHv H M K U → Disjoint U X → A ⊆ X → 1 ≤ p → p + #A = t + 1 → D.r ≤ #A →
      (#{q : V × V | q.1 ∈ U ∧ q.2 ∈ U ∧ A ⊆ twoHv H M X q.1 q.2 ∧
        p ≤ #(oneHv H M U q.1 q.2)} : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨n₀, hn₀⟩ := dense_select'.{u} α (δ / 2) (by positivity) (farBound K) (Fintype.card α)
  refine ⟨n₀, fun V _ _ hn H U X A p hfree hU hUX hAX hp hpA hr => ?_⟩
  by_contra! hcon
  set Γ : Finset (V × V) := {q | q.1 ∈ U ∧ q.2 ∈ U ∧ A ⊆ twoHv H M X q.1 q.2 ∧
        p ≤ #(oneHv H M U q.1 q.2)}
  have hd := exists_dense_right Γ δ hδ.le hcon.le
  have hsym : ∀ x y, y ∈ hnbr H M U x → x ∈ hnbr H M U y := fun _ _ => hnbr_symm
  obtain ⟨f, Y, h1, h2, h3, h4⟩ := hn₀ V hn (fun _ x y => (x, y) ∈ Γ) (farBall (hnbr H M U))
    (fun _ _ => mem_farBall_symm hsym) (card_farBall_le hU.card_hnbr) _ hd
    (fun _ y hy => by simpa using hy)
  have hΓ : ∀ a, ∀ y ∈ Y, f a ∈ U ∧ y ∈ U ∧ A ⊆ twoHv H M X (f a) y ∧
      p ≤ #(oneHv H M U (f a) y) := fun a y hy => by simpa [Γ] using h2 a y hy
  have hk : 0 < Fintype.card α := Fintype.card_pos_iff.2 ⟨D.u⟩
  obtain ⟨y₀, hy₀⟩ : Y.Nonempty := card_pos.1 (by omega)
  exact hfree.2 (D.of_long_lists hfree.1 hM hp hpA hr (hUX.mono_right hAX) f Y h4
    (fun y hy => (hΓ D.u y hy).2.1) (fun a => (hΓ a y₀ hy₀).1)
    (fun a y hy w hw => (mem_twoHv.1 ((hΓ a y hy).2.2.1 hw)).2)
    (fun a y hy => (hΓ a y hy).2.2.2) h3)

end EdgeCriticalTreeTriples

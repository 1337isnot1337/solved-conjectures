import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Erdős Problem 425: even products

For every fixed even `r ≥ 4`, if `A ⊆ {1, …, n}` contains no two disjoint `r`-element subsets
with equal products, then `|A| ≤ π(n) + O_r(n^{1/2 + 2/(3r)} / (log n)^{3/2 + 2/r})`.

The proof follows `results/erdos-425-even-products/PROOF.md`. Two published extremal-graph
theorems that are not in Mathlib enter only as explicit hypotheses of the main theorem:

* `JanzerRainbowCycleBound r`: Janzer's bound `O(m^{1 + 2/r})` on the number of edges of a
  properly edge-coloured `m`-vertex graph with no rainbow cycle of length `r`;
* `NaorVerstraeteBound r`: the Naor–Verstraëte bound for bipartite graphs with parts of sizes
  `s ≤ t` and no cycle of length `2r` (`r` even): `O(s + t + s^{1/2 + 1/r} t^{1/2})`.

Everything else is proved here.
-/

namespace Erdos425EvenProducts

open Finset

/-- No two disjoint `r`-element subsets of `A` have equal products. -/
def DisjointProductFree (r : ℕ) (A : Finset ℕ) : Prop :=
  ∀ B ⊆ A, ∀ D ⊆ A, Disjoint B D → B.card = r → D.card = r → ∏ b ∈ B, b ≠ ∏ d ∈ D, d

/-- A colouring of unordered pairs that is proper on the edges of `G`. -/
def ProperEdgeColoring {V κ : Type} (G : SimpleGraph V) (c : Sym2 V → κ) : Prop :=
  ∀ u v w, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)

/-- `f` traces an `r`-cycle of `G` (distinct vertices) whose `r` edges have distinct colours. -/
def IsRainbowCycle {V κ : Type} (G : SimpleGraph V) (c : Sym2 V → κ) (r : ℕ) (f : Fin r → V) :
    Prop :=
  Function.Injective f ∧ (∀ i, G.Adj (f i) (f (finRotate r i))) ∧
    Function.Injective (fun i => c s(f i, f (finRotate r i)))

/-- Janzer's rainbow-cycle bound with constant `K`: a properly edge-coloured finite simple
graph on `m` vertices with no rainbow `r`-cycle has at most `K m^{1 + 2/r}` edges. -/
def JanzerProp (r : ℕ) (K : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (κ : Type) (c : Sym2 V → κ),
    ProperEdgeColoring G c → (∀ f : Fin r → V, ¬ IsRainbowCycle G c r f) →
    (G.edgeFinset.card : ℝ) ≤ K * (Fintype.card V : ℝ) ^ (1 + 2 / (r : ℝ))

/-- Hypothesis (Janzer, rainbow Turán number of even cycles, with `k = r/2`). -/
def JanzerRainbowCycleBound (r : ℕ) : Prop := ∃ K : ℝ, JanzerProp r K

/-- Naor–Verstraëte bound with constant `K`: a bipartite graph with parts `L`, `R`,
`|L| ≤ |R|`, and no cycle of length `2r` has at most `K(|L| + |R| + |L|^{1/2+1/r}|R|^{1/2})`
edges. -/
def NVProp (r : ℕ) (K : ℝ) : Prop :=
  ∀ (L R : Type) [Fintype L] [Fintype R] (E : L → R → Prop) [∀ a b, Decidable (E a b)],
    Fintype.card L ≤ Fintype.card R →
    (¬ ∃ f : Fin r → L, ∃ g : Fin r → R, Function.Injective f ∧ Function.Injective g ∧
        ∀ i, E (f i) (g i) ∧ E (f (finRotate r i)) (g i)) →
    ((univ.filter (fun p : L × R => E p.1 p.2)).card : ℝ) ≤
      K * ((Fintype.card L : ℝ) + Fintype.card R +
        (Fintype.card L : ℝ) ^ ((1 : ℝ) / 2 + 1 / (r : ℝ)) * (Fintype.card R : ℝ) ^ ((1 : ℝ) / 2))

/-- Hypothesis (Naor–Verstraëte, bipartite Turán number of `C_{2r}` for even `r`). -/
def NaorVerstraeteBound (r : ℕ) : Prop := ∃ K : ℝ, NVProp r K

def No4Eq (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d → a * b ≠ c * d

lemma finRotate_ne_self {r : ℕ} (hr : 2 ≤ r) (i : Fin r) : finRotate r i ≠ i := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
  intro h
  have := congrArg Fin.val h
  have h2 := coe_finRotate (n := m + 1) i
  rw [h2] at this
  split_ifs at this with h1
  · subst h1; simp at this
  · omega

/-! ### Removing four-term equalities -/

lemma remove_4eq (A : Finset ℕ) (m : ℕ) :
    (∃ A' ⊆ A, No4Eq A' ∧ A.card ≤ A'.card + 4 * m) ∨
    (∃ B ⊆ A, ∃ D ⊆ A, Disjoint B D ∧ B.card = 2 * (m + 1) ∧ D.card = 2 * (m + 1) ∧
      ∏ b ∈ B, b = ∏ d ∈ D, d) := by
  induction m generalizing A with
  | zero =>
    by_cases h : No4Eq A
    · exact Or.inl ⟨A, subset_refl _, h, by simp⟩
    · right
      simp only [No4Eq, not_forall] at h
      obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hac, had, hbc, hbd, he⟩ := h
      refine ⟨{a, b}, by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption,
        {c, d}, by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption, ?_, ?_, ?_, ?_⟩
      · simp only [disjoint_insert_left, disjoint_insert_right, mem_insert, mem_singleton,
          disjoint_singleton_left]
        tauto
      · simp [hab]
      · simp [hcd]
      · simp [hab, hcd]; exact not_not.mp he
  | succ m ih =>
    by_cases h : No4Eq A
    · exact Or.inl ⟨A, subset_refl _, h, by omega⟩
    · simp only [No4Eq, not_forall] at h
      obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hac, had, hbc, hbd, he⟩ := h
      set A₁ := A \ {a, b, c, d} with hA₁
      have hsub : A₁ ⊆ A := sdiff_subset
      have hcard : A.card = A₁.card + 4 := by
        have h4 : ({a, b, c, d} : Finset ℕ).card = 4 := by
          simp [hab, hac, had, hbc, hbd, hcd]
        have hs : ({a, b, c, d} : Finset ℕ) ⊆ A := by
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption
        rw [hA₁, card_sdiff_of_subset hs, h4]
        have := card_le_card hs; omega
      rcases ih A₁ with ⟨A', hA', h4, hc'⟩ | ⟨B, hB, D, hD, hBD, hBc, hDc, hp⟩
      · exact Or.inl ⟨A', hA'.trans hsub, h4, by omega⟩
      · right
        have hBn : ∀ x ∈ B, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d := by
          intro x hx
          have := hB hx; rw [hA₁, mem_sdiff] at this; simp at this; tauto
        have hDn : ∀ x ∈ D, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d := by
          intro x hx
          have := hD hx; rw [hA₁, mem_sdiff] at this; simp at this; tauto
        have haB : a ∉ B := fun h => (hBn a h).1 rfl
        have hbB : b ∉ B := fun h => (hBn b h).2.1 rfl
        have hcD : c ∉ D := fun h => (hDn c h).2.2.1 rfl
        have hdD : d ∉ D := fun h => (hDn d h).2.2.2 rfl
        refine ⟨insert a (insert b B), ?_, insert c (insert d D), ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx; simp at hx; rcases hx with rfl | rfl | hx
          · exact ha
          · exact hb
          · exact hsub (hB hx)
        · intro x hx; simp at hx; rcases hx with rfl | rfl | hx
          · exact hc
          · exact hd
          · exact hsub (hD hx)
        · rw [disjoint_left]
          intro x hx hx'
          simp at hx hx'
          rcases hx with rfl | rfl | hx <;> rcases hx' with h' | h' | hx'
          all_goals first
            | (subst h'; tauto)
            | exact (hDn _ hx').1 rfl
            | exact (hDn _ hx').2.1 rfl
            | exact (hBn _ hx).2.2.1 (h'.symm ▸ rfl)
            | exact (hBn _ hx).2.2.2 (h'.symm ▸ rfl)
            | exact disjoint_left.mp hBD hx hx'
        · rw [card_insert_of_notMem (by simp [hab, haB]), card_insert_of_notMem hbB, hBc]; ring
        · rw [card_insert_of_notMem (by simp [hcd, hcD]), card_insert_of_notMem hdD, hDc]; ring
        · rw [prod_insert (by simp [hab, haB]), prod_insert hbB, prod_insert (by simp [hcd, hcD]),
            prod_insert hdD, hp, ← mul_assoc, ← mul_assoc, not_not.mp he]

lemma exists_no4eq {r : ℕ} (hr : Even r) (hr2 : 2 ≤ r) {A : Finset ℕ}
    (hA : DisjointProductFree r A) :
    ∃ A' ⊆ A, No4Eq A' ∧ DisjointProductFree r A' ∧ A.card ≤ A'.card + 2 * r := by
  obtain ⟨k, hk⟩ := hr
  rcases remove_4eq A (k - 1) with ⟨A', hA', h4, hc⟩ | ⟨B, hB, D, hD, hBD, hBc, hDc, hp⟩
  · refine ⟨A', hA', h4, fun B hB D hD => hA B (hB.trans hA') D (hD.trans hA'), by omega⟩
  · exact absurd hp (hA B hB D hD hBD (by omega) (by omega))


/-! ### Matchings and the pairing estimate -/

lemma exists_matching (s : Finset ℕ) : ∃ M : Finset (ℕ × ℕ),
    (∀ p ∈ M, p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 < p.2) ∧
    (∀ p ∈ M, ∀ q ∈ M, ∀ x, (x = p.1 ∨ x = p.2) → (x = q.1 ∨ x = q.2) → p = q) ∧
    s.card ≤ 2 * M.card + 1 := by
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases h : s.card ≤ 1
    · exact ⟨∅, by simp, by simp, by simpa⟩
    · have key : ∀ a ∈ s, ∀ b ∈ s, a < b → ∃ M : Finset (ℕ × ℕ),
          (∀ p ∈ M, p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 < p.2) ∧
          (∀ p ∈ M, ∀ q ∈ M, ∀ x, (x = p.1 ∨ x = p.2) → (x = q.1 ∨ x = q.2) → p = q) ∧
          s.card ≤ 2 * M.card + 1 := by
        intro a ha b hb hab
        set s' := (s.erase a).erase b with hs'
        have hss : s' ⊂ s := by
          refine ⟨fun x hx => ?_, fun hsub => ?_⟩
          · rw [hs'] at hx; exact mem_of_mem_erase (mem_of_mem_erase hx)
          · have := hsub ha; rw [hs'] at this; simp at this
        obtain ⟨M', h1, h2, h3⟩ := ih s' hss
        have hmem : ∀ x ∈ s', x ≠ a ∧ x ≠ b := by
          intro x hx; rw [hs'] at hx; simp at hx; tauto
        have hnot : (a, b) ∉ M' := fun hm => (hmem a (h1 _ hm).1).1 rfl
        have hcard : s.card = s'.card + 2 := by
          rw [hs', card_erase_of_mem (by simp [hb, (ne_of_lt hab).symm]), card_erase_of_mem ha]
          have : 2 ≤ s.card := by omega
          omega
        refine ⟨insert (a, b) M', ?_, ?_, ?_⟩
        · intro p hp
          rw [mem_insert] at hp
          rcases hp with rfl | hp
          · exact ⟨ha, hb, hab⟩
          · obtain ⟨q1, q2, q3⟩ := h1 p hp
            exact ⟨hss.1 q1, hss.1 q2, q3⟩
        · intro p hp q hq x hxp hxq
          rw [mem_insert] at hp hq
          rcases hp with rfl | hp <;> rcases hq with rfl | hq
          · rfl
          · exfalso
            obtain ⟨q1, q2, _⟩ := h1 q hq
            rcases hxq with rfl | rfl <;> rcases hxp with h' | h'
            all_goals simp only at h'
            · exact (hmem _ q1).1 h'
            · exact (hmem _ q1).2 h'
            · exact (hmem _ q2).1 h'
            · exact (hmem _ q2).2 h'
          · exfalso
            obtain ⟨q1, q2, _⟩ := h1 p hp
            rcases hxp with rfl | rfl <;> rcases hxq with h' | h'
            all_goals simp only at h'
            · exact (hmem _ q1).1 h'
            · exact (hmem _ q1).2 h'
            · exact (hmem _ q2).1 h'
            · exact (hmem _ q2).2 h'
          · exact h2 p hp q hq x hxp hxq
        · rw [card_insert_of_notMem hnot]; omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < s.card by omega)
      rcases lt_or_gt_of_ne hab with h' | h'
      · exact key a ha b hb h'
      · exact key b hb a ha h'


theorem pairing_bound {T : Type} [DecidableEq T] {r : ℕ} (hr2 : 2 ≤ r) {K : ℝ}
    (hK : JanzerProp r K) {A : Finset ℕ}
    (hA : DisjointProductFree r A) (h4 : No4Eq A)
    (ws : ℕ → ℕ) (wt : T → ℕ) (S : Finset ℕ) (E : Finset (ℕ × T))
    (hS : ∀ e ∈ E, e.1 ∈ S) (hlab : ∀ e ∈ E, ws e.1 * wt e.2 ∈ A)
    (hinj : Set.InjOn (fun e : ℕ × T => ws e.1 * wt e.2) E) :
    (E.card : ℝ) ≤ (E.image Prod.snd).card + 2 * K * (S.card : ℝ) ^ (1 + 2 / (r : ℝ)) := by
  classical
  set Timg := E.image Prod.snd with hTimg
  let Nb : T → Finset ℕ := fun t => (E.filter (fun e => e.2 = t)).image Prod.fst
  have hNb : ∀ t x, x ∈ Nb t ↔ (x, t) ∈ E := by
    intro t x
    simp only [Nb, mem_image, mem_filter]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨h1, h2⟩, h3⟩
      simp only at h2 h3; subst h2; subst h3; exact h1
    · intro h; exact ⟨(x, t), ⟨h, rfl⟩, rfl⟩
  choose M hM1 hM2 hM3 using fun t => exists_matching (Nb t)
  have hne : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ws e.1 * wt e.2 ≠ ws e'.1 * wt e'.2 :=
    fun e he e' he' hne h => hne (hinj he he' h)
  have huniq : ∀ t ∈ Timg, ∀ t' ∈ Timg, ∀ p ∈ M t, ∀ q ∈ M t',
      s(p.1, p.2) = s(q.1, q.2) → t = t' ∧ p = q := by
    intro t ht t' ht' p hp q hq heq
    obtain ⟨p1, p2, p3⟩ := hM1 t p hp
    obtain ⟨q1, q2, q3⟩ := hM1 t' q hq
    have hpq : p = q := by
      rcases Sym2.eq_iff.mp heq with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Prod.ext e1 e2
      · omega
    subst hpq
    refine ⟨?_, rfl⟩
    by_contra htt
    rw [hNb] at p1 p2 q1 q2
    have hp12 : p.1 ≠ p.2 := ne_of_lt p3
    apply h4 (ws p.1 * wt t) (hlab _ p1) (ws p.2 * wt t') (hlab _ q2) (ws p.1 * wt t')
      (hlab _ q1) (ws p.2 * wt t) (hlab _ p2)
    · exact hne _ p1 _ q2 (fun h => hp12 (Prod.mk.inj h).1)
    · exact hne _ q1 _ p2 (fun h => hp12 (Prod.mk.inj h).1)
    · exact hne _ p1 _ q1 (fun h => htt (Prod.mk.inj h).2)
    · exact hne _ p1 _ p2 (fun h => hp12 (Prod.mk.inj h).1)
    · exact hne _ q2 _ q1 (fun h => hp12 (Prod.mk.inj h).1.symm)
    · exact hne _ q2 _ p2 (fun h => htt (Prod.mk.inj h).2.symm)
    · ring
  let V := {x // x ∈ S}
  let G : SimpleGraph V := SimpleGraph.fromRel (fun u v : V => ∃ t ∈ Timg, (u.1, v.1) ∈ M t)
  let c : Sym2 V → Option T := fun e =>
    if h : ∃ t ∈ Timg, ∃ p ∈ M t, e.map Subtype.val = s(p.1, p.2) then
      some (Classical.choose h) else none
  have hc : ∀ e : Sym2 V, ∀ t ∈ Timg, ∀ p ∈ M t, e.map Subtype.val = s(p.1, p.2) →
      c e = some t := by
    intro e t ht p hp he
    have h : ∃ t ∈ Timg, ∃ p ∈ M t, e.map Subtype.val = s(p.1, p.2) := ⟨t, ht, p, hp, he⟩
    simp only [c]
    split
    · next h' =>
      obtain ⟨ht', p', hp', he'⟩ := Classical.choose_spec h'
      exact congrArg some (huniq _ ht' _ ht p' hp' p hp (he'.symm.trans he)).1
    · next h' => exact absurd h h'
  have hadj : ∀ u v : V, G.Adj u v → ∃ t ∈ Timg, ∃ p ∈ M t, s(u.1, v.1) = s(p.1, p.2) := by
    intro u v huv
    rw [SimpleGraph.fromRel_adj] at huv
    rcases huv with ⟨-, ⟨t, ht, h⟩ | ⟨t, ht, h⟩⟩
    · exact ⟨t, ht, _, h, rfl⟩
    · exact ⟨t, ht, _, h, Sym2.eq_swap⟩
  have hprop : ProperEdgeColoring G c := by
    intro u v w huv huw hvw hcol
    obtain ⟨t1, ht1, p1, hp1, e1⟩ := hadj u v huv
    obtain ⟨t2, ht2, p2, hp2, e2⟩ := hadj u w huw
    rw [hc s(u, v) t1 ht1 p1 hp1 (by rw [Sym2.map_mk]; exact e1),
        hc s(u, w) t2 ht2 p2 hp2 (by rw [Sym2.map_mk]; exact e2)] at hcol
    obtain rfl := Option.some.inj hcol
    have hu1 : u.1 = p1.1 ∨ u.1 = p1.2 := Sym2.mem_iff.mp (e1 ▸ Sym2.mem_mk_left _ _)
    have hu2 : u.1 = p2.1 ∨ u.1 = p2.2 := Sym2.mem_iff.mp (e2 ▸ Sym2.mem_mk_left _ _)
    have := hM2 t1 p1 hp1 p2 hp2 u.1 hu1 hu2
    subst this
    have h' : s(u.1, v.1) = s(u.1, w.1) := e1.trans e2.symm
    rw [Sym2.congr_right] at h'
    exact hvw (Subtype.ext h')
  have hnorain : ∀ f : Fin r → V, ¬ IsRainbowCycle G c r f := by
    rintro f ⟨hfinj, hfadj, hfcol⟩
    have hex : ∀ i, ∃ t, c s(f i, f (finRotate r i)) = some t ∧ ((f i).1, t) ∈ E ∧
        ((f (finRotate r i)).1, t) ∈ E := by
      intro i
      obtain ⟨t, ht, p, hp, e⟩ := hadj _ _ (hfadj i)
      refine ⟨t, hc _ t ht p hp (by rw [Sym2.map_mk]; exact e), ?_⟩
      obtain ⟨q1, q2, _⟩ := hM1 t p hp
      have hm1 : (f i).1 ∈ Nb t := by
        rcases Sym2.mem_iff.mp (e ▸ Sym2.mem_mk_left _ _ : (f i).1 ∈ s(p.1, p.2)) with h | h <;>
          rw [h] <;> assumption
      have hm2 : (f (finRotate r i)).1 ∈ Nb t := by
        rcases Sym2.mem_iff.mp (e ▸ Sym2.mem_mk_right _ _ :
          (f (finRotate r i)).1 ∈ s(p.1, p.2)) with h | h <;> rw [h] <;> assumption
      exact ⟨(hNb _ _).mp hm1, (hNb _ _).mp hm2⟩
    choose tt htt1 htt2 htt3 using hex
    have ttinj : Function.Injective tt := by
      intro i j h
      apply hfcol
      simp only [htt1, h]
    have hBinj : Function.Injective (fun i => ws (f i).1 * wt (tt i)) := by
      intro i j h
      exact ttinj (congrArg Prod.snd (hinj (htt2 i) (htt2 j) h))
    have hDinj : Function.Injective (fun i => ws (f (finRotate r i)).1 * wt (tt i)) := by
      intro i j h
      exact ttinj (congrArg Prod.snd (hinj (htt3 i) (htt3 j) h))
    set B := univ.image (fun i => ws (f i).1 * wt (tt i)) with hB
    set D := univ.image (fun i => ws (f (finRotate r i)).1 * wt (tt i)) with hD
    have hBc : B.card = r := by rw [hB, card_image_of_injective _ hBinj]; simp
    have hDc : D.card = r := by rw [hD, card_image_of_injective _ hDinj]; simp
    have hdisj : Disjoint B D := by
      rw [disjoint_left]
      intro x hx hx'
      simp only [B, D, mem_image, mem_univ, true_and] at hx hx'
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, hj⟩ := hx'
      have h' := hinj (htt3 j) (htt2 i) hj
      have hij : j = i := ttinj (congrArg Prod.snd h')
      subst hij
      have : f (finRotate r j) = f j := Subtype.ext (congrArg Prod.fst h')
      exact finRotate_ne_self hr2 j (hfinj this)
    have hBsub : B ⊆ A := by
      intro x hx; simp only [B, mem_image, mem_univ, true_and] at hx
      obtain ⟨i, rfl⟩ := hx; exact hlab _ (htt2 i)
    have hDsub : D ⊆ A := by
      intro x hx; simp only [D, mem_image, mem_univ, true_and] at hx
      obtain ⟨i, rfl⟩ := hx; exact hlab _ (htt3 i)
    apply hA B hBsub D hDsub hdisj hBc hDc
    rw [hB, hD, prod_image (fun i _ j _ h => hBinj h), prod_image (fun i _ j _ h => hDinj h),
      prod_mul_distrib, prod_mul_distrib]
    congr 1
    exact (Equiv.prod_comp (finRotate r) (fun i => ws (f i).1)).symm
  have hJ := hK V G (Option T) c hprop hnorain
  have hV : Fintype.card V = S.card := Fintype.card_coe S
  rw [hV] at hJ
  have hedge : (Timg.sigma M).card ≤ G.edgeFinset.card := by
    have h1 : ((Timg.sigma M).image (fun q => s(q.2.1, q.2.2))).card = (Timg.sigma M).card := by
      apply card_image_of_injOn
      rintro ⟨t, p⟩ hq ⟨t', q⟩ hq' heq
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe] at hq hq'
      obtain ⟨h1, h2⟩ := huniq t hq.1 t' hq'.1 p hq.2 q hq'.2 heq
      subst h1; subst h2; rfl
    have h2 : (Timg.sigma M).image (fun q => s(q.2.1, q.2.2)) ⊆
        G.edgeFinset.image (Sym2.map Subtype.val) := by
      intro e he
      simp only [mem_image, mem_sigma] at he
      obtain ⟨⟨t, p⟩, ⟨ht, hp⟩, rfl⟩ := he
      obtain ⟨q1, q2, q3⟩ := hM1 t p hp
      have hs1 : p.1 ∈ S := hS _ ((hNb t p.1).mp q1)
      have hs2 : p.2 ∈ S := hS _ ((hNb t p.2).mp q2)
      refine mem_image.mpr ⟨s(⟨p.1, hs1⟩, ⟨p.2, hs2⟩), ?_, by simp⟩
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.fromRel_adj]
      exact ⟨fun h => by rw [Subtype.mk.injEq] at h; omega, Or.inl ⟨t, ht, hp⟩⟩
    rw [← h1]
    exact (card_le_card h2).trans card_image_le
  have hcount : E.card ≤ Timg.card + 2 * (Timg.sigma M).card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := Timg)
      (fun x hx => mem_image_of_mem _ hx), card_sigma, mul_sum]
    have : ∀ t ∈ Timg, (E.filter (fun a => a.2 = t)).card ≤ 1 + 2 * (M t).card := by
      intro t _
      have hcn : (Nb t).card = (E.filter (fun a => a.2 = t)).card := by
        apply card_image_of_injOn
        rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' h
        have e1 : b = t := (mem_filter.mp (mem_coe.mp hab)).2
        have e2 : b' = t := (mem_filter.mp (mem_coe.mp hab')).2
        simp only at h
        rw [e1, e2, h]
      have := hM3 t
      omega
    calc ∑ t ∈ Timg, (E.filter (fun a => a.2 = t)).card ≤ ∑ t ∈ Timg, (1 + 2 * (M t).card) :=
          sum_le_sum this
      _ = Timg.card + ∑ t ∈ Timg, 2 * (M t).card := by rw [sum_add_distrib]; simp
  have h1 : (E.card : ℝ) ≤ Timg.card + 2 * (G.edgeFinset.card : ℝ) := by
    have : (E.card : ℝ) ≤ (Timg.card : ℝ) + 2 * ((Timg.sigma M).card : ℝ) := by exact_mod_cast hcount
    have h' : ((Timg.sigma M).card : ℝ) ≤ G.edgeFinset.card := by exact_mod_cast hedge
    linarith
  linarith


/-! ### The crossed-coordinate estimate -/

lemma sqrt_bound_of_sq {m R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (_hm : 0 ≤ m)
    (h : m ^ 2 ≤ R * m + R * B) : m ≤ R + Real.sqrt (R * B) := by
  by_contra hc
  rw [not_le] at hc
  have hs := Real.sqrt_nonneg (R * B)
  have hs2 := Real.sq_sqrt (mul_nonneg hR hB)
  set s := Real.sqrt (R * B)
  have h1 : s < m - R := by linarith
  have h2 : s * s < m * (m - R) := by
    calc s * s ≤ s * (m - R) := by nlinarith
      _ < m * (m - R) := by nlinarith
  nlinarith

theorem crossed_bound {r : ℕ} {K : ℝ} (hK : JanzerProp r K) {A : Finset ℕ}
    (hA : DisjointProductFree r A) (hA0 : 0 ∉ A) (F : Finset (ℕ × ℕ × ℕ))
    (hlab : ∀ t ∈ F, t.1 * t.2.1 * t.2.2 ∈ A)
    (hinj : Set.InjOn (fun t : ℕ × ℕ × ℕ => t.1 * t.2.1 * t.2.2) F)
    (l1 : ∀ t ∈ F, ∀ t' ∈ F, t.1 = t'.1 → t.2.1 = t'.2.1 → t = t')
    (l2 : ∀ t ∈ F, ∀ t' ∈ F, t.1 = t'.1 → t.2.2 = t'.2.2 → t = t')
    (l3 : ∀ t ∈ F, ∀ t' ∈ F, t.2.1 = t'.2.1 → t.2.2 = t'.2.2 → t = t') :
    (F.card : ℝ) ≤ (F.image (fun t => t.2.2)).card +
      Real.sqrt ((F.image (fun t => t.2.2)).card *
        (K * (2 * (F.image (fun t => t.1)).card * (F.image (fun t => t.2.1)).card : ℝ) ^
          (1 + 2 / (r : ℝ)))) := by
  classical
  set Px := F.image (fun t => t.1) with hPx
  set Qy := F.image (fun t => t.2.1) with hQy
  set Rz := F.image (fun t => t.2.2) with hRz
  set W := Px ×ˢ Qy with hW
  have hpos : ∀ t ∈ F, 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 := by
    intro t ht
    have h := hlab t ht
    have : t.1 * t.2.1 * t.2.2 ≠ 0 := fun h0 => hA0 (h0 ▸ h)
    simp only [ne_eq, mul_eq_zero, not_or] at this
    omega
  set Pairs := (F ×ˢ F).filter (fun q => q.1 ≠ q.2 ∧ q.1.2.2 = q.2.2.2) with hPairs
  have hmemP : ∀ q, q ∈ Pairs ↔ q.1 ∈ F ∧ q.2 ∈ F ∧ q.1 ≠ q.2 ∧ q.1.2.2 = q.2.2.2 := by
    intro q; simp [Pairs, and_assoc]
  let Lv : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) → ℕ × ℕ := fun q => (q.1.1, q.2.2.1)
  let Rv : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) → ℕ × ℕ := fun q => (q.2.1, q.1.2.1)
  let V := {w // w ∈ W} ⊕ {w // w ∈ W}
  let π : V → (ℕ × ℕ) ⊕ (ℕ × ℕ) := Sum.map Subtype.val Subtype.val
  have hπinj : Function.Injective π :=
    Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩
  let G : SimpleGraph V := SimpleGraph.fromRel
    (fun u v => ∃ q ∈ Pairs, π u = Sum.inl (Lv q) ∧ π v = Sum.inr (Rv q))
  have huniq : ∀ q ∈ Pairs, ∀ q' ∈ Pairs,
      s(Sum.inl (Lv q), Sum.inr (Rv q)) = (s(Sum.inl (Lv q'), Sum.inr (Rv q')) :
        Sym2 ((ℕ × ℕ) ⊕ (ℕ × ℕ))) → q = q' := by
    intro q hq q' hq' h
    rw [hmemP] at hq hq'
    rcases Sym2.eq_iff.mp h with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Lv, Rv] at e1 e2
      exact Prod.ext (l1 _ hq.1 _ hq'.1 e1.1 e2.2) (l1 _ hq.2.1 _ hq'.2.1 e2.1 e1.2)
    · simp at e1
  let c : Sym2 V → ℕ := fun e =>
    if h : ∃ q ∈ Pairs, e.map π = s(Sum.inl (Lv q), Sum.inr (Rv q)) then
      (Classical.choose h).1.2.2 else 0
  have hc : ∀ e : Sym2 V, ∀ q ∈ Pairs, e.map π = s(Sum.inl (Lv q), Sum.inr (Rv q)) →
      c e = q.1.2.2 := by
    intro e q hq he
    have h : ∃ q ∈ Pairs, e.map π = s(Sum.inl (Lv q), Sum.inr (Rv q)) := ⟨q, hq, he⟩
    simp only [c]
    split
    · next h' =>
      obtain ⟨hq', he'⟩ := Classical.choose_spec h'
      rw [huniq _ hq' _ hq (he'.symm.trans he)]
    · next h' => exact absurd h h'
  have hadj : ∀ u v : V, G.Adj u v → ∃ q ∈ Pairs,
      (π u = Sum.inl (Lv q) ∧ π v = Sum.inr (Rv q)) ∨
      (π v = Sum.inl (Lv q) ∧ π u = Sum.inr (Rv q)) := by
    intro u v huv
    rw [SimpleGraph.fromRel_adj] at huv
    rcases huv with ⟨-, ⟨q, hq, h1, h2⟩ | ⟨q, hq, h1, h2⟩⟩
    · exact ⟨q, hq, Or.inl ⟨h1, h2⟩⟩
    · exact ⟨q, hq, Or.inr ⟨h1, h2⟩⟩
  have hcadj : ∀ u v : V, ∀ q ∈ Pairs,
      ((π u = Sum.inl (Lv q) ∧ π v = Sum.inr (Rv q)) ∨
      (π v = Sum.inl (Lv q) ∧ π u = Sum.inr (Rv q))) → c s(u, v) = q.1.2.2 := by
    intro u v q hq h
    apply hc _ q hq
    rw [Sym2.map_mk]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact Sym2.eq_swap
  have hprop : ProperEdgeColoring G c := by
    intro u v w huv huw hvw hcol
    obtain ⟨q1, hq1, o1⟩ := hadj u v huv
    obtain ⟨q2, hq2, o2⟩ := hadj u w huw
    rw [hcadj u v q1 hq1 o1, hcadj u w q2 hq2 o2] at hcol
    have m1 := (hmemP q1).mp hq1
    have m2 := (hmemP q2).mp hq2
    apply hvw
    apply hπinj
    rcases o1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases o2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
    · rw [a1] at a2
      simp only [Sum.inl.injEq, Prod.mk.injEq, Lv] at a2
      have e1 : q1.1 = q2.1 := l2 _ m1.1 _ m2.1 a2.1 hcol
      have e2 : q1.2 = q2.2 := l3 _ m1.2.1 _ m2.2.1 a2.2 (by rw [← m1.2.2.2, ← m2.2.2.2, hcol])
      have : q1 = q2 := Prod.ext e1 e2
      rw [b1, b2, this]
    · rw [a1] at b2; simp at b2
    · rw [b1] at a2; simp at a2
    · rw [b1] at b2
      simp only [Sum.inr.injEq, Prod.mk.injEq, Rv] at b2
      have e2 : q1.2 = q2.2 := l2 _ m1.2.1 _ m2.2.1 b2.1 (by rw [← m1.2.2.2, ← m2.2.2.2, hcol])
      have e1 : q1.1 = q2.1 := l3 _ m1.1 _ m2.1 b2.2 hcol
      have : q1 = q2 := Prod.ext e1 e2
      rw [a1, a2, this]
  let num : (ℕ × ℕ) ⊕ (ℕ × ℕ) → ℕ := Sum.elim Prod.fst Prod.fst
  let den : (ℕ × ℕ) ⊕ (ℕ × ℕ) → ℕ := Sum.elim Prod.snd Prod.snd
  have hnumpos : ∀ v : V, 0 < num (π v) ∧ 0 < den (π v) := by
    have hw : ∀ w ∈ W, 0 < w.1 ∧ 0 < w.2 := by
      intro w hw
      rw [hW, mem_product, hPx, hQy, mem_image, mem_image] at hw
      obtain ⟨⟨t, ht, h1⟩, ⟨t', ht', h2⟩⟩ := hw
      rw [← h1, ← h2]
      exact ⟨(hpos t ht).1, (hpos t' ht').2.1⟩
    rintro (⟨w, hw'⟩ | ⟨w, hw'⟩)
    · exact hw w hw'
    · exact hw w hw'
  have hnorain : ∀ f : Fin r → V, ¬ IsRainbowCycle G c r f := by
    rintro f ⟨hfinj, hfadj, hfcol⟩
    have hex : ∀ i, ∃ α β : ℕ × ℕ × ℕ, α ∈ F ∧ β ∈ F ∧ α ≠ β ∧ α.2.2 = β.2.2 ∧
        c s(f i, f (finRotate r i)) = α.2.2 ∧
        num (π (f i)) * den (π (f (finRotate r i))) * (β.1 * β.2.1 * β.2.2) =
          num (π (f (finRotate r i))) * den (π (f i)) * (α.1 * α.2.1 * α.2.2) := by
      intro i
      obtain ⟨q, hq, o⟩ := hadj _ _ (hfadj i)
      have hcq := hcadj _ _ q hq o
      have m := (hmemP q).mp hq
      rcases o with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨q.1, q.2, m.1, m.2.1, m.2.2.1, m.2.2.2, hcq, ?_⟩
        rw [h1, h2]
        simp only [num, den, Sum.elim_inl, Sum.elim_inr, Lv, Rv]
        rw [m.2.2.2]; ring
      · refine ⟨q.2, q.1, m.2.1, m.1, fun h => m.2.2.1 h.symm, m.2.2.2.symm,
          hcq.trans m.2.2.2, ?_⟩
        rw [h1, h2]
        simp only [num, den, Sum.elim_inl, Sum.elim_inr, Lv, Rv]
        rw [m.2.2.2]; ring
    choose α β hα hβ hαβ hz hcol heq using hex
    have zinj : Function.Injective (fun i => (α i).2.2) := by
      intro i j h
      apply hfcol
      simp only [hcol]
      exact h
    let lab : ℕ × ℕ × ℕ → ℕ := fun t => t.1 * t.2.1 * t.2.2
    have hAinj : Function.Injective (fun i => lab (α i)) := by
      intro i j h
      exact zinj (congrArg (fun t => t.2.2) (hinj (hα i) (hα j) h))
    have hBinj : Function.Injective (fun i => lab (β i)) := by
      intro i j h
      apply zinj
      have := congrArg (fun t => t.2.2) (hinj (hβ i) (hβ j) h)
      simp only at this ⊢
      rw [hz i, hz j]; exact this
    set SA := univ.image (fun i => lab (α i)) with hSA
    set SB := univ.image (fun i => lab (β i)) with hSB
    have hAc : SA.card = r := by rw [hSA, card_image_of_injective _ hAinj]; simp
    have hBc : SB.card = r := by rw [hSB, card_image_of_injective _ hBinj]; simp
    have hdisj : Disjoint SA SB := by
      rw [disjoint_left]
      intro x hx hx'
      simp only [SA, SB, mem_image, mem_univ, true_and] at hx hx'
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, hj⟩ := hx'
      have h' := hinj (hβ j) (hα i) hj
      have hij : j = i := zinj (by simp only; rw [hz j]; exact congrArg (fun t => t.2.2) h')
      subst hij
      exact hαβ j h'.symm
    have hAsub : SA ⊆ A := by
      intro x hx; simp only [SA, mem_image, mem_univ, true_and] at hx
      obtain ⟨i, rfl⟩ := hx; exact hlab _ (hα i)
    have hBsub : SB ⊆ A := by
      intro x hx; simp only [SB, mem_image, mem_univ, true_and] at hx
      obtain ⟨i, rfl⟩ := hx; exact hlab _ (hβ i)
    apply hA SA hAsub SB hBsub hdisj hAc hBc
    rw [hSA, hSB, prod_image (fun i _ j _ h => hAinj h), prod_image (fun i _ j _ h => hBinj h)]
    have hprod := congrArg (fun g : Fin r → ℕ => ∏ i, g i) (funext heq)
    simp only [prod_mul_distrib] at hprod
    have e1 : ∏ i, den (π (f (finRotate r i))) = ∏ i, den (π (f i)) :=
      Equiv.prod_comp (finRotate r) (fun i => den (π (f i)))
    have e2 : ∏ i, num (π (f (finRotate r i))) = ∏ i, num (π (f i)) :=
      Equiv.prod_comp (finRotate r) (fun i => num (π (f i)))
    rw [e1, e2] at hprod
    have hX : 0 < (∏ i, num (π (f i))) * ∏ i, den (π (f i)) :=
      Nat.mul_pos (prod_pos fun i _ => (hnumpos _).1) (prod_pos fun i _ => (hnumpos _).2)
    have : (∏ i, num (π (f i))) * (∏ i, den (π (f i))) * ∏ i, lab (β i) =
        (∏ i, num (π (f i))) * (∏ i, den (π (f i))) * ∏ i, lab (α i) := by
      simp only [lab]
      calc _ = (∏ i, num (π (f i))) * (∏ i, den (π (f i))) *
              ∏ i, ((β i).1 * (β i).2.1 * (β i).2.2) := rfl
        _ = (∏ i, num (π (f i))) * (∏ i, den (π (f i))) *
              ∏ i, ((α i).1 * (α i).2.1 * (α i).2.2) := by
            have := hprod
            simp only [prod_mul_distrib] at this ⊢
            linarith
    exact (Nat.eq_of_mul_eq_mul_left hX this).symm
  have hJ := hK V G ℕ c hprop hnorain
  have hV : Fintype.card V = 2 * Px.card * Qy.card := by
    simp only [V, Fintype.card_sum, Fintype.card_coe, hW, card_product]; ring
  rw [hV] at hJ
  -- counting edges
  have hedge : Pairs.card ≤ G.edgeFinset.card := by
    have h1 : (Pairs.image (fun q => (s(Sum.inl (Lv q), Sum.inr (Rv q)) :
        Sym2 ((ℕ × ℕ) ⊕ (ℕ × ℕ))))).card = Pairs.card :=
      card_image_of_injOn (fun q hq q' hq' h => huniq q hq q' hq' h)
    have h2 : Pairs.image (fun q => (s(Sum.inl (Lv q), Sum.inr (Rv q)) :
        Sym2 ((ℕ × ℕ) ⊕ (ℕ × ℕ)))) ⊆ G.edgeFinset.image (Sym2.map π) := by
      intro e he
      rw [mem_image] at he
      obtain ⟨q, hq, rfl⟩ := he
      have m := (hmemP q).mp hq
      have hL : Lv q ∈ W := by
        rw [hW, mem_product]
        exact ⟨mem_image_of_mem _ m.1, mem_image_of_mem _ m.2.1⟩
      have hR : Rv q ∈ W := by
        rw [hW, mem_product]
        exact ⟨mem_image_of_mem _ m.2.1, mem_image_of_mem _ m.1⟩
      refine mem_image.mpr ⟨s(Sum.inl ⟨Lv q, hL⟩, Sum.inr ⟨Rv q, hR⟩), ?_, rfl⟩
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.fromRel_adj]
      exact ⟨Sum.inl_ne_inr, Or.inl ⟨q, hq, rfl, rfl⟩⟩
    rw [← h1]
    exact (card_le_card h2).trans card_image_le
  -- Cauchy–Schwarz
  set d : ℕ → ℕ := fun z => (F.filter (fun t => t.2.2 = z)).card with hd
  have hm : F.card = ∑ z ∈ Rz, d z :=
    card_eq_sum_card_fiberwise (f := fun t : ℕ × ℕ × ℕ => t.2.2) (t := Rz)
      (fun x hx => mem_image_of_mem _ hx)
  set Diag := (F ×ˢ F).filter (fun q => q.1.2.2 = q.2.2.2) with hDiag
  have hsq : Diag.card = ∑ z ∈ Rz, d z ^ 2 := by
    rw [card_eq_sum_card_fiberwise (f := fun q => q.1.2.2) (t := Rz)]
    · apply sum_congr rfl
      intro z _
      rw [sq, hd, ← card_product]
      congr 1
      ext ⟨a, b⟩
      simp only [hDiag, mem_filter, mem_product]
      constructor
      · rintro ⟨⟨⟨ha, hb⟩, hab⟩, hz⟩
        exact ⟨⟨ha, hz⟩, hb, hab ▸ hz⟩
      · rintro ⟨⟨ha, hz⟩, hb, hz'⟩
        exact ⟨⟨⟨ha, hb⟩, hz.trans hz'.symm⟩, hz⟩
    · intro q hq
      rw [mem_coe, hDiag, mem_filter, mem_product] at hq
      exact mem_coe.mpr (mem_image_of_mem _ hq.1.1)
  have hDiagle : Diag.card ≤ Pairs.card + F.card := by
    have : Diag ⊆ Pairs ∪ F.image (fun t => (t, t)) := by
      intro q hq
      rw [hDiag, mem_filter, mem_product] at hq
      rw [mem_union]
      by_cases h : q.1 = q.2
      · right; rw [mem_image]; exact ⟨q.1, hq.1.1, by rw [Prod.ext_iff]; exact ⟨rfl, h⟩⟩
      · left; rw [hmemP]; exact ⟨hq.1.1, hq.1.2, h, hq.2⟩
    calc Diag.card ≤ (Pairs ∪ F.image (fun t => (t, t))).card := card_le_card this
      _ ≤ Pairs.card + (F.image (fun t => (t, t))).card := card_union_le _ _
      _ ≤ Pairs.card + F.card := by gcongr; exact card_image_le
  have hCS : ((F.card : ℝ)) ^ 2 ≤ Rz.card * ∑ z ∈ Rz, (d z : ℝ) ^ 2 := by
    rw [hm]; push_cast
    exact sq_sum_le_card_mul_sum_sq
  have hsumsq : ∑ z ∈ Rz, (d z : ℝ) ^ 2 ≤ (Pairs.card : ℝ) + F.card := by
    have : ((∑ z ∈ Rz, d z ^ 2 : ℕ) : ℝ) ≤ (Pairs.card + F.card : ℕ) := by
      exact_mod_cast hsq ▸ hDiagle
    push_cast at this; exact this
  have hP : (Pairs.card : ℝ) ≤ K * ((2 * Px.card * Qy.card : ℕ) : ℝ) ^ (1 + 2 / (r : ℝ)) :=
    le_trans (by exact_mod_cast hedge) hJ
  push_cast at hP
  have hB0 : 0 ≤ K * (2 * (Px.card : ℝ) * Qy.card) ^ (1 + 2 / (r : ℝ)) :=
    le_trans (Nat.cast_nonneg _) hP
  apply sqrt_bound_of_sq (Nat.cast_nonneg _) hB0 (Nat.cast_nonneg _)
  have hR0 : (0 : ℝ) ≤ Rz.card := Nat.cast_nonneg _
  calc (F.card : ℝ) ^ 2 ≤ Rz.card * ((Pairs.card : ℝ) + F.card) :=
        hCS.trans (mul_le_mul_of_nonneg_left hsumsq hR0)
    _ ≤ Rz.card * (K * (2 * (Px.card : ℝ) * Qy.card) ^ (1 + 2 / (r : ℝ)) + F.card) := by
        gcongr
    _ = _ := by ring


/-! ### Two-factor integers via the Naor–Verstraëte bound -/

theorem split_bound {r : ℕ} (hr2 : 2 ≤ r) {K : ℝ} (hK : NVProp r K) {A : Finset ℕ}
    (hA : DisjointProductFree r A) (E : Finset (ℕ × ℕ))
    (hlab : ∀ e ∈ E, e.1 * e.2 ∈ A) (hinj : Set.InjOn (fun e : ℕ × ℕ => e.1 * e.2) E)
    (Ls Rs : Finset ℕ) (hL : ∀ e ∈ E, e.1 ∈ Ls) (hR : ∀ e ∈ E, e.2 ∈ Rs)
    (hcard : Ls.card ≤ Rs.card) :
    (E.card : ℝ) ≤ K * ((Ls.card : ℝ) + Rs.card +
      (Ls.card : ℝ) ^ ((1 : ℝ) / 2 + 1 / (r : ℝ)) * (Rs.card : ℝ) ^ ((1 : ℝ) / 2)) := by
  classical
  let L := {x // x ∈ Ls}
  let R := {x // x ∈ Rs}
  let Er : L → R → Prop := fun a b => (a.1, b.1) ∈ E
  have hcL : Fintype.card L = Ls.card := Fintype.card_coe Ls
  have hcR : Fintype.card R = Rs.card := Fintype.card_coe Rs
  have hno : ¬ ∃ f : Fin r → L, ∃ g : Fin r → R, Function.Injective f ∧ Function.Injective g ∧
      ∀ i, Er (f i) (g i) ∧ Er (f (finRotate r i)) (g i) := by
    rintro ⟨f, g, hf, hg, hfg⟩
    have hBinj : Function.Injective (fun i => (f i).1 * (g i).1) := by
      intro i j h
      exact hg (Subtype.ext (congrArg Prod.snd (hinj (hfg i).1 (hfg j).1 h)))
    have hDinj : Function.Injective (fun i => (f (finRotate r i)).1 * (g i).1) := by
      intro i j h
      exact hg (Subtype.ext (congrArg Prod.snd (hinj (hfg i).2 (hfg j).2 h)))
    set B := univ.image (fun i => (f i).1 * (g i).1) with hB
    set D := univ.image (fun i => (f (finRotate r i)).1 * (g i).1) with hD
    have hBc : B.card = r := by rw [hB, card_image_of_injective _ hBinj]; simp
    have hDc : D.card = r := by rw [hD, card_image_of_injective _ hDinj]; simp
    have hdisj : Disjoint B D := by
      rw [disjoint_left]
      intro x hx hx'
      simp only [B, D, mem_image, mem_univ, true_and] at hx hx'
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, hj⟩ := hx'
      have h' := hinj (hfg j).2 (hfg i).1 hj
      have hij : j = i := hg (Subtype.ext (congrArg Prod.snd h'))
      subst hij
      have : f (finRotate r j) = f j := Subtype.ext (congrArg Prod.fst h')
      exact finRotate_ne_self hr2 j (hf this)
    have hBsub : B ⊆ A := by
      intro x hx; simp only [B, mem_image, mem_univ, true_and] at hx
      obtain ⟨i, rfl⟩ := hx; exact hlab _ (hfg i).1
    have hDsub : D ⊆ A := by
      intro x hx; simp only [D, mem_image, mem_univ, true_and] at hx
      obtain ⟨i, rfl⟩ := hx; exact hlab _ (hfg i).2
    apply hA B hBsub D hDsub hdisj hBc hDc
    rw [hB, hD, prod_image (fun i _ j _ h => hBinj h), prod_image (fun i _ j _ h => hDinj h),
      prod_mul_distrib, prod_mul_distrib]
    congr 1
    exact (Equiv.prod_comp (finRotate r) (fun i => (f i).1)).symm
  have h := hK L R Er (by rw [hcL, hcR]; exact hcard) hno
  rw [hcL, hcR] at h
  refine le_trans ?_ h
  have hsub : E ⊆ (univ.filter (fun p : L × R => Er p.1 p.2)).image
      (fun p => (p.1.1, p.2.1)) := by
    intro e he
    rw [mem_image]
    exact ⟨(⟨e.1, hL e he⟩, ⟨e.2, hR e he⟩), by simpa [Er] using he, rfl⟩
  exact_mod_cast (card_le_card hsub).trans card_image_le


/-! ### Factorizations -/

def HasBigPrime (N : ℝ) (a : ℕ) : Prop := ∃ p, p.Prime ∧ p ∣ a ∧ N < p

def HasSplit (N : ℝ) (a : ℕ) : Prop := ∃ u v : ℕ, a = u * v ∧ u ≤ v ∧ (v : ℝ) ≤ N

noncomputable def Trip (N : ℝ) (a : ℕ) : Finset (ℕ × ℕ × ℕ) := by
  classical
  exact (a.divisors ×ˢ a.divisors ×ˢ a.divisors).filter
    (fun t => t.1 * t.2.1 * t.2.2 = a ∧ (t.1 : ℝ) ≤ N ∧ (t.2.1 : ℝ) ≤ N ∧ (t.2.2 : ℝ) ≤ N)

lemma mem_Trip {N : ℝ} {a : ℕ} (ha : 0 < a) (t : ℕ × ℕ × ℕ) :
    t ∈ Trip N a ↔ t.1 * t.2.1 * t.2.2 = a ∧ (t.1 : ℝ) ≤ N ∧ (t.2.1 : ℝ) ≤ N ∧
      (t.2.2 : ℝ) ≤ N := by
  classical
  unfold Trip
  simp only [mem_filter, mem_product, Nat.mem_divisors]
  constructor
  · rintro ⟨-, h⟩; exact h
  · intro h
    refine ⟨⟨⟨?_, ha.ne'⟩, ⟨?_, ha.ne'⟩, ⟨?_, ha.ne'⟩⟩, h⟩
    · exact ⟨t.2.1 * t.2.2, by rw [← h.1]; ring⟩
    · exact ⟨t.1 * t.2.2, by rw [← h.1]; ring⟩
    · exact ⟨t.1 * t.2.1, by rw [← h.1]; ring⟩

lemma split_of_le {N : ℝ} {a u v : ℕ} (h : a = u * v) (hu : (u : ℝ) ≤ N) (hv : (v : ℝ) ≤ N) :
    HasSplit N a := by
  rcases le_total u v with huv | huv
  · exact ⟨u, v, h, huv, hv⟩
  · exact ⟨v, u, by rw [h, mul_comm], huv, hu⟩

/-- The largest divisor of `a` not exceeding `N`. -/
lemma exists_max_divisor {N : ℝ} (hN : 1 ≤ N) {a : ℕ} (ha : 0 < a) :
    ∃ d, d ∣ a ∧ (d : ℝ) ≤ N ∧ ∀ e, e ∣ a → (e : ℝ) ≤ N → e ≤ d := by
  classical
  have hne : (a.divisors.filter (fun d : ℕ => (d : ℝ) ≤ N)).Nonempty :=
    ⟨1, by simp [hN, ha.ne']⟩
  refine ⟨(a.divisors.filter (fun d : ℕ => (d : ℝ) ≤ N)).max' hne, ?_, ?_,
    fun e he heN => le_max' _ e ?_⟩
  · exact (Nat.mem_divisors.mp (mem_filter.mp (max'_mem _ hne)).1).1
  · exact (mem_filter.mp (max'_mem _ hne)).2
  · simp [he, ha.ne', heN]

lemma trip_nonempty {n : ℕ} {N : ℝ} (hN : 1 ≤ N) (hnN : (n : ℝ) < N ^ 2) {a : ℕ}
    (ha : 0 < a) (han : a ≤ n) (hbig : ¬ HasBigPrime N a) (hsp : ¬ HasSplit N a) :
    (Trip N a).Nonempty := by
  obtain ⟨z, hza, hzN, hzmax⟩ := exists_max_divisor hN ha
  obtain ⟨b, hb⟩ := hza
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h; omega
    · exact h
  have hbN : N < b := by
    by_contra h
    exact hsp (split_of_le hb hzN (not_lt.mp h))
  obtain ⟨y, hyb, hyN, hymax⟩ := exists_max_divisor hN hb0
  obtain ⟨x, hx⟩ := hyb
  have hxN : (x : ℝ) ≤ N := by
    by_contra hxN
    rw [not_le] at hxN
    have hx2 : 2 ≤ x := by
      have : (1 : ℝ) < x := lt_of_le_of_lt hN hxN
      exact_mod_cast this
    set p := x.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpx : p ∣ x := Nat.minFac_dvd x
    have hpa : p ∣ a := by
      rw [hb, hx]; exact Dvd.dvd.mul_left (Dvd.dvd.mul_left hpx _) _
    have hpN : (p : ℝ) ≤ N := by
      by_contra h; exact hbig ⟨p, hp, hpa, not_le.mp h⟩
    have hpy : p ≤ y := hymax p (by rw [hx]; exact Dvd.dvd.mul_left hpx _) hpN
    have hyp : N < (y * p : ℕ) := by
      by_contra h
      have := hymax (y * p) (by rw [hx]; exact Nat.mul_dvd_mul_left y hpx) (not_lt.mp h)
      have hy0 : 0 < y := by
        rcases Nat.eq_zero_or_pos y with h0 | h0
        · subst h0; omega
        · exact h0
      have := hp.two_le
      nlinarith
    have hyz : y ≤ z := hzmax y ⟨x * z, by rw [hb, hx]; ring⟩ hyN
    have h1 : N < (y : ℝ) * y := by
      have : ((y * p : ℕ) : ℝ) ≤ (y : ℝ) * y := by
        push_cast; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hpy) (Nat.cast_nonneg _)
      linarith
    have h2 : (a : ℝ) = x * y * z := by rw [hb, hx]; push_cast; ring
    have h3 : (y : ℝ) * y ≤ (y : ℝ) * z :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hyz) (Nat.cast_nonneg _)
    have h4 : (a : ℝ) ≤ n := by exact_mod_cast han
    have hN0 : 0 < N := by linarith
    have : N * N < (a : ℝ) := by
      rw [h2]
      have : N * N < (x : ℝ) * (y * z) := by
        have hyz' : N < (y : ℝ) * z := lt_of_lt_of_le h1 h3
        calc N * N < N * ((y : ℝ) * z) := mul_lt_mul_of_pos_left hyz' hN0
          _ ≤ (x : ℝ) * (y * z) := mul_le_mul_of_nonneg_right hxN.le (by positivity)
      linarith
    nlinarith
  exact ⟨(x, y, z), (mem_Trip ha _).mpr ⟨by rw [hb, hx]; ring, hxN, hyN, hzN⟩⟩


noncomputable def tau (N : ℝ) (a : ℕ) : ℕ × ℕ × ℕ :=
  if h : (Trip N a).Nonempty then
    (min (Classical.choose ((Trip N a).exists_max_image (fun t => t.2.2) h)).1
        (Classical.choose ((Trip N a).exists_max_image (fun t => t.2.2) h)).2.1,
      max (Classical.choose ((Trip N a).exists_max_image (fun t => t.2.2) h)).1
        (Classical.choose ((Trip N a).exists_max_image (fun t => t.2.2) h)).2.1,
      (Classical.choose ((Trip N a).exists_max_image (fun t => t.2.2) h)).2.2)
  else (0, 0, 0)

lemma tau_spec {n : ℕ} {N : ℝ} (hN : 1 ≤ N) (hnN : (n : ℝ) < N ^ 2) {a : ℕ}
    (ha : 0 < a) (han : a ≤ n) (hbig : ¬ HasBigPrime N a) (hsp : ¬ HasSplit N a) :
    (tau N a).1 * (tau N a).2.1 * (tau N a).2.2 = a ∧ (tau N a).1 ≤ (tau N a).2.1 ∧
    (tau N a).2.1 ≤ (tau N a).2.2 ∧ ((tau N a).2.2 : ℝ) ≤ N ∧
    (∀ x y z : ℕ, x * y * z = a → (x : ℝ) ≤ N → (y : ℝ) ≤ N → (z : ℝ) ≤ N →
      z ≤ (tau N a).2.2) ∧
    N < ((tau N a).1 : ℝ) * (tau N a).2.1 := by
  have h := trip_nonempty hN hnN ha han hbig hsp
  have spec := Classical.choose_spec ((Trip N a).exists_max_image (fun t => t.2.2) h)
  set t := Classical.choose ((Trip N a).exists_max_image (fun t => t.2.2) h) with ht
  have htau : tau N a = (min t.1 t.2.1, max t.1 t.2.1, t.2.2) := by
    unfold tau
    split
    · rfl
    · contradiction
  rw [htau]
  obtain ⟨hmem, hmax⟩ := spec
  rw [mem_Trip ha] at hmem
  obtain ⟨hprod, hx, hy, hz⟩ := hmem
  have hxz : t.1 ≤ t.2.2 :=
    hmax (t.2.1, t.2.2, t.1) ((mem_Trip ha _).mpr ⟨by rw [← hprod]; ring, hy, hz, hx⟩)
  have hyz : t.2.1 ≤ t.2.2 :=
    hmax (t.1, t.2.2, t.2.1) ((mem_Trip ha _).mpr ⟨by rw [← hprod]; ring, hx, hz, hy⟩)
  refine ⟨?_, min_le_max, max_le hxz hyz, hz, ?_, ?_⟩
  · simp only; rw [min_mul_max]; exact hprod
  · intro x y z hxyz hx' hy' hz'
    exact hmax (x, y, z) ((mem_Trip ha _).mpr ⟨hxyz, hx', hy', hz'⟩)
  · simp only
    have : ((min t.1 t.2.1 : ℕ) : ℝ) * (max t.1 t.2.1 : ℕ) = ((t.1 * t.2.1 : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, min_mul_max]
    rw [this]
    by_contra hc
    exact hsp (split_of_le hprod.symm (not_lt.mp hc) hz)

/-! ### Prime structure in the main range -/

lemma real_le_of_sq_le {a N : ℝ} (ha : 0 ≤ a) (hN : 0 ≤ N) (h : a ^ 2 ≤ N ^ 2) : a ≤ N :=
  (pow_le_pow_iff_left₀ ha hN (by norm_num)).mp h

lemma low_structure {N : ℝ} {a x y z : ℕ} (ha : x * y * z = a) (hxy : x ≤ y) (hyz : y ≤ z)
    (hzN : (z : ℝ) ≤ N)
    (hmax : ∀ x' y' z' : ℕ, x' * y' * z' = a → (x' : ℝ) ≤ N → (y' : ℝ) ≤ N → (z' : ℝ) ≤ N →
      z' ≤ z)
    (hsplit : N < (x : ℝ) * y) (hlow : (z : ℝ) ^ 3 ≤ N ^ 2) (hx2 : 2 ≤ x) :
    x.Prime ∧ y.Prime ∧ ∃ b p, p.Prime ∧ z = b * p ∧ b * y ≤ z := by
  have hy2 : 2 ≤ y := le_trans hx2 hxy
  have hz2 : 2 ≤ z := le_trans hy2 hyz
  have hN0 : 0 ≤ N := le_trans (Nat.cast_nonneg _) hzN
  have hxR : (x : ℝ) ≤ z := by exact_mod_cast hxy.trans hyz
  have hyR : (y : ℝ) ≤ z := by exact_mod_cast hyz
  -- moving a small prime of a composite coordinate to z
  have hmove : ∀ w : ℕ, 2 ≤ w → w ≤ z → ¬ w.Prime → ∃ q m, 2 ≤ q ∧ w = q * m ∧ q ^ 2 ≤ w := by
    intro w hw _ hnp
    refine ⟨w.minFac, w / w.minFac, (Nat.minFac_prime (by omega)).two_le,
      (Nat.mul_div_cancel' (Nat.minFac_dvd w)).symm, Nat.minFac_sq_le_self (by omega) hnp⟩
  have hqz : ∀ q w : ℕ, q ^ 2 ≤ w → w ≤ z → ((q * z : ℕ) : ℝ) ≤ N := by
    intro q w hq hw
    apply real_le_of_sq_le (Nat.cast_nonneg _) hN0
    have h1 : ((q : ℝ)) ^ 2 ≤ z := by exact_mod_cast hq.trans hw
    push_cast
    calc ((q : ℝ) * z) ^ 2 = (q : ℝ) ^ 2 * z ^ 2 := by ring
      _ ≤ (z : ℝ) * z ^ 2 := by gcongr
      _ = (z : ℝ) ^ 3 := by ring
      _ ≤ N ^ 2 := hlow
  have hxp : x.Prime := by
    by_contra hnp
    obtain ⟨q, m, hq2, hxq, hqx⟩ := hmove x hx2 (hxy.trans hyz) hnp
    have hm : m ≤ x := by rw [hxq]; exact Nat.le_mul_of_pos_left m (by omega)
    have := hmax m y (q * z) (by rw [← ha, hxq]; ring)
      (le_trans (by exact_mod_cast hm) (hxR.trans hzN)) (hyR.trans hzN)
      (hqz q x hqx (hxy.trans hyz))
    nlinarith
  have hyp : y.Prime := by
    by_contra hnp
    obtain ⟨q, m, hq2, hyq, hqy⟩ := hmove y hy2 hyz hnp
    have hm : m ≤ y := by rw [hyq]; exact Nat.le_mul_of_pos_left m (by omega)
    have := hmax x m (q * z) (by rw [← ha, hyq]; ring)
      (hxR.trans hzN) (le_trans (by exact_mod_cast hm) (hyR.trans hzN)) (hqz q y hqy hyz)
    nlinarith
  -- Fact C
  have hC : ∀ d, d ∣ z → d ^ 2 ≤ z → d * y ≤ z := by
    intro d hd hd2
    by_contra hc
    rw [not_le] at hc
    obtain ⟨e, he⟩ := hd
    have hd0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · subst h; simp at he; omega
      · exact h
    have hyd : ((y * d : ℕ) : ℝ) ≤ N := by
      apply real_le_of_sq_le (Nat.cast_nonneg _) hN0
      have h1 : ((d : ℝ)) ^ 2 ≤ z := by exact_mod_cast hd2
      push_cast
      calc ((y : ℝ) * d) ^ 2 = (y : ℝ) ^ 2 * d ^ 2 := by ring
        _ ≤ (z : ℝ) ^ 2 * z := by gcongr
        _ = (z : ℝ) ^ 3 := by ring
        _ ≤ N ^ 2 := hlow
    have he' : e ≤ z := by rw [he]; exact Nat.le_mul_of_pos_left e hd0
    have := hmax x e (y * d) (by rw [← ha, he]; ring) (hxR.trans hzN)
      (le_trans (by exact_mod_cast he') hzN) hyd
    rw [mul_comm] at this
    omega
  -- Fact A
  have hA4 : z ^ 3 < y ^ 4 := by
    have h1 : N < (y : ℝ) ^ 2 := by
      have : (x : ℝ) * y ≤ (y : ℝ) * y := by gcongr
      nlinarith
    have h2 : N ^ 2 < ((y : ℝ) ^ 2) ^ 2 := by
      have := sq_lt_sq' (by linarith) h1
      exact this
    have : (z : ℝ) ^ 3 < (y : ℝ) ^ 4 := by nlinarith
    exact_mod_cast this
  refine ⟨hxp, hyp, ?_⟩
  by_cases hbig : ∃ p, p.Prime ∧ p ∣ z ∧ z < p ^ 2
  · obtain ⟨p, hp, hpz, hpz2⟩ := hbig
    obtain ⟨b, hb⟩ := hpz
    refine ⟨b, p, hp, by rw [hb, mul_comm], hC b ⟨p, by rw [hb, mul_comm]⟩ ?_⟩
    have hp0 : 0 < p := hp.pos
    have : b ^ 2 * p ^ 2 = z ^ 2 := by rw [hb]; ring
    by_contra hc
    rw [not_le] at hc
    nlinarith
  · push Not at hbig
    exfalso
    classical
    have hne : (z.divisors.filter (fun d => z < d * y)).Nonempty :=
      ⟨z, by simp; constructor <;> nlinarith⟩
    set D := (z.divisors.filter (fun d => z < d * y)).min' hne with hD
    have hDmem := min'_mem _ hne
    rw [← hD, mem_filter, Nat.mem_divisors] at hDmem
    obtain ⟨⟨hDz, -⟩, hDy⟩ := hDmem
    have hDmin : ∀ e, e ∣ z → z < e * y → D ≤ e := fun e he hey =>
      min'_le _ e (by simp [he, hey]; omega)
    have hD2 : 2 ≤ D := by
      by_contra h
      interval_cases D <;> simp at hDy; omega
    set q := D.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hqD : q ∣ D := Nat.minFac_dvd D
    have hqz : q ∣ z := dvd_trans hqD hDz
    have hq2 : q ^ 2 ≤ z := hbig q hq hqz
    have hqy : q * y ≤ z := hC q hqz hq2
    obtain ⟨e, he⟩ := hqD
    have hez : e ∣ z := dvd_trans ⟨q, by rw [he, mul_comm]⟩ hDz
    have hey : e * y ≤ z := by
      by_contra hc
      rw [not_le] at hc
      have := hDmin e hez hc
      have := hq.two_le
      have : e < D := by
        rw [he]
        have he0 : 0 < e := by
          rcases Nat.eq_zero_or_pos e with h0 | h0
          · rw [h0] at he; omega
          · exact h0
        nlinarith
      omega
    have h1 : D * y ^ 2 ≤ z ^ 2 := by
      rw [he]
      calc q * e * y ^ 2 = (q * y) * (e * y) := by ring
        _ ≤ z * z := Nat.mul_le_mul hqy hey
        _ = z ^ 2 := by ring
    have h2 : D ^ 2 ≤ z := by
      by_contra hc
      rw [not_le] at hc
      have h3 : D ^ 2 * y ^ 4 ≤ z ^ 4 := by
        calc D ^ 2 * y ^ 4 = (D * y ^ 2) ^ 2 := by ring
          _ ≤ (z ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
          _ = z ^ 4 := by ring
      have h4 : z * z ^ 3 < D ^ 2 * y ^ 4 :=
        Nat.mul_lt_mul_of_lt_of_lt hc hA4
      nlinarith
    have := hC D hDz h2
    omega


/-! ### Analytic lemmas -/

lemma primes_card_log_le {S : Finset ℕ} {L M : ℕ} (hL : 1 ≤ L)
    (hS : ∀ p ∈ S, p.Prime ∧ L ≤ p ∧ p ≤ M) :
    (S.card : ℝ) * Real.log L ≤ M * Real.log 4 := by
  have h1 : L ^ S.card ≤ ∏ p ∈ S, p :=
    Finset.pow_card_le_prod S id L (fun p hp => (hS p hp).2.1)
  have h2 : ∏ p ∈ S, p ≤ primorial M := by
    unfold primorial
    apply Finset.prod_le_prod_of_subset_of_one_le
    · intro p hp
      rw [mem_filter, mem_range]
      exact ⟨by linarith [(hS p hp).2.2], (hS p hp).1⟩
    · intro p hp _
      exact (mem_filter.mp hp).2.one_lt.le
  have h3 := primorial_le_four_pow M
  have h4 : (L : ℝ) ^ S.card ≤ (4 : ℝ) ^ M := by exact_mod_cast h1.trans (h2.trans h3)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have := Real.log_le_log (pow_pos hL0 _) h4
  rw [Real.log_pow, Real.log_pow] at this
  linarith

lemma geom_sum_le_inv {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (m : ℕ) :
    ∑ i ∈ range m, θ ^ i ≤ 1 / (1 - θ) := by
  rw [geom_sum_eq h1.ne m]
  have : (θ ^ m - 1) / (θ - 1) = (1 - θ ^ m) / (1 - θ) := by
    rw [← neg_div_neg_eq]; ring_nf
  rw [this]
  apply div_le_div_of_nonneg_right _ (by linarith)
  have := pow_nonneg h0 m
  linarith

lemma one_add_le_exp_mul {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (b : ℝ) (_hb : 0 ≤ b) :
    1 + b ≤ (1 / ε) * Real.exp (b * ε) := by
  have h := Real.add_one_le_exp (b * ε)
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hε]
  nlinarith

lemma log_rpow_le {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ^ s ≤ (s / ε) ^ s * x ^ ε := by
  have h1 := Real.log_le_rpow_div (by linarith : 0 ≤ x) (div_pos hε hs)
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hx0 : 0 ≤ x := by linarith
  calc Real.log x ^ s ≤ (x ^ (ε / s) / (ε / s)) ^ s := Real.rpow_le_rpow h0 h1 hs.le
    _ = (s / ε) ^ s * (x ^ (ε / s)) ^ s := by
        rw [div_eq_mul_inv, inv_div, mul_comm, Real.mul_rpow (div_nonneg hs.le hε.le)
          (Real.rpow_nonneg hx0 _)]
    _ = (s / ε) ^ s * x ^ ε := by
        rw [← Real.rpow_mul hx0, div_mul_cancel₀ _ hs.ne']

lemma absorb {θ γ δ : ℝ} (hθ : θ < γ) (hδ : 0 < δ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
      x ^ θ * Real.log x ^ k ≤ C * (x ^ γ / Real.log x ^ δ) := by
  set s : ℝ := k + δ with hs
  have hs0 : 0 < s := by positivity
  refine ⟨(s / (γ - θ)) ^ s, by positivity, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have h1 := log_rpow_le hs0 (sub_pos.mpr hθ) hx1
  have h2 : Real.log x ^ k * Real.log x ^ δ = Real.log x ^ s := by
    rw [hs, Real.rpow_add hl, Real.rpow_natCast]
  have hlδ : 0 < Real.log x ^ δ := Real.rpow_pos_of_pos hl δ
  rw [mul_div_assoc', le_div_iff₀ hlδ, mul_assoc, h2]
  calc x ^ θ * Real.log x ^ s ≤ x ^ θ * ((s / (γ - θ)) ^ s * x ^ (γ - θ)) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hx0.le _)
    _ = (s / (γ - θ)) ^ s * x ^ γ := by
        rw [mul_left_comm, ← Real.rpow_add hx0]; ring_nf


lemma low_sum {ρ : ℝ} (hρ : 4 ≤ ρ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n L : ℕ), 2 ^ L ≤ n →
    ∀ Ks : Finset (ℕ × ℕ × ℕ),
      (∀ q ∈ Ks, q.1 ≤ q.2.1 ∧ q.2.1 ≤ q.2.2 ∧ q.1 + q.2.1 + q.2.2 ≤ L) →
      ∑ q ∈ Ks, (2 : ℝ) ^ ((q.2.2 : ℝ) / 2 + ((q.1 : ℝ) + q.2.1) * (1 / 2 + 1 / ρ)) *
        (1 + ((q.2.2 : ℝ) - q.2.1)) ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + 2 / (3 * ρ)) := by
  set γ : ℝ := 1 / 2 + 2 / (3 * ρ) with hγ
  set θ1 : ℝ := (2 : ℝ) ^ (-γ) with hθ1
  set θ2 : ℝ := (2 : ℝ) ^ (-(1 / (3 * ρ))) with hθ2
  set ε : ℝ := Real.log 2 / (3 * ρ) with hε
  have hρ0 : 0 < ρ := by linarith
  have hγ0 : 0 < γ := by positivity
  have hθ1a : 0 ≤ θ1 := by positivity
  have hθ1b : θ1 < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hθ2a : 0 ≤ θ2 := by positivity
  have hθ2b : θ2 < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (by have : 0 < 1 / (3 * ρ) := by positivity
        linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [hε, div_le_one (by positivity)]
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    linarith
  refine ⟨(1 / ε) * (1 / (1 - θ1)) * (1 / (1 - θ2)) * (1 / (1 - θ2)), ?_, ?_⟩
  · have : 0 < 1 - θ1 := by linarith
    have : 0 < 1 - θ2 := by linarith
    positivity
  intro n L hL Ks hK
  have hnγ : (2 : ℝ) ^ ((L : ℝ) * γ) ≤ (n : ℝ) ^ γ := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    apply Real.rpow_le_rpow (by positivity) _ hγ0.le
    exact_mod_cast hL
  let φ : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun q => (L - (q.1 + q.2.1 + q.2.2), q.2.1 - q.1, q.2.2 - q.2.1)
  let g : ℕ × ℕ × ℕ → ℝ := fun s => θ1 ^ s.1 * θ2 ^ s.2.1 * θ2 ^ s.2.2
  have key : ∀ q ∈ Ks, (2 : ℝ) ^ ((q.2.2 : ℝ) / 2 + ((q.1 : ℝ) + q.2.1) * (1 / 2 + 1 / ρ)) *
      (1 + ((q.2.2 : ℝ) - q.2.1)) ≤ ((n : ℝ) ^ γ / ε) * g (φ q) := by
    rintro ⟨i, j, k⟩ hq
    obtain ⟨hij, hjk, hl⟩ := hK _ hq
    simp only at hij hjk hl ⊢
    simp only [φ, g]
    have cu : ((L - (i + j + k) : ℕ) : ℝ) = L - i - j - k := by
      rw [Nat.cast_sub hl]; push_cast; ring
    have ca : ((j - i : ℕ) : ℝ) = j - i := by rw [Nat.cast_sub hij]
    have cb : ((k - j : ℕ) : ℝ) = k - j := by rw [Nat.cast_sub hjk]
    set b : ℝ := (k : ℝ) - j with hb
    have hb0 : 0 ≤ b := by rw [← cb]; positivity
    have h1 : 1 + b ≤ (1 / ε) * (2 : ℝ) ^ (b / (3 * ρ)) := by
      have := one_add_le_exp_mul hε0 hε1 b hb0
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      convert this using 3
      rw [hε]; ring
    have h2 : (2 : ℝ) ^ ((k : ℝ) / 2 + ((i : ℝ) + j) * (1 / 2 + 1 / ρ)) * (2 : ℝ) ^ (b / (3 * ρ)) =
        (2 : ℝ) ^ ((L : ℝ) * γ) * (θ1 ^ (L - (i + j + k)) * θ2 ^ (j - i) * θ2 ^ (k - j)) := by
      rw [hθ1, hθ2, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
        cu, ca, cb, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
        ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1
      rw [hb, hγ]
      field_simp
      ring
    calc (2 : ℝ) ^ ((k : ℝ) / 2 + ((i : ℝ) + j) * (1 / 2 + 1 / ρ)) * (1 + b)
        ≤ (2 : ℝ) ^ ((k : ℝ) / 2 + ((i : ℝ) + j) * (1 / 2 + 1 / ρ)) *
            ((1 / ε) * (2 : ℝ) ^ (b / (3 * ρ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 / ε) * ((2 : ℝ) ^ ((L : ℝ) * γ) *
            (θ1 ^ (L - (i + j + k)) * θ2 ^ (j - i) * θ2 ^ (k - j))) := by
          rw [← h2]; ring
      _ ≤ (1 / ε) * ((n : ℝ) ^ γ *
            (θ1 ^ (L - (i + j + k)) * θ2 ^ (j - i) * θ2 ^ (k - j))) := by
          gcongr
      _ = ((n : ℝ) ^ γ / ε) * (θ1 ^ (L - (i + j + k)) * θ2 ^ (j - i) * θ2 ^ (k - j)) := by ring
  have hinj : Set.InjOn φ Ks := by
    rintro ⟨i, j, k⟩ hq ⟨i', j', k'⟩ hq' h
    obtain ⟨a1, a2, a3⟩ := hK _ hq
    obtain ⟨b1, b2, b3⟩ := hK _ hq'
    simp only [φ, Prod.mk.injEq] at h a1 a2 a3 b1 b2 b3
    obtain ⟨e1, e2, e3⟩ := h
    have : i = i' ∧ j = j' ∧ k = k' := by omega
    obtain ⟨rfl, rfl, rfl⟩ := this
    rfl
  have hsub : Ks.image φ ⊆ range (L + 1) ×ˢ range (L + 1) ×ˢ range (L + 1) := by
    intro s hs
    rw [mem_image] at hs
    obtain ⟨⟨i, j, k⟩, hq, rfl⟩ := hs
    obtain ⟨a1, a2, a3⟩ := hK _ hq
    simp only at a1 a2 a3
    simp only [φ, mem_product, mem_range]
    omega
  have hg0 : ∀ s, 0 ≤ g s := fun s => by positivity
  calc ∑ q ∈ Ks, (2 : ℝ) ^ ((q.2.2 : ℝ) / 2 + ((q.1 : ℝ) + q.2.1) * (1 / 2 + 1 / ρ)) *
        (1 + ((q.2.2 : ℝ) - q.2.1))
      ≤ ∑ q ∈ Ks, ((n : ℝ) ^ γ / ε) * g (φ q) := sum_le_sum key
    _ = ((n : ℝ) ^ γ / ε) * ∑ s ∈ Ks.image φ, g s := by
        rw [← mul_sum, sum_image hinj]
    _ ≤ ((n : ℝ) ^ γ / ε) * ∑ s ∈ range (L + 1) ×ˢ range (L + 1) ×ˢ range (L + 1), g s := by
        gcongr
    _ = ((n : ℝ) ^ γ / ε) * ((∑ u ∈ range (L + 1), θ1 ^ u) * (∑ a ∈ range (L + 1), θ2 ^ a) *
          (∑ b ∈ range (L + 1), θ2 ^ b)) := by
        congr 1
        rw [sum_product, sum_mul, sum_mul]
        refine sum_congr rfl fun u _ => ?_
        rw [sum_product, mul_assoc, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun b _ => ?_
        simp only [g]; ring
    _ ≤ ((n : ℝ) ^ γ / ε) * ((1 / (1 - θ1)) * (1 / (1 - θ2)) * (1 / (1 - θ2))) := by
        have h1 := geom_sum_le_inv hθ1a hθ1b (L + 1)
        have h2 := geom_sum_le_inv hθ2a hθ2b (L + 1)
        have p1 : 0 ≤ ∑ u ∈ range (L + 1), θ1 ^ u := sum_nonneg fun _ _ => by positivity
        have p2 : 0 ≤ ∑ u ∈ range (L + 1), θ2 ^ u := sum_nonneg fun _ _ => by positivity
        gcongr
    _ = _ := by ring


/-! ### Per-box estimates -/

lemma high_key_real {ρ K : ℝ} {n : ℕ} (hρ : 4 ≤ ρ) (hK : 0 ≤ K) (hn : 1 ≤ n)
    {P Q R i j k : ℕ}
    (hP : P ≤ 2 ^ i) (hQ : Q ≤ 2 ^ j) (hR : R ≤ 2 ^ k) (h1 : 2 ^ (i + j + k) ≤ n)
    (h2 : ((2 : ℝ) ^ (i + j)) ^ 3 ≤ (n : ℝ) ^ ((3 : ℝ) - 2 * (1 / 2 + 1 / (2 * ρ)))) :
    Real.sqrt (R * (K * (2 * P * Q : ℝ) ^ (1 + 2 / ρ))) ≤
      Real.sqrt (K * 2 ^ (1 + 2 / ρ)) * (n : ℝ) ^ ((1 : ℝ) / 2 + 2 / (3 * ρ) - 1 / (3 * ρ ^ 2)) := by
  have hρ0 : 0 < ρ := by linarith
  set e : ℝ := 1 + 2 / ρ with he
  have he0 : 0 < e := by positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set W : ℝ := (2 : ℝ) ^ (i + j) with hW
  set Z : ℝ := (2 : ℝ) ^ k with hZ
  have hW0 : 0 < W := by positivity
  have hZ0 : 0 < Z := by positivity
  have hRZ : (R : ℝ) ≤ Z := by rw [hZ]; exact_mod_cast hR
  have hPQ : (2 * P * Q : ℝ) ≤ 2 * W := by
    have : ((P * Q : ℕ) : ℝ) ≤ ((2 ^ i * 2 ^ j : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul hP hQ
    rw [hW, pow_add]; push_cast at this; linarith
  have hZW : Z * W ≤ n := by
    rw [hZ, hW, ← pow_add]
    have : ((2 ^ (k + (i + j)) : ℕ) : ℝ) ≤ n := by exact_mod_cast (by rw [show k + (i + j) = i + j + k by ring]; exact h1)
    exact_mod_cast this
  have hW2 : W ^ (2 / ρ) ≤ (n : ℝ) ^ (((3 : ℝ) - 2 * (1 / 2 + 1 / (2 * ρ))) * (2 / (3 * ρ))) := by
    have : W ^ (2 / ρ) = (W ^ 3) ^ (2 / (3 * ρ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hW0.le]; congr 1; push_cast; field_simp
    rw [this, Real.rpow_mul hn0.le]
    exact Real.rpow_le_rpow (by positivity) h2 (by positivity)
  have hWe : W ^ e = W * W ^ (2 / ρ) := by
    rw [he, Real.rpow_add hW0, Real.rpow_one]
  have hexp : (1 : ℝ) + ((3 : ℝ) - 2 * (1 / 2 + 1 / (2 * ρ))) * (2 / (3 * ρ)) =
      2 * ((1 : ℝ) / 2 + 2 / (3 * ρ) - 1 / (3 * ρ ^ 2)) := by
    field_simp; ring
  have hmain : (R : ℝ) * (K * (2 * P * Q : ℝ) ^ e) ≤
      (K * 2 ^ e) * ((n : ℝ) ^ ((1 : ℝ) / 2 + 2 / (3 * ρ) - 1 / (3 * ρ ^ 2))) ^ 2 := by
    calc (R : ℝ) * (K * (2 * P * Q : ℝ) ^ e) ≤ Z * (K * (2 * W) ^ e) := by
          gcongr
      _ = (K * 2 ^ e) * ((Z * W) * W ^ (2 / ρ)) := by
          rw [Real.mul_rpow (by norm_num) hW0.le, hWe]; ring
      _ ≤ (K * 2 ^ e) * ((n : ℝ) * (n : ℝ) ^
            (((3 : ℝ) - 2 * (1 / 2 + 1 / (2 * ρ))) * (2 / (3 * ρ)))) := by
          gcongr
      _ = (K * 2 ^ e) * ((n : ℝ) ^ ((1 : ℝ) / 2 + 2 / (3 * ρ) - 1 / (3 * ρ ^ 2))) ^ 2 := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le,
            show ((1 : ℝ) / 2 + 2 / (3 * ρ) - 1 / (3 * ρ ^ 2)) * ((2 : ℕ) : ℝ) =
              1 + ((3 : ℝ) - 2 * (1 / 2 + 1 / (2 * ρ))) * (2 / (3 * ρ)) by push_cast; linarith [hexp],
            Real.rpow_add hn0, Real.rpow_one]
  calc Real.sqrt ((R : ℝ) * (K * (2 * P * Q : ℝ) ^ e)) ≤
        Real.sqrt ((K * 2 ^ e) * ((n : ℝ) ^ ((1 : ℝ) / 2 + 2 / (3 * ρ) - 1 / (3 * ρ ^ 2))) ^ 2) :=
        Real.sqrt_le_sqrt hmain
    _ = _ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

lemma low_key_real {ρ K cP cR lam : ℝ} (hρ : 0 < ρ) (hK : 0 ≤ K) (hcP : 0 ≤ cP)
    (hcR : 0 ≤ cR) (hl : 0 < lam) {P Q R i j k : ℕ} (hjk : j ≤ k)
    (hP : (P : ℝ) ≤ cP * 2 ^ i / lam) (hQ : (Q : ℝ) ≤ cP * 2 ^ j / lam)
    (hR : (R : ℝ) ≤ cR * 2 ^ k * (1 + ((k : ℝ) - j)) / lam) :
    Real.sqrt (R * (K * (2 * P * Q : ℝ) ^ (1 + 2 / ρ))) ≤
      Real.sqrt (K * cR * (2 * cP ^ 2) ^ (1 + 2 / ρ)) * lam ^ (-((3 : ℝ) / 2 + 2 / ρ)) *
        ((2 : ℝ) ^ ((k : ℝ) / 2 + ((i : ℝ) + j) * (1 / 2 + 1 / ρ)) * (1 + ((k : ℝ) - j))) := by
  set e : ℝ := 1 + 2 / ρ with he
  have he0 : 0 < e := by positivity
  set b : ℝ := (k : ℝ) - j with hb
  have hb0 : 0 ≤ b := by rw [hb, sub_nonneg]; exact_mod_cast hjk
  set W : ℝ := (2 : ℝ) ^ (i + j) with hW
  have hW0 : 0 < W := by positivity
  set c := K * cR * (2 * cP ^ 2) ^ e with hc
  have hc0 : 0 ≤ c := by positivity
  have hPQ : (2 * P * Q : ℝ) ≤ (2 * cP ^ 2) * W / lam ^ 2 := by
    calc (2 * P * Q : ℝ) ≤ 2 * (cP * 2 ^ i / lam) * (cP * 2 ^ j / lam) := by
          gcongr
      _ = (2 * cP ^ 2) * W / lam ^ 2 := by rw [hW, pow_add]; field_simp
  have hinner : (R : ℝ) * (K * (2 * P * Q : ℝ) ^ e) ≤
      c * ((2 : ℝ) ^ k * W ^ e) * (1 + b) * (lam⁻¹ * ((lam ^ 2) ^ e)⁻¹) := by
    calc (R : ℝ) * (K * (2 * P * Q : ℝ) ^ e)
        ≤ (cR * 2 ^ k * (1 + b) / lam) * (K * ((2 * cP ^ 2) * W / lam ^ 2) ^ e) := by
          gcongr
      _ = c * ((2 : ℝ) ^ k * W ^ e) * (1 + b) * (lam⁻¹ * ((lam ^ 2) ^ e)⁻¹) := by
          rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hW0.le,
            hc]
          field_simp
  have hsq : (Real.sqrt c * lam ^ (-((3 : ℝ) / 2 + 2 / ρ)) *
      ((2 : ℝ) ^ ((k : ℝ) / 2 + ((i : ℝ) + j) * (1 / 2 + 1 / ρ)) * (1 + b))) ^ 2 =
      c * ((2 : ℝ) ^ k * W ^ e) * (1 + b) ^ 2 * (lam⁻¹ * ((lam ^ 2) ^ e)⁻¹) := by
    have h1 : (Real.sqrt c) ^ 2 = c := Real.sq_sqrt hc0
    have h2 : (lam ^ (-((3 : ℝ) / 2 + 2 / ρ))) ^ 2 = lam⁻¹ * ((lam ^ 2) ^ e)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le, ← Real.rpow_natCast (lam) 2,
        ← Real.rpow_mul hl.le, ← Real.rpow_neg_one, ← Real.rpow_neg (by positivity),
        ← Real.rpow_add hl]
      congr 1; rw [he]; push_cast; ring
    have h3 : ((2 : ℝ) ^ ((k : ℝ) / 2 + ((i : ℝ) + j) * (1 / 2 + 1 / ρ))) ^ 2 =
        (2 : ℝ) ^ k * W ^ e := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), hW, ← Real.rpow_natCast 2 (i + j),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast 2 k, ← Real.rpow_add (by norm_num)]
      congr 1; rw [he]; push_cast; ring
    rw [mul_pow, mul_pow, mul_pow, h1, h2, h3]; ring
  rw [Real.sqrt_le_left (by positivity), hsq]
  calc (R : ℝ) * (K * (2 * P * Q : ℝ) ^ e)
      ≤ c * ((2 : ℝ) ^ k * W ^ e) * (1 + b) * (lam⁻¹ * ((lam ^ 2) ^ e)⁻¹) := hinner
    _ ≤ c * ((2 : ℝ) ^ k * W ^ e) * (1 + b) ^ 2 * (lam⁻¹ * ((lam ^ 2) ^ e)⁻¹) := by
        gcongr
        nlinarith


lemma prime_box_count {lam ρ : ℝ} (hρ : 0 < ρ) (hl : 0 < lam) {Pset : Finset ℕ} {i : ℕ}
    (hprime : ∀ x ∈ Pset, x.Prime ∧ 2 ^ i ≤ x ∧ x < 2 ^ (i + 1))
    (hlog : lam / (2 * ρ) ≤ Real.log ((2 : ℝ) ^ i)) :
    (Pset.card : ℝ) ≤ (4 * ρ * Real.log 4) * 2 ^ i / lam := by
  have h := primes_card_log_le (L := 2 ^ i) (M := 2 ^ (i + 1)) (Nat.one_le_two_pow)
    (fun p hp => ⟨(hprime p hp).1, (hprime p hp).2.1, (hprime p hp).2.2.le⟩)
  push_cast at h
  have hc0 : (0 : ℝ) ≤ Pset.card := Nat.cast_nonneg _
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hl]
  have : (Pset.card : ℝ) * (lam / (2 * ρ)) ≤ 2 ^ (i + 1) * Real.log 4 :=
    le_trans (mul_le_mul_of_nonneg_left hlog hc0) h
  rw [pow_succ] at this
  have e : (Pset.card : ℝ) * (lam / (2 * ρ)) * (2 * ρ) = Pset.card * lam := by
    field_simp
  nlinarith

lemma cofactor_count {lam ρ : ℝ} (hρ : 0 < ρ) (hl : 0 < lam) {Rset : Finset ℕ} {j k : ℕ}
    (hjk : j ≤ k)
    (hR : ∀ z ∈ Rset, 0 < z ∧ z < 2 ^ (k + 1) ∧
      ∃ b p, p.Prime ∧ z = b * p ∧ b * 2 ^ j ≤ z ∧ 2 ^ j ≤ p)
    (hlog : lam / (2 * ρ) ≤ Real.log ((2 : ℝ) ^ j)) :
    (Rset.card : ℝ) ≤ (8 * ρ * Real.log 4) * 2 ^ k * (1 + ((k : ℝ) - j)) / lam := by
  classical
  set B := 2 ^ (k + 1 - j) with hB
  let PS : ℕ → Finset ℕ := fun c => (Icc (2 ^ j) (2 ^ (k + 1) / (c + 1))).filter Nat.Prime
  have hsub : Rset ⊆ (range B).biUnion (fun c => (PS c).image (fun p => (c + 1) * p)) := by
    intro z hz
    obtain ⟨hz0, hzk, b, p, hp, hzb, hbz, hpj⟩ := hR z hz
    have hb0 : 0 < b := by
      rcases Nat.eq_zero_or_pos b with h | h
      · rw [h, zero_mul] at hzb; omega
      · exact h
    rw [mem_biUnion]
    refine ⟨b - 1, ?_, ?_⟩
    · rw [mem_range, hB]
      have h1 : b * 2 ^ j < 2 ^ (k + 1 - j) * 2 ^ j := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]; omega
      have : b < 2 ^ (k + 1 - j) := Nat.lt_of_mul_lt_mul_right h1
      omega
    · rw [mem_image]
      refine ⟨p, ?_, by rw [Nat.sub_add_cancel hb0, hzb]⟩
      simp only [PS, mem_filter, mem_Icc]
      refine ⟨⟨hpj, ?_⟩, hp⟩
      rw [Nat.sub_add_cancel hb0, Nat.le_div_iff_mul_le hb0]
      rw [hzb] at hzk; rw [mul_comm]; exact hzk.le
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hPS : ∀ c, ((PS c).card : ℝ) ≤ (2 ^ (k + 1) / ((c : ℝ) + 1)) * Real.log 4 * (2 * ρ) / lam := by
    intro c
    have h := primes_card_log_le (S := PS c) (L := 2 ^ j) (M := 2 ^ (k + 1) / (c + 1))
      Nat.one_le_two_pow (fun p hp => by
        simp only [PS, mem_filter, mem_Icc] at hp
        exact ⟨hp.2, hp.1.1, hp.1.2⟩)
    have hM : ((2 ^ (k + 1) / (c + 1) : ℕ) : ℝ) ≤ 2 ^ (k + 1) / ((c : ℝ) + 1) := by
      have := Nat.cast_div_le (α := ℝ) (m := 2 ^ (k + 1)) (n := c + 1)
      push_cast at this; exact this
    push_cast at h
    have hc0 : (0 : ℝ) ≤ (PS c).card := Nat.cast_nonneg _
    rw [le_div_iff₀ hl]
    have h2 : ((PS c).card : ℝ) * (lam / (2 * ρ)) ≤ (2 ^ (k + 1) / ((c : ℝ) + 1)) * Real.log 4 :=
      le_trans (mul_le_mul_of_nonneg_left hlog hc0)
        (le_trans h (mul_le_mul_of_nonneg_right hM hl4.le))
    have e : ((PS c).card : ℝ) * (lam / (2 * ρ)) * (2 * ρ) = (PS c).card * lam := by
      field_simp
    nlinarith
  have hharm : ∑ c ∈ range B, (1 : ℝ) / ((c : ℝ) + 1) ≤ 2 * (1 + ((k : ℝ) - j)) := by
    have h := harmonic_le_one_add_log B
    have e : ((harmonic B : ℚ) : ℝ) = ∑ c ∈ range B, (1 : ℝ) / ((c : ℝ) + 1) := by
      simp [harmonic]
    rw [e] at h
    have hlogB : Real.log (B : ℝ) ≤ (k : ℝ) + 1 - j := by
      rw [hB]; push_cast
      rw [Real.log_pow]
      have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
      have hc : (((k + 1 - j : ℕ)) : ℝ) = (k : ℝ) + 1 - j := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hc]
      have : (0 : ℝ) ≤ (k : ℝ) + 1 - j := by
        have : (j : ℝ) ≤ k := by exact_mod_cast hjk
        linarith
      nlinarith
    have : (j : ℝ) ≤ k := by exact_mod_cast hjk
    linarith
  calc (Rset.card : ℝ) ≤ (((range B).biUnion (fun c => (PS c).image (fun p => (c + 1) * p))).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ c ∈ range B, ((PS c).card : ℝ) := by
        have := (card_biUnion_le (s := range B) (t := fun c => (PS c).image (fun p => (c + 1) * p)))
        have h2 : ∑ c ∈ range B, ((PS c).image (fun p => (c + 1) * p)).card ≤
            ∑ c ∈ range B, (PS c).card := sum_le_sum fun c _ => card_image_le
        exact_mod_cast this.trans h2
    _ ≤ ∑ c ∈ range B, (2 ^ (k + 1) / ((c : ℝ) + 1)) * Real.log 4 * (2 * ρ) / lam :=
        sum_le_sum fun c _ => hPS c
    _ = (2 ^ (k + 1) * Real.log 4 * (2 * ρ) / lam) * ∑ c ∈ range B, (1 : ℝ) / ((c : ℝ) + 1) := by
        rw [mul_sum]; apply sum_congr rfl; intro c _; field_simp
    _ ≤ (2 ^ (k + 1) * Real.log 4 * (2 * ρ) / lam) * (2 * (1 + ((k : ℝ) - j))) := by
        gcongr
    _ = (8 * ρ * Real.log 4) * 2 ^ k * (1 + ((k : ℝ) - j)) / lam := by
        rw [pow_succ]; ring


/-! ### Linearization -/

theorem shared_bound {r : ℕ} (hr2 : 2 ≤ r) {K : ℝ} (hK : JanzerProp r K) {A : Finset ℕ}
    (hA : DisjointProductFree r A) (h4 : No4Eq A) (H : Finset (ℕ × ℕ × ℕ))
    (hlab : ∀ t ∈ H, t.1 * t.2.1 * t.2.2 ∈ A)
    (hinj : Set.InjOn (fun t : ℕ × ℕ × ℕ => t.1 * t.2.1 * t.2.2) H)
    (proj : ℕ × ℕ × ℕ → ℕ × (ℕ × ℕ)) (hpinj : Function.Injective proj)
    (hplab : ∀ t, (proj t).1 * ((proj t).2.1 * (proj t).2.2) = t.1 * t.2.1 * t.2.2)
    (S : Finset ℕ) (hS : ∀ t ∈ H, (proj t).1 ∈ S) :
    ((H.filter (fun t => ∃ t' ∈ H, t' ≠ t ∧ (proj t').2 = (proj t).2)).card : ℝ) ≤
      4 * K * (S.card : ℝ) ^ (1 + 2 / (r : ℝ)) := by
  classical
  set D := H.filter (fun t => ∃ t' ∈ H, t' ≠ t ∧ (proj t').2 = (proj t).2) with hD
  set E := D.image proj with hE
  have hEc : E.card = D.card := card_image_of_injective _ hpinj
  have hDH : D ⊆ H := filter_subset _ _
  have hmemE : ∀ e ∈ E, ∃ t ∈ D, proj t = e := fun e he => by
    rw [hE, mem_image] at he; exact he
  have hp := pairing_bound (T := ℕ × ℕ) hr2 hK hA h4 id (fun p => p.1 * p.2) S E
    (fun e he => by obtain ⟨t, ht, rfl⟩ := hmemE e he; exact hS t (hDH ht))
    (fun e he => by
      obtain ⟨t, ht, rfl⟩ := hmemE e he
      simp only [id]; rw [hplab]; exact hlab t (hDH ht))
    (fun e he e' he' h => by
      obtain ⟨t, ht, rfl⟩ := hmemE e he
      obtain ⟨t', ht', rfl⟩ := hmemE e' he'
      simp only [id] at h
      rw [hplab, hplab] at h
      rw [hinj (hDH ht) (hDH ht') h])
  have hfib : 2 * (E.image Prod.snd).card ≤ E.card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := E.image Prod.snd)
      (fun x hx => mem_image_of_mem _ hx), mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro p hp
    rw [mem_image] at hp
    obtain ⟨e, he, rfl⟩ := hp
    obtain ⟨t, ht, rfl⟩ := hmemE e he
    have ht' := (mem_filter.mp ht).2
    obtain ⟨t', ht'H, hne, hpr⟩ := ht'
    have ht'D : t' ∈ D := mem_filter.mpr ⟨ht'H, t, (mem_filter.mp ht).1, hne.symm, hpr.symm⟩
    have : 1 < (E.filter (fun a => a.2 = (proj t).2)).card := by
      rw [one_lt_card]
      refine ⟨proj t, mem_filter.mpr ⟨mem_image_of_mem _ ht, rfl⟩, proj t',
        mem_filter.mpr ⟨mem_image_of_mem _ ht'D, hpr⟩, fun h => hne (hpinj h).symm⟩
    exact this
  have hfibR : 2 * ((E.image Prod.snd).card : ℝ) ≤ E.card := by exact_mod_cast hfib
  rw [hEc] at hp hfibR
  linarith


/-! ### Three-factor integers -/

def Good (N : ℝ) (A : Finset ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  t.1 * t.2.1 * t.2.2 ∈ A ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ (t.2.2 : ℝ) ≤ N ∧
    (∀ x y z : ℕ, x * y * z = t.1 * t.2.1 * t.2.2 → (x : ℝ) ≤ N → (y : ℝ) ≤ N → (z : ℝ) ≤ N →
      z ≤ t.2.2) ∧ N < (t.1 : ℝ) * t.2.1

lemma N_sq {r : ℕ} (hr : 4 ≤ r) {n : ℕ} (hn : 1 ≤ n) {N : ℝ}
    (hN : N = (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (2 * (r : ℝ)))) :
    N ^ 2 = n * (n : ℝ) ^ (1 / (r : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  rw [hN, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
  have : (n : ℝ) * (n : ℝ) ^ (1 / (r : ℝ)) = (n : ℝ) ^ ((1 : ℝ) + 1 / (r : ℝ)) := by
    rw [Real.rpow_add hn0, Real.rpow_one]
  rw [this]
  congr 1; push_cast; field_simp

lemma good_facts {r : ℕ} (hr : 4 ≤ r) {n : ℕ} (hn : 2 ≤ n) {N : ℝ}
    (hN : N = (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (2 * (r : ℝ)))) {A : Finset ℕ}
    (hA : A ⊆ Icc 1 n) {t : ℕ × ℕ × ℕ} (ht : Good N A t) :
    1 ≤ t.1 ∧ t.1 * t.2.1 * t.2.2 ≤ n ∧ (t.2.2 : ℝ) < n / N ∧
      (n : ℝ) ^ (1 / (r : ℝ)) < t.1 := by
  obtain ⟨hlab, hxy, hyz, hzN, -, hsp⟩ := ht
  have hl := mem_Icc.mp (hA hlab)
  have hx0 : 1 ≤ t.1 := by
    rcases Nat.eq_zero_or_pos t.1 with h | h
    · rw [h] at hl; simp at hl
    · exact h
  have hz0 : 1 ≤ t.2.2 := by
    rcases Nat.eq_zero_or_pos t.2.2 with h | h
    · rw [h] at hl; simp at hl
    · exact h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hN0 : 0 < N := by rw [hN]; positivity
  have hlabR : (t.1 : ℝ) * t.2.1 * t.2.2 ≤ n := by exact_mod_cast hl.2
  have hzR : (1 : ℝ) ≤ t.2.2 := by exact_mod_cast hz0
  have hxR : (1 : ℝ) ≤ t.1 := by exact_mod_cast hx0
  have hz : (t.2.2 : ℝ) < n / N := by
    rw [lt_div_iff₀ hN0]
    have : (t.2.2 : ℝ) * N < t.2.2 * ((t.1 : ℝ) * t.2.1) :=
      mul_lt_mul_of_pos_left hsp (by linarith)
    linarith
  refine ⟨hx0, hl.2, hz, ?_⟩
  have hy : (t.2.1 : ℝ) < n / N := lt_of_le_of_lt (by exact_mod_cast hyz) hz
  have h1 : N < (t.1 : ℝ) * (n / N) :=
    lt_trans hsp (mul_lt_mul_of_pos_left hy (by linarith))
  have h2 : N ^ 2 < (t.1 : ℝ) * n := by
    have := mul_lt_mul_of_pos_left h1 hN0
    have e : N * ((t.1 : ℝ) * (n / N)) = (t.1 : ℝ) * n := by field_simp
    rw [e] at this
    nlinarith
  rw [N_sq hr (by omega) hN] at h2
  nlinarith


lemma log_box {x i : ℕ} (hx : 1 ≤ x) (h : Nat.log 2 x = i) : 2 ^ i ≤ x ∧ x < 2 ^ (i + 1) := by
  subst h
  exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) x⟩

lemma box_card {S : Finset ℕ} {i : ℕ} (hS : ∀ x ∈ S, 1 ≤ x ∧ Nat.log 2 x = i) :
    S.card ≤ 2 ^ i := by
  have hsub : S ⊆ Ico (2 ^ i) (2 ^ (i + 1)) := by
    intro x hx
    obtain ⟨h1, h2⟩ := log_box (hS x hx).1 (hS x hx).2
    exact mem_Ico.mpr ⟨h1, h2⟩
  have := card_le_card hsub
  rw [Nat.card_Ico, pow_succ] at this
  omega

lemma key_common {r : ℕ} (hr : 4 ≤ r) {n : ℕ} (hn : 2 ≤ n) {N : ℝ}
    (hN : N = (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (2 * (r : ℝ)))) {A : Finset ℕ} (hA : A ⊆ Icc 1 n)
    {F : Finset (ℕ × ℕ × ℕ)} {i j k : ℕ}
    (hF : ∀ t ∈ F, Good N A t ∧ Nat.log 2 t.1 = i ∧ Nat.log 2 t.2.1 = j ∧ Nat.log 2 t.2.2 = k) :
    (F.image (fun t => t.1)).card ≤ 2 ^ i ∧ (F.image (fun t => t.2.1)).card ≤ 2 ^ j ∧
    (F.image (fun t => t.2.2)).card ≤ 2 ^ k ∧
    ∀ t ∈ F, 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2 ∧ 2 ^ i ≤ t.1 ∧ t.1 < 2 ^ (i + 1) ∧
      2 ^ j ≤ t.2.1 ∧ t.2.1 < 2 ^ (j + 1) ∧ 2 ^ k ≤ t.2.2 ∧ t.2.2 < 2 ^ (k + 1) := by
  have hpos : ∀ t ∈ F, 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2 := by
    intro t ht
    have h1 := (good_facts hr hn hN hA (hF t ht).1).1
    have h2 := (hF t ht).1.2.1
    have h3 := (hF t ht).1.2.2.1
    omega
  refine ⟨box_card ?_, box_card ?_, box_card ?_, ?_⟩
  · intro x hx; rw [mem_image] at hx; obtain ⟨t, ht, rfl⟩ := hx
    exact ⟨(hpos t ht).1, (hF t ht).2.1⟩
  · intro x hx; rw [mem_image] at hx; obtain ⟨t, ht, rfl⟩ := hx
    exact ⟨(hpos t ht).2.1, (hF t ht).2.2.1⟩
  · intro x hx; rw [mem_image] at hx; obtain ⟨t, ht, rfl⟩ := hx
    exact ⟨(hpos t ht).2.2, (hF t ht).2.2.2⟩
  · intro t ht
    obtain ⟨p1, p2, p3⟩ := hpos t ht
    obtain ⟨a1, a2⟩ := log_box p1 (hF t ht).2.1
    obtain ⟨b1, b2⟩ := log_box p2 (hF t ht).2.2.1
    obtain ⟨c1, c2⟩ := log_box p3 (hF t ht).2.2.2
    exact ⟨p1, p2, p3, a1, a2, b1, b2, c1, c2⟩

lemma key_indices {r : ℕ} (hr : 4 ≤ r) {n : ℕ} (hn : 2 ≤ n) {N : ℝ}
    (hN : N = (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (2 * (r : ℝ)))) {A : Finset ℕ} (hA : A ⊆ Icc 1 n)
    {t : ℕ × ℕ × ℕ} (ht : Good N A t) :
    Nat.log 2 t.1 ≤ Nat.log 2 t.2.1 ∧ Nat.log 2 t.2.1 ≤ Nat.log 2 t.2.2 ∧
      Nat.log 2 t.1 + Nat.log 2 t.2.1 + Nat.log 2 t.2.2 ≤ Nat.log 2 n ∧
      2 ^ (Nat.log 2 t.1 + Nat.log 2 t.2.1 + Nat.log 2 t.2.2) ≤ n := by
  obtain ⟨h1, h2, -, -⟩ := good_facts hr hn hN hA ht
  have hxy := ht.2.1
  have hyz := ht.2.2.1
  have hy1 : 1 ≤ t.2.1 := le_trans h1 hxy
  have hz1 : 1 ≤ t.2.2 := le_trans hy1 hyz
  have hp : 2 ^ (Nat.log 2 t.1 + Nat.log 2 t.2.1 + Nat.log 2 t.2.2) ≤ n := by
    rw [pow_add, pow_add]
    calc 2 ^ Nat.log 2 t.1 * 2 ^ Nat.log 2 t.2.1 * 2 ^ Nat.log 2 t.2.2 ≤ t.1 * t.2.1 * t.2.2 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_log_le_self 2 (by omega))
            (Nat.pow_log_le_self 2 (by omega))) (Nat.pow_log_le_self 2 (by omega))
      _ ≤ n := h2
  refine ⟨Nat.log_mono_right hxy, Nat.log_mono_right hyz, ?_, hp⟩
  exact Nat.le_log_of_pow_le (by norm_num) hp

lemma key_high {r : ℕ} (hr : 4 ≤ r) {K : ℝ} (hK0 : 0 ≤ K) {n : ℕ} (hn : 2 ≤ n) {N : ℝ}
    (hN : N = (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (2 * (r : ℝ)))) {A : Finset ℕ} (hA : A ⊆ Icc 1 n)
    (F : Finset (ℕ × ℕ × ℕ)) (i j k : ℕ) (hne : F.Nonempty)
    (hF : ∀ t ∈ F, Good N A t ∧ Nat.log 2 t.1 = i ∧ Nat.log 2 t.2.1 = j ∧
      Nat.log 2 t.2.2 = k ∧ ¬ ((t.2.2 : ℝ) ^ 3 ≤ N ^ 2)) :
    Real.sqrt ((F.image (fun t => t.2.2)).card * (K * (2 * (F.image (fun t => t.1)).card *
        (F.image (fun t => t.2.1)).card : ℝ) ^ (1 + 2 / (r : ℝ)))) ≤
      Real.sqrt (K * 2 ^ (1 + 2 / (r : ℝ))) *
        (n : ℝ) ^ ((1 : ℝ) / 2 + 2 / (3 * (r : ℝ)) - 1 / (3 * (r : ℝ) ^ 2)) := by
  have hρ : (4 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨hP, hQ, hR, hbox⟩ := key_common hr hn hN hA
    (fun t ht => ⟨(hF t ht).1, (hF t ht).2.1, (hF t ht).2.2.1, (hF t ht).2.2.2.1⟩)
  obtain ⟨t0, ht0⟩ := hne
  obtain ⟨-, -, -, a1, -, b1, -, c1, -⟩ := hbox t0 ht0
  have hg := (hF t0 ht0).1
  obtain ⟨-, hlab, -, -⟩ := good_facts hr hn hN hA hg
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  apply high_key_real hρ hK0 (by omega) hP hQ hR
  · calc 2 ^ (i + j + k) = 2 ^ i * 2 ^ j * 2 ^ k := by rw [pow_add, pow_add]
      _ ≤ t0.1 * t0.2.1 * t0.2.2 := Nat.mul_le_mul (Nat.mul_le_mul a1 b1) c1
      _ ≤ n := hlab
  · have hz := (hF t0 ht0).2.2.2.2
    rw [not_le] at hz
    have hxy : (2 : ℝ) ^ (i + j) ≤ (t0.1 : ℝ) * t0.2.1 := by
      rw [pow_add]; exact_mod_cast Nat.mul_le_mul a1 b1
    have hlabR : (t0.1 : ℝ) * t0.2.1 * t0.2.2 ≤ n := by exact_mod_cast hlab
    have hN0 : 0 < N := by rw [hN]; positivity
    have hNsq : N ^ 2 = (n : ℝ) ^ (2 * ((1 : ℝ) / 2 + 1 / (2 * (r : ℝ)))) := by
      rw [hN, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, mul_comm]; norm_num
    have hpow : (n : ℝ) ^ ((3 : ℝ) - 2 * ((1 : ℝ) / 2 + 1 / (2 * (r : ℝ)))) = (n : ℝ) ^ 3 / N ^ 2 := by
      rw [Real.rpow_sub hn0, hNsq]; norm_num
    rw [hpow, le_div_iff₀ (by positivity)]
    have h1 : ((2 : ℝ) ^ (i + j)) ^ 3 ≤ ((t0.1 : ℝ) * t0.2.1) ^ 3 := by gcongr
    have h2 : ((t0.1 : ℝ) * t0.2.1) ^ 3 * (t0.2.2 : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := by
      rw [← mul_pow]; gcongr
    have h3 : 0 ≤ ((t0.1 : ℝ) * t0.2.1) ^ 3 := by positivity
    nlinarith


lemma key_low {r : ℕ} (hr : 4 ≤ r) {K : ℝ} (hK0 : 0 ≤ K) {n : ℕ} (hn4 : 4 ^ r ≤ n) {N : ℝ}
    (hN : N = (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (2 * (r : ℝ)))) {A : Finset ℕ} (hA : A ⊆ Icc 1 n)
    (F : Finset (ℕ × ℕ × ℕ)) (i j k : ℕ) (hne : F.Nonempty)
    (hF : ∀ t ∈ F, Good N A t ∧ Nat.log 2 t.1 = i ∧ Nat.log 2 t.2.1 = j ∧
      Nat.log 2 t.2.2 = k ∧ (t.2.2 : ℝ) ^ 3 ≤ N ^ 2) :
    Real.sqrt ((F.image (fun t => t.2.2)).card * (K * (2 * (F.image (fun t => t.1)).card *
        (F.image (fun t => t.2.1)).card : ℝ) ^ (1 + 2 / (r : ℝ)))) ≤
      Real.sqrt (K * (8 * r * Real.log 4) * (2 * (4 * r * Real.log 4) ^ 2) ^ (1 + 2 / (r : ℝ))) *
        Real.log n ^ (-((3 : ℝ) / 2 + 2 / (r : ℝ))) *
        ((2 : ℝ) ^ ((k : ℝ) / 2 + ((i : ℝ) + j) * (1 / 2 + 1 / (r : ℝ))) * (1 + ((k : ℝ) - j))) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hn : 2 ≤ n := by
    have : 4 ≤ 4 ^ r := Nat.le_self_pow (by omega) 4
    omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlr : 2 * r * Real.log 2 ≤ Real.log n := by
    have : Real.log ((4 : ℝ) ^ r) ≤ Real.log n :=
      Real.log_le_log (by positivity) (by exact_mod_cast hn4)
    rw [Real.log_pow, hl4] at this; linarith
  have hlog_gen : ∀ w m : ℕ, (n : ℝ) ^ (1 / (r : ℝ)) < w → w < 2 ^ (m + 1) →
      Real.log n / (2 * r) ≤ Real.log ((2 : ℝ) ^ m) := by
    intro w m h1 h2
    have hw0 : (0 : ℝ) < w := lt_trans (by positivity) h1
    have e1 : Real.log ((n : ℝ) ^ (1 / (r : ℝ))) < Real.log w := Real.log_lt_log (by positivity) h1
    have e2 : Real.log (w : ℝ) < Real.log ((2 : ℝ) ^ (m + 1)) :=
      Real.log_lt_log hw0 (by exact_mod_cast h2)
    rw [Real.log_rpow hn0] at e1
    rw [Real.log_pow] at e2 ⊢
    push_cast at e2
    have : Real.log n / (2 * r) = 1 / r * Real.log n - Real.log n / (2 * r) := by
      field_simp; ring
    have h3 : Real.log 2 ≤ Real.log n / (2 * r) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    nlinarith
  obtain ⟨-, -, -, hbox⟩ := key_common hr hn hN hA
    (fun t ht => ⟨(hF t ht).1, (hF t ht).2.1, (hF t ht).2.2.1, (hF t ht).2.2.2.1⟩)
  have hstruct : ∀ t ∈ F, t.1.Prime ∧ t.2.1.Prime ∧
      ∃ b p, p.Prime ∧ t.2.2 = b * p ∧ b * t.2.1 ≤ t.2.2 := by
    intro t ht
    obtain ⟨hg, -, -, -, hlow⟩ := hF t ht
    obtain ⟨-, -, -, hx⟩ := good_facts hr hn hN hA hg
    have hx2 : 2 ≤ t.1 := by
      have : (1 : ℝ) < t.1 := lt_of_le_of_lt (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n))
        (by positivity)) hx
      exact_mod_cast this
    exact low_structure rfl hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2.1 hg.2.2.2.2.2 hlow hx2
  obtain ⟨t0, ht0⟩ := hne
  obtain ⟨hg0, -, -, -, -⟩ := hF t0 ht0
  obtain ⟨-, -, -, hx0⟩ := good_facts hr hn hN hA hg0
  obtain ⟨-, -, -, -, a2, -, b2, -, -⟩ := hbox t0 ht0
  have hy0 : (n : ℝ) ^ (1 / (r : ℝ)) < t0.2.1 :=
    lt_of_lt_of_le hx0 (by exact_mod_cast hg0.2.1)
  have hlogi := hlog_gen _ i hx0 a2
  have hlogj := hlog_gen _ j hy0 b2
  have hjk : j ≤ k := by
    rw [← (hF t0 ht0).2.2.1, ← (hF t0 ht0).2.2.2.1]
    exact Nat.log_mono_right hg0.2.2.1
  apply low_key_real hr0 hK0 (by positivity) (by positivity) hl hjk
  · apply prime_box_count hr0 hl _ hlogi
    intro x hx; rw [mem_image] at hx; obtain ⟨t, ht, rfl⟩ := hx
    obtain ⟨-, -, -, a1, a2, -⟩ := hbox t ht
    exact ⟨(hstruct t ht).1, a1, a2⟩
  · apply prime_box_count hr0 hl _ hlogj
    intro x hx; rw [mem_image] at hx; obtain ⟨t, ht, rfl⟩ := hx
    obtain ⟨-, -, -, -, -, b1, b2, -⟩ := hbox t ht
    exact ⟨(hstruct t ht).2.1, b1, b2⟩
  · apply cofactor_count hr0 hl hjk _ hlogj
    intro z hz; rw [mem_image] at hz; obtain ⟨t, ht, rfl⟩ := hz
    obtain ⟨-, -, p3, -, -, b1, -, -, c2⟩ := hbox t ht
    obtain ⟨-, -, b, p, hp, hzb, hby⟩ := hstruct t ht
    refine ⟨p3, c2, b, p, hp, hzb, le_trans (Nat.mul_le_mul_left b b1) hby, ?_⟩
    have hb0 : 0 < b := by
      rcases Nat.eq_zero_or_pos b with h | h
      · rw [h, zero_mul] at hzb; omega
      · exact h
    have : b * t.2.1 ≤ b * p := hzb ▸ hby
    exact le_trans b1 (Nat.le_of_mul_le_mul_left this hb0)


lemma part_split {r : ℕ} {K : ℝ} (hK : JanzerProp r K) {A : Finset ℕ}
    (hA : DisjointProductFree r A) (hA0 : 0 ∉ A) (G : Finset (ℕ × ℕ × ℕ))
    (hlab : ∀ t ∈ G, t.1 * t.2.1 * t.2.2 ∈ A)
    (hinj : Set.InjOn (fun t : ℕ × ℕ × ℕ => t.1 * t.2.1 * t.2.2) G)
    (l1 : ∀ t ∈ G, ∀ t' ∈ G, t.1 = t'.1 → t.2.1 = t'.2.1 → t = t')
    (l2 : ∀ t ∈ G, ∀ t' ∈ G, t.1 = t'.1 → t.2.2 = t'.2.2 → t = t')
    (l3 : ∀ t ∈ G, ∀ t' ∈ G, t.2.1 = t'.2.1 → t.2.2 = t'.2.2 → t = t')
    (κ : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ) :
    (G.card : ℝ) ≤ ∑ q ∈ G.image κ,
      (((G.filter (fun t => κ t = q)).image (fun t => t.2.2)).card +
        Real.sqrt (((G.filter (fun t => κ t = q)).image (fun t => t.2.2)).card *
          (K * (2 * ((G.filter (fun t => κ t = q)).image (fun t => t.1)).card *
            ((G.filter (fun t => κ t = q)).image (fun t => t.2.1)).card : ℝ) ^
              (1 + 2 / (r : ℝ))))) := by
  classical
  rw [card_eq_sum_card_fiberwise (f := κ) (t := G.image κ) (fun x hx => mem_image_of_mem _ hx)]
  push_cast
  apply sum_le_sum
  intro q _
  have hsub : G.filter (fun t => κ t = q) ⊆ G := filter_subset _ _
  exact crossed_bound hK hA hA0 _ (fun t ht => hlab t (hsub ht))
    (hinj.mono (by exact_mod_cast hsub))
    (fun t ht t' ht' => l1 t (hsub ht) t' (hsub ht'))
    (fun t ht t' ht' => l2 t (hsub ht) t' (hsub ht'))
    (fun t ht t' ht' => l3 t (hsub ht) t' (hsub ht'))


lemma keys_card {r : ℕ} (hr : 4 ≤ r) {n : ℕ} (hn : 2 ≤ n) {N : ℝ}
    (hN : N = (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (2 * (r : ℝ)))) {A : Finset ℕ} (hA : A ⊆ Icc 1 n)
    (G : Finset (ℕ × ℕ × ℕ)) (hG : ∀ t ∈ G, Good N A t) :
    ((G.image (fun t => (Nat.log 2 t.1, Nat.log 2 t.2.1, Nat.log 2 t.2.2))).card : ℝ) ≤
      ((Nat.log 2 n : ℝ) + 1) ^ 3 := by
  have hsub : G.image (fun t => (Nat.log 2 t.1, Nat.log 2 t.2.1, Nat.log 2 t.2.2)) ⊆
      range (Nat.log 2 n + 1) ×ˢ range (Nat.log 2 n + 1) ×ˢ range (Nat.log 2 n + 1) := by
    intro q hq
    rw [mem_image] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    obtain ⟨-, -, h, -⟩ := key_indices hr hn hN hA (hG t ht)
    simp only [mem_product, mem_range]
    omega
  have := card_le_card hsub
  simp only [card_product, card_range] at this
  have : ((G.image (fun t => (Nat.log 2 t.1, Nat.log 2 t.2.1, Nat.log 2 t.2.2))).card : ℝ) ≤
      (((Nat.log 2 n + 1) * ((Nat.log 2 n + 1) * (Nat.log 2 n + 1)) : ℕ) : ℝ) := by
    exact_mod_cast this
  push_cast at this
  linarith

open Classical in
theorem H_bound {r : ℕ} (hr : 4 ≤ r) {K : ℝ} (hK0 : 0 ≤ K) (hK : JanzerProp r K) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ n : ℕ, 4 ^ r ≤ n → ∀ N : ℝ,
      N = (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (2 * (r : ℝ))) → ∀ A : Finset ℕ, A ⊆ Icc 1 n →
      DisjointProductFree r A → No4Eq A →
      ((A.filter (fun a => ¬ HasBigPrime N a ∧ ¬ HasSplit N a)).card : ℝ) ≤
        12 * K * ((n : ℝ) / N) ^ (1 + 2 / (r : ℝ)) +
        2 * ((Nat.log 2 n : ℝ) + 1) ^ 3 * ((n : ℝ) / N) +
        C₁ * ((Nat.log 2 n : ℝ) + 1) ^ 3 *
          (n : ℝ) ^ ((1 : ℝ) / 2 + 2 / (3 * (r : ℝ)) - 1 / (3 * (r : ℝ) ^ 2)) +
        C₂ * ((n : ℝ) ^ ((1 : ℝ) / 2 + 2 / (3 * (r : ℝ))) /
          Real.log n ^ ((3 : ℝ) / 2 + 2 / (r : ℝ))) := by
  classical
  have hρ : (4 : ℝ) ≤ r := by exact_mod_cast hr
  have hr2 : 2 ≤ r := by omega
  obtain ⟨Cs, hCs0, hCs⟩ := low_sum hρ
  set e : ℝ := 1 + 2 / (r : ℝ) with he
  set ckey := Real.sqrt (K * (8 * r * Real.log 4) * (2 * (4 * r * Real.log 4) ^ 2) ^ e)
    with hckey
  set ch := Real.sqrt (K * 2 ^ e) with hch
  refine ⟨ch, ckey * Cs, by positivity, by positivity, ?_⟩
  intro n hn4 N hN A hA hDP h4
  have hn : 2 ≤ n := by
    have : 4 ≤ 4 ^ r := Nat.le_self_pow (by omega) 4
    omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hN0 : 0 < N := by rw [hN]; positivity
  have hN1 : 1 ≤ N := by
    rw [hN]; exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by positivity)
  have hnN : (n : ℝ) < N ^ 2 := by
    rw [N_sq hr (by omega) hN]
    have : (1 : ℝ) < (n : ℝ) ^ (1 / (r : ℝ)) :=
      Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < n)) (by positivity)
    nlinarith
  have hA0 : 0 ∉ A := fun h => by have := mem_Icc.mp (hA h); omega
  set AH := A.filter (fun a => ¬ HasBigPrime N a ∧ ¬ HasSplit N a) with hAH
  have hAHp : ∀ a ∈ AH, a ∈ A ∧ 0 < a ∧ a ≤ n ∧ ¬ HasBigPrime N a ∧ ¬ HasSplit N a := by
    intro a ha
    rw [hAH, mem_filter] at ha
    have := mem_Icc.mp (hA ha.1)
    exact ⟨ha.1, by omega, this.2, ha.2.1, ha.2.2⟩
  set H0 := AH.image (tau N) with hH0
  have hspec : ∀ a ∈ AH, Good N A (tau N a) ∧
      (tau N a).1 * (tau N a).2.1 * (tau N a).2.2 = a := by
    intro a ha
    obtain ⟨haA, ha0, han, hb, hs⟩ := hAHp a ha
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := tau_spec hN1 hnN ha0 han hb hs
    exact ⟨⟨by rw [p1]; exact haA, p2, p3, p4, by rw [p1]; exact p5, p6⟩, p1⟩
  have hgood : ∀ t ∈ H0, Good N A t := by
    intro t ht; rw [hH0, mem_image] at ht; obtain ⟨a, ha, rfl⟩ := ht; exact (hspec a ha).1
  have hlab : ∀ t ∈ H0, t.1 * t.2.1 * t.2.2 ∈ A := fun t ht => (hgood t ht).1
  have hinj : Set.InjOn (fun t : ℕ × ℕ × ℕ => t.1 * t.2.1 * t.2.2) H0 := by
    intro t ht t' ht' h
    rw [mem_coe, hH0, mem_image] at ht ht'
    obtain ⟨a, ha, rfl⟩ := ht
    obtain ⟨a', ha', rfl⟩ := ht'
    simp only at h
    rw [(hspec a ha).2, (hspec a' ha').2] at h
    rw [h]
  have hcardH0 : H0.card = AH.card := by
    apply card_image_of_injOn
    intro a ha a' ha' h
    have e1 := (hspec a ha).2
    have e2 := (hspec a' ha').2
    rw [← e1, ← e2, h]
  set S := Icc 1 ⌊(n : ℝ) / N⌋₊ with hS
  have hSmem : ∀ t ∈ H0, t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S := by
    intro t ht
    obtain ⟨g1, -, g3, -⟩ := good_facts hr hn hN hA (hgood t ht)
    have hxy := (hgood t ht).2.1
    have hyz := (hgood t ht).2.2.1
    have hz : t.2.2 ≤ ⌊(n : ℝ) / N⌋₊ := Nat.le_floor g3.le
    simp only [hS, mem_Icc]
    omega
  have hScard : (S.card : ℝ) ≤ (n : ℝ) / N := by
    rw [hS, Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.floor_le (by positivity)
  have hSe : (S.card : ℝ) ^ e ≤ ((n : ℝ) / N) ^ e :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hScard (by positivity)
  obtain ⟨D1, hD1def, hD1⟩ : ∃ D1 : Finset (ℕ × ℕ × ℕ),
      D1 = H0.filter (fun t => ∃ t' ∈ H0, t' ≠ t ∧ (t'.1, t'.2.1) = (t.1, t.2.1)) ∧
      (D1.card : ℝ) ≤ 4 * K * (S.card : ℝ) ^ (1 + 2 / (r : ℝ)) :=
    ⟨_, rfl, shared_bound hr2 hK hDP h4 H0 hlab hinj (fun t => (t.2.2, (t.1, t.2.1)))
      (fun t t' h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2.1 (Prod.ext h.2.2 h.1))
      (fun t => by ring) S (fun t ht => (hSmem t ht).2.2)⟩
  obtain ⟨D2, hD2def, hD2⟩ : ∃ D2 : Finset (ℕ × ℕ × ℕ),
      D2 = H0.filter (fun t => ∃ t' ∈ H0, t' ≠ t ∧ (t'.1, t'.2.2) = (t.1, t.2.2)) ∧
      (D2.card : ℝ) ≤ 4 * K * (S.card : ℝ) ^ (1 + 2 / (r : ℝ)) :=
    ⟨_, rfl, shared_bound hr2 hK hDP h4 H0 hlab hinj (fun t => (t.2.1, (t.1, t.2.2)))
      (fun t t' h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2))
      (fun t => by ring) S (fun t ht => (hSmem t ht).2.1)⟩
  obtain ⟨D3, hD3def, hD3⟩ : ∃ D3 : Finset (ℕ × ℕ × ℕ),
      D3 = H0.filter (fun t => ∃ t' ∈ H0, t' ≠ t ∧ (t'.2.1, t'.2.2) = (t.2.1, t.2.2)) ∧
      (D3.card : ℝ) ≤ 4 * K * (S.card : ℝ) ^ (1 + 2 / (r : ℝ)) :=
    ⟨_, rfl, shared_bound hr2 hK hDP h4 H0 hlab hinj (fun t => (t.1, (t.2.1, t.2.2)))
      (fun t t' h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
      (fun t => by ring) S (fun t ht => (hSmem t ht).1)⟩
  set H3 := H0.filter (fun t => t ∉ D1 ∧ t ∉ D2 ∧ t ∉ D3) with hH3
  have hH3sub : H3 ⊆ H0 := filter_subset _ _
  have hH0le : (H0.card : ℝ) ≤ H3.card + D1.card + D2.card + D3.card := by
    have hsub : H0 ⊆ H3 ∪ D1 ∪ D2 ∪ D3 := by
      intro t ht
      simp only [mem_union, hH3, mem_filter]
      tauto
    have h1 := card_le_card hsub
    have h2 := card_union_le (H3 ∪ D1 ∪ D2) D3
    have h3 := card_union_le (H3 ∪ D1) D2
    have h4' := card_union_le H3 D1
    have : H0.card ≤ H3.card + D1.card + D2.card + D3.card := by omega
    exact_mod_cast this
  have l1 : ∀ t ∈ H3, ∀ t' ∈ H3, t.1 = t'.1 → t.2.1 = t'.2.1 → t = t' := by
    intro t ht t' ht' h1 h2
    by_contra hne
    have ht3 := (mem_filter.mp ht).2.1
    apply ht3
    rw [hD1def, mem_filter]
    exact ⟨hH3sub ht, t', hH3sub ht', fun h => hne h.symm, by rw [h1, h2]⟩
  have l2 : ∀ t ∈ H3, ∀ t' ∈ H3, t.1 = t'.1 → t.2.2 = t'.2.2 → t = t' := by
    intro t ht t' ht' h1 h2
    by_contra hne
    have ht3 := (mem_filter.mp ht).2.2.1
    apply ht3
    rw [hD2def, mem_filter]
    exact ⟨hH3sub ht, t', hH3sub ht', fun h => hne h.symm, by rw [h1, h2]⟩
  have l3 : ∀ t ∈ H3, ∀ t' ∈ H3, t.2.1 = t'.2.1 → t.2.2 = t'.2.2 → t = t' := by
    intro t ht t' ht' h1 h2
    by_contra hne
    have ht3 := (mem_filter.mp ht).2.2.2
    apply ht3
    rw [hD3def, mem_filter]
    exact ⟨hH3sub ht, t', hH3sub ht', fun h => hne h.symm, by rw [h1, h2]⟩
  -- split by the size of the largest factor
  set κ : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun t => (Nat.log 2 t.1, Nat.log 2 t.2.1, Nat.log 2 t.2.2)
    with hκ
  set Hl := H3.filter (fun t => (t.2.2 : ℝ) ^ 3 ≤ N ^ 2) with hHl
  set Hh := H3.filter (fun t => ¬ (t.2.2 : ℝ) ^ 3 ≤ N ^ 2) with hHh
  have hH3c : (H3.card : ℝ) = Hl.card + Hh.card := by
    rw [hHl, hHh]; exact_mod_cast (card_filter_add_card_filter_not _).symm
  set L := Nat.log 2 n with hL
  have hL2 : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  -- generic consequences for a part
  have hpart : ∀ G ⊆ H3, (G.card : ℝ) ≤ ∑ q ∈ G.image κ,
      (((G.filter (fun t => κ t = q)).image (fun t => t.2.2)).card +
        Real.sqrt (((G.filter (fun t => κ t = q)).image (fun t => t.2.2)).card *
          (K * (2 * ((G.filter (fun t => κ t = q)).image (fun t => t.1)).card *
            ((G.filter (fun t => κ t = q)).image (fun t => t.2.1)).card : ℝ) ^
              (1 + 2 / (r : ℝ))))) := by
    intro G hG
    exact part_split hK hDP hA0 G (fun t ht => hlab t (hH3sub (hG ht)))
      (hinj.mono (by exact_mod_cast hG.trans hH3sub))
      (fun t ht t' ht' => l1 t (hG ht) t' (hG ht'))
      (fun t ht t' ht' => l2 t (hG ht) t' (hG ht'))
      (fun t ht t' ht' => l3 t (hG ht) t' (hG ht')) κ
  have hRS : ∀ G ⊆ H3, ∀ q, (((G.filter (fun t => κ t = q)).image (fun t => t.2.2)).card : ℝ) ≤
      S.card := by
    intro G hG q
    apply Nat.cast_le.mpr
    apply card_le_card
    intro z hz
    rw [mem_image] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    exact (hSmem t (hH3sub (hG (mem_filter.mp ht).1))).2.2
  have hkeys : ∀ G ⊆ H3, ((G.image κ).card : ℝ) ≤ ((L : ℝ) + 1) ^ 3 := fun G hG =>
    keys_card hr hn hN hA G (fun t ht => hgood t (hH3sub (hG ht)))
  have hfib : ∀ G ⊆ H3, ∀ q ∈ G.image κ, (G.filter (fun t => κ t = q)).Nonempty ∧
      ∀ t ∈ G.filter (fun t => κ t = q), t ∈ G ∧ Good N A t ∧ Nat.log 2 t.1 = q.1 ∧
        Nat.log 2 t.2.1 = q.2.1 ∧ Nat.log 2 t.2.2 = q.2.2 := by
    intro G hG q hq
    rw [mem_image] at hq
    obtain ⟨t0, ht0, hq0⟩ := hq
    refine ⟨⟨t0, mem_filter.mpr ⟨ht0, hq0⟩⟩, fun t ht => ?_⟩
    obtain ⟨htG, hκt⟩ := mem_filter.mp ht
    rw [← hκt]
    exact ⟨htG, hgood t (hH3sub (hG htG)), rfl, rfl, rfl⟩
  -- the high part
  have hHh_bound : (Hh.card : ℝ) ≤ ((L : ℝ) + 1) ^ 3 * (S.card + ch *
      (n : ℝ) ^ ((1 : ℝ) / 2 + 2 / (3 * (r : ℝ)) - 1 / (3 * (r : ℝ) ^ 2))) := by
    have hG : Hh ⊆ H3 := filter_subset _ _
    refine (hpart Hh hG).trans ?_
    calc _ ≤ ∑ q ∈ Hh.image κ, ((S.card : ℝ) + ch *
          (n : ℝ) ^ ((1 : ℝ) / 2 + 2 / (3 * (r : ℝ)) - 1 / (3 * (r : ℝ) ^ 2))) := by
          apply sum_le_sum
          intro q hq
          obtain ⟨hne, hF⟩ := hfib Hh hG q hq
          apply add_le_add (hRS Hh hG q)
          apply key_high hr hK0 hn hN hA _ q.1 q.2.1 q.2.2 hne
          intro t ht
          obtain ⟨htG, hg, e1, e2, e3⟩ := hF t ht
          exact ⟨hg, e1, e2, e3, (mem_filter.mp htG).2⟩
      _ = ((Hh.image κ).card : ℝ) * ((S.card : ℝ) + ch *
          (n : ℝ) ^ ((1 : ℝ) / 2 + 2 / (3 * (r : ℝ)) - 1 / (3 * (r : ℝ) ^ 2))) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right (hkeys Hh hG)
          exact add_nonneg (Nat.cast_nonneg _)
            (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hn0.le _))
  -- the low part
  have hHl_bound : (Hl.card : ℝ) ≤ ((L : ℝ) + 1) ^ 3 * S.card +
      ckey * Real.log n ^ (-((3 : ℝ) / 2 + 2 / (r : ℝ))) *
        (Cs * (n : ℝ) ^ ((1 : ℝ) / 2 + 2 / (3 * (r : ℝ)))) := by
    have hG : Hl ⊆ H3 := filter_subset _ _
    refine (hpart Hl hG).trans ?_
    rw [sum_add_distrib]
    apply add_le_add
    · calc _ ≤ ∑ q ∈ Hl.image κ, (S.card : ℝ) := sum_le_sum fun q _ => hRS Hl hG q
        _ = ((Hl.image κ).card : ℝ) * S.card := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hkeys Hl hG) (Nat.cast_nonneg _)
    · calc _ ≤ ∑ q ∈ Hl.image κ, ckey * Real.log n ^ (-((3 : ℝ) / 2 + 2 / (r : ℝ))) *
            ((2 : ℝ) ^ ((q.2.2 : ℝ) / 2 + ((q.1 : ℝ) + q.2.1) * (1 / 2 + 1 / (r : ℝ))) *
              (1 + ((q.2.2 : ℝ) - q.2.1))) := by
            apply sum_le_sum
            intro q hq
            obtain ⟨hne, hF⟩ := hfib Hl hG q hq
            apply key_low hr hK0 hn4 hN hA _ q.1 q.2.1 q.2.2 hne
            intro t ht
            obtain ⟨htG, hg, e1, e2, e3⟩ := hF t ht
            exact ⟨hg, e1, e2, e3, (mem_filter.mp htG).2⟩
        _ = ckey * Real.log n ^ (-((3 : ℝ) / 2 + 2 / (r : ℝ))) * ∑ q ∈ Hl.image κ,
            ((2 : ℝ) ^ ((q.2.2 : ℝ) / 2 + ((q.1 : ℝ) + q.2.1) * (1 / 2 + 1 / (r : ℝ))) *
              (1 + ((q.2.2 : ℝ) - q.2.1))) := by rw [mul_sum]
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply hCs n L hL2
            intro q hq
            rw [mem_image] at hq
            obtain ⟨t, ht, rfl⟩ := hq
            obtain ⟨a1, a2, a3, -⟩ := key_indices hr hn hN hA (hgood t (hH3sub (hG ht)))
            exact ⟨a1, a2, a3⟩
  -- assemble
  have hKS : 4 * K * (S.card : ℝ) ^ (1 + 2 / (r : ℝ)) ≤ 4 * K * ((n : ℝ) / N) ^ e := by
    gcongr
  have hneg : Real.log n ^ (-((3 : ℝ) / 2 + 2 / (r : ℝ))) =
      (Real.log n ^ ((3 : ℝ) / 2 + 2 / (r : ℝ)))⁻¹ := Real.rpow_neg hl.le _
  rw [hneg] at hHl_bound
  have hSnn : (S.card : ℝ) ≤ (n : ℝ) / N := hScard
  have hL0 : (0 : ℝ) ≤ ((L : ℝ) + 1) ^ 3 := by positivity
  have hcardAH : (AH.card : ℝ) = H0.card := by exact_mod_cast hcardH0.symm
  rw [hcardAH]
  have e1 : ckey * (Real.log n ^ ((3 : ℝ) / 2 + 2 / (r : ℝ)))⁻¹ *
      (Cs * (n : ℝ) ^ ((1 : ℝ) / 2 + 2 / (3 * (r : ℝ)))) = ckey * Cs *
      ((n : ℝ) ^ ((1 : ℝ) / 2 + 2 / (3 * (r : ℝ))) / Real.log n ^ ((3 : ℝ) / 2 + 2 / (r : ℝ))) := by
    rw [div_eq_mul_inv]; ring
  rw [e1] at hHl_bound
  have h5 : ((L : ℝ) + 1) ^ 3 * (S.card : ℝ) ≤ ((L : ℝ) + 1) ^ 3 * ((n : ℝ) / N) :=
    mul_le_mul_of_nonneg_left hSnn hL0
  linarith [hD1, hD2, hD3, hKS, hH0le, hH3c, hHh_bound, hHl_bound, h5]


/-! ### Integers with a large prime factor -/

open Classical in
theorem L_bound {r : ℕ} (hr : 4 ≤ r) {K : ℝ} (hK0 : 0 ≤ K) (hK : JanzerProp r K) {n : ℕ}
    (hn : 2 ≤ n) {N : ℝ} (hN1 : 1 ≤ N) (hnN : (n : ℝ) < N ^ 2) {A : Finset ℕ}
    (hA : A ⊆ Icc 1 n) (hDP : DisjointProductFree r A) (h4 : No4Eq A) :
    ((A.filter (fun a => HasBigPrime N a)).card : ℝ) ≤
      Nat.primeCounting n + 2 * K * ((n : ℝ) / N) ^ (1 + 2 / (r : ℝ)) := by
  have hr2 : 2 ≤ r := by omega
  have hN0 : 0 < N := by linarith
  set AL := A.filter (fun a => HasBigPrime N a) with hAL
  set E := ((Icc 1 n) ×ˢ (Icc 1 n)).filter (fun e : ℕ × ℕ => e.1 * e.2 ∈ AL ∧ e.2.Prime ∧
    N < e.2) with hE
  have hmemE : ∀ e ∈ E, e.1 * e.2 ∈ AL ∧ e.2.Prime ∧ N < e.2 ∧ 1 ≤ e.1 := by
    intro e he
    rw [hE, mem_filter, mem_product, mem_Icc, mem_Icc] at he
    exact ⟨he.2.1, he.2.2.1, he.2.2.2, he.1.1.1⟩
  have hALA : AL ⊆ A := filter_subset _ _
  have hlabn : ∀ e ∈ E, e.1 * e.2 ≤ n := fun e he =>
    (mem_Icc.mp (hA (hALA (hmemE e he).1))).2
  have hcard : AL.card ≤ E.card := by
    have hsub : AL ⊆ E.image (fun e => e.1 * e.2) := by
      intro a ha
      obtain ⟨p, hp, ⟨m, hm⟩, hNp⟩ := (mem_filter.mp ha).2
      have ha1 := mem_Icc.mp (hA (hALA ha))
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · rw [h, mul_zero] at hm; omega
        · exact h
      rw [mem_image]
      refine ⟨(m, p), ?_, by simp only; rw [hm, mul_comm]⟩
      rw [hE, mem_filter, mem_product, mem_Icc, mem_Icc]
      have hpa : p ≤ a := by rw [hm]; exact Nat.le_mul_of_pos_right p hm1
      have hma : m ≤ a := by rw [hm]; exact Nat.le_mul_of_pos_left m hp.pos
      refine ⟨⟨⟨hm1, by omega⟩, ⟨hp.one_lt.le, by omega⟩⟩, ?_, hp, hNp⟩
      simp only; rw [mul_comm, ← hm]; exact ha
    exact (card_le_card hsub).trans card_image_le
  have hinj : Set.InjOn (fun e : ℕ × ℕ => id e.1 * id e.2) E := by
    intro e he e' he' h
    simp only [id] at h
    obtain ⟨-, hp, hNp, h1⟩ := hmemE e he
    obtain ⟨-, hp', hNp', h1'⟩ := hmemE e' he'
    have hn' := hlabn e he
    by_cases hpp : e.2 = e'.2
    · have : e.1 = e'.1 := by
        rw [hpp] at h; exact Nat.eq_of_mul_eq_mul_right hp'.pos h
      exact Prod.ext this hpp
    · exfalso
      have hdvd : e.2 ∣ e'.1 * e'.2 := ⟨e.1, by rw [← h, mul_comm]⟩
      rcases (Nat.Prime.dvd_mul hp).mp hdvd with hd | hd
      · have hle : e.2 ≤ e'.1 := Nat.le_of_dvd (by omega) hd
        have : (e.2 : ℝ) * e'.2 ≤ e'.1 * e'.2 := by
          exact_mod_cast Nat.mul_le_mul_right _ hle
        have hn'' : ((e'.1 * e'.2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hlabn e' he'
        push_cast at hn''
        nlinarith
      · exact hpp ((Nat.prime_dvd_prime_iff_eq hp hp').mp hd)
  set S := Icc 1 ⌊(n : ℝ) / N⌋₊ with hS
  have hSmem : ∀ e ∈ E, e.1 ∈ S := by
    intro e he
    obtain ⟨-, -, hNp, h1⟩ := hmemE e he
    have hn' : ((e.1 * e.2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hlabn e he
    push_cast at hn'
    have : (e.1 : ℝ) ≤ n / N := by
      rw [le_div_iff₀ hN0]
      have : (e.1 : ℝ) * N ≤ e.1 * e.2 := mul_le_mul_of_nonneg_left hNp.le (Nat.cast_nonneg _)
      linarith
    rw [hS, mem_Icc]
    exact ⟨h1, Nat.le_floor this⟩
  have hpair := pairing_bound (T := ℕ) hr2 hK hDP h4 id id S E hSmem
    (fun e he => hALA (hmemE e he).1) hinj
  have hprimes : (E.image Prod.snd).card ≤ Nat.primeCounting n := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply card_le_card
    intro p hp
    rw [mem_image] at hp
    obtain ⟨e, he, rfl⟩ := hp
    obtain ⟨-, hpr, -, h1⟩ := hmemE e he
    rw [Nat.primesLE, Nat.primesBelow, mem_filter, mem_range]
    have := hlabn e he
    have : e.2 ≤ e.1 * e.2 := Nat.le_mul_of_pos_left _ (by omega)
    exact ⟨by omega, hpr⟩
  have hScard : (S.card : ℝ) ≤ (n : ℝ) / N := by
    rw [hS, Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.floor_le (by positivity)
  have hSe : (S.card : ℝ) ^ (1 + 2 / (r : ℝ)) ≤ ((n : ℝ) / N) ^ (1 + 2 / (r : ℝ)) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hScard (by positivity)
  have h1 : (AL.card : ℝ) ≤ E.card := by exact_mod_cast hcard
  have h2 : ((E.image Prod.snd).card : ℝ) ≤ Nat.primeCounting n := by exact_mod_cast hprimes
  have h3 : 2 * K * (S.card : ℝ) ^ (1 + 2 / (r : ℝ)) ≤
      2 * K * ((n : ℝ) / N) ^ (1 + 2 / (r : ℝ)) := by gcongr
  linarith


/-! ### Integers with two factors below `N` -/

open Classical in
noncomputable def splitPair (N : ℝ) (a : ℕ) : ℕ × ℕ :=
  if h : HasSplit N a then (Classical.choose h, Classical.choose (Classical.choose_spec h))
  else (0, 0)

lemma splitPair_spec {N : ℝ} {a : ℕ} (h : HasSplit N a) :
    a = (splitPair N a).1 * (splitPair N a).2 ∧ (splitPair N a).1 ≤ (splitPair N a).2 ∧
      ((splitPair N a).2 : ℝ) ≤ N := by
  have hs := Classical.choose_spec (Classical.choose_spec h)
  have he : splitPair N a = (Classical.choose h, Classical.choose (Classical.choose_spec h)) := by
    unfold splitPair; split
    · rfl
    · contradiction
  rw [he]; exact hs

lemma nv_term {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (hst : s * t ≤ n) (hss : s * s ≤ n) :
    s ^ ((1 : ℝ) / 2 + 1 / ρ) * t ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (2 * ρ)) := by
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hss
  rw [Real.rpow_add hs, mul_right_comm, ← Real.mul_rpow hs.le ht, Real.rpow_add hn0]
  apply mul_le_mul (Real.rpow_le_rpow (by positivity) hst (by norm_num)) _ (by positivity)
    (by positivity)
  have : s ^ (1 / ρ) = (s * s) ^ (1 / (2 * ρ)) := by
    rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]; congr 1; push_cast; field_simp
  rw [this]
  exact Real.rpow_le_rpow (by positivity) hss (by positivity)

open Classical in
theorem T_bound {r : ℕ} (hr : 4 ≤ r) {K : ℝ} (hK0 : 0 ≤ K) (hK : NVProp r K) {n : ℕ}
    (hn : 2 ≤ n) {N : ℝ} (hN : N = (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (2 * (r : ℝ))))
    {A : Finset ℕ} (hA : A ⊆ Icc 1 n) (hDP : DisjointProductFree r A) :
    ((A.filter (fun a => ¬ HasBigPrime N a ∧ HasSplit N a)).card : ℝ) ≤
      3 * K * N * ((Nat.log 2 n : ℝ) + 1) := by
  have hr2 : 2 ≤ r := by omega
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hN0 : 0 < N := by rw [hN]; positivity
  set AT := A.filter (fun a => ¬ HasBigPrime N a ∧ HasSplit N a) with hAT
  set E := AT.image (splitPair N) with hE
  have hATp : ∀ a ∈ AT, a ∈ A ∧ HasSplit N a := fun a ha =>
    ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2.2⟩
  have hEp : ∀ e ∈ E, ∃ a ∈ AT, e = splitPair N a := by
    intro e he; rw [hE, mem_image] at he; obtain ⟨a, ha, rfl⟩ := he; exact ⟨a, ha, rfl⟩
  have hEprop : ∀ e ∈ E, e.1 * e.2 ∈ A ∧ 1 ≤ e.1 ∧ e.1 ≤ e.2 ∧ (e.2 : ℝ) ≤ N ∧ e.1 * e.2 ≤ n := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := hEp e he
    obtain ⟨haA, hs⟩ := hATp a ha
    obtain ⟨p1, p2, p3⟩ := splitPair_spec hs
    have := mem_Icc.mp (hA haA)
    rw [← p1]
    refine ⟨haA, ?_, p2, p3, this.2⟩
    rcases Nat.eq_zero_or_pos (splitPair N a).1 with h | h
    · rw [h, zero_mul] at p1; omega
    · exact h
  have hcard : AT.card = E.card := by
    rw [hE]; symm
    apply card_image_of_injOn
    intro a ha a' ha' h
    rw [(splitPair_spec (hATp a ha).2).1, (splitPair_spec (hATp a' ha').2).1, h]
  have hinj : Set.InjOn (fun e : ℕ × ℕ => e.1 * e.2) E := by
    intro e he e' he' h
    obtain ⟨a, ha, rfl⟩ := hEp e he
    obtain ⟨a', ha', rfl⟩ := hEp e' he'
    simp only at h
    rw [← (splitPair_spec (hATp a ha).2).1, ← (splitPair_spec (hATp a' ha').2).1] at h
    rw [h]
  rw [show (AT.card : ℝ) = E.card by exact_mod_cast hcard]
  rw [card_eq_sum_card_fiberwise (f := fun e : ℕ × ℕ => Nat.log 2 e.1)
    (t := E.image (fun e : ℕ × ℕ => Nat.log 2 e.1)) (fun x hx => mem_image_of_mem _ hx)]
  push_cast
  have hterm : ∀ j ∈ E.image (fun e : ℕ × ℕ => Nat.log 2 e.1),
      ((E.filter (fun e => Nat.log 2 e.1 = j)).card : ℝ) ≤ 3 * K * N := by
    intro j hj
    rw [mem_image] at hj
    obtain ⟨e0, he0, hj0⟩ := hj
    set Ej := E.filter (fun e => Nat.log 2 e.1 = j) with hEj
    set M := min ⌊N⌋₊ (n / 2 ^ j) with hM
    have hEjE : Ej ⊆ E := filter_subset _ _
    have hbox : ∀ e ∈ Ej, 2 ^ j ≤ e.1 ∧ e.1 < 2 ^ (j + 1) := by
      intro e he
      obtain ⟨he, hlog⟩ := mem_filter.mp he
      exact log_box (hEprop e he).2.1 hlog
    have he0j : e0 ∈ Ej := mem_filter.mpr ⟨he0, hj0⟩
    obtain ⟨-, -, h2, h3, h4⟩ := hEprop e0 he0
    have hb0 := (hbox e0 he0j).1
    have hMN : (M : ℝ) ≤ N := by
      have : M ≤ ⌊N⌋₊ := min_le_left _ _
      exact le_trans (by exact_mod_cast this) (Nat.floor_le hN0.le)
    have hsM : 2 ^ j ≤ M := by
      rw [hM, le_min_iff]
      refine ⟨Nat.le_floor (le_trans (by exact_mod_cast hb0.trans h2) h3), ?_⟩
      rw [Nat.le_div_iff_mul_le (by positivity)]
      calc 2 ^ j * 2 ^ j ≤ e0.1 * e0.2 := Nat.mul_le_mul hb0 (hb0.trans h2)
        _ ≤ n := h4
    have hb := split_bound hr2 hK hDP Ej (fun e he => (hEprop e (hEjE he)).1)
      (hinj.mono (by exact_mod_cast hEjE)) (Ico (2 ^ j) (2 ^ (j + 1))) (Icc 1 M)
      (fun e he => mem_Ico.mpr (hbox e he))
      (fun e he => by
        obtain ⟨-, h1, h2, h3, h4⟩ := hEprop e (hEjE he)
        rw [mem_Icc, hM, le_min_iff]
        refine ⟨by omega, Nat.le_floor h3, ?_⟩
        rw [Nat.le_div_iff_mul_le (by positivity)]
        calc e.2 * 2 ^ j ≤ e.2 * e.1 := Nat.mul_le_mul_left _ (hbox e he).1
          _ = e.1 * e.2 := by ring
          _ ≤ n := h4)
      (by rw [Nat.card_Ico, Nat.card_Icc, pow_succ, Nat.add_sub_cancel]; omega)
    rw [Nat.card_Ico, Nat.card_Icc, pow_succ, Nat.add_sub_cancel,
      show 2 ^ j * 2 - 2 ^ j = 2 ^ j by omega] at hb
    have hsMR : ((2 ^ j : ℕ) : ℝ) ≤ M := by exact_mod_cast hsM
    have hstn : ((2 ^ j : ℕ) : ℝ) * M ≤ n := by
      have : 2 ^ j * M ≤ n := by
        calc 2 ^ j * M ≤ 2 ^ j * (n / 2 ^ j) := Nat.mul_le_mul_left _ (min_le_right _ _)
          _ ≤ n := Nat.mul_div_le n (2 ^ j)
      exact_mod_cast this
    have hs0 : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
    have hterm := nv_term (n := n) hr0 hs0 (Nat.cast_nonneg M) hstn
      (le_trans (mul_le_mul_of_nonneg_left hsMR hs0.le) hstn)
    rw [← hN] at hterm
    calc ((Ej.card : ℕ) : ℝ) ≤ K * (((2 ^ j : ℕ) : ℝ) + M + ((2 ^ j : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + 1 / (r : ℝ)) *
          (M : ℝ) ^ ((1 : ℝ) / 2)) := hb
      _ ≤ K * (N + N + N) := by
          gcongr
          linarith
      _ = 3 * K * N := by ring
  calc ∑ j ∈ E.image (fun e : ℕ × ℕ => Nat.log 2 e.1),
        ((E.filter (fun e => Nat.log 2 e.1 = j)).card : ℝ)
      ≤ ∑ j ∈ E.image (fun e : ℕ × ℕ => Nat.log 2 e.1), 3 * K * N := sum_le_sum hterm
    _ = ((E.image (fun e : ℕ × ℕ => Nat.log 2 e.1)).card : ℝ) * (3 * K * N) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ((Nat.log 2 n : ℝ) + 1) * (3 * K * N) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hsub : E.image (fun e : ℕ × ℕ => Nat.log 2 e.1) ⊆ range (Nat.log 2 n + 1) := by
          intro j hj
          rw [mem_image] at hj
          obtain ⟨e, he, rfl⟩ := hj
          obtain ⟨-, h1, h2, -, h4⟩ := hEprop e he
          rw [mem_range]
          have : e.1 ≤ n := le_trans (Nat.le_mul_of_pos_right _ (by omega)) h4
          have := Nat.log_mono_right (b := 2) this
          omega
        have := card_le_card hsub
        rw [card_range] at this
        exact_mod_cast this
    _ = 3 * K * N * ((Nat.log 2 n : ℝ) + 1) := by ring


/-! ### The main theorem -/

lemma janzer_max {r : ℕ} {K : ℝ} (h : JanzerProp r K) : JanzerProp r (max K 0) := by
  intro V _ _ G _ κ c hp hn
  exact (h V G κ c hp hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

lemma nv_max {r : ℕ} {K : ℝ} (h : NVProp r K) : NVProp r (max K 0) := by
  intro L R _ _ E _ hc hn
  exact (h L R E hc hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

lemma log2_bound {n : ℕ} (hn : 2 ≤ n) :
    (Nat.log 2 n : ℝ) + 1 ≤ (2 / Real.log 2) * Real.log n := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h2 : Real.log ((2 : ℝ) ^ Nat.log 2 n) ≤ Real.log n := by
    push_cast at h1; exact Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have h3 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
  nlinarith

/-- **Main theorem.** For every fixed even `r ≥ 4`, assuming Janzer's rainbow-cycle bound and the
Naor–Verstraëte bound (both stated precisely above), every `A ⊆ {1, …, n}` in which no two disjoint
`r`-element subsets have equal products satisfies
`|A| ≤ π(n) + C n^{1/2 + 2/(3r)} / (log n)^{3/2 + 2/r}` for all `n ≥ 2`. -/
theorem erdos425_even_products (r : ℕ) (hr : Even r) (hr4 : 4 ≤ r)
    (hJ : JanzerRainbowCycleBound r) (hNV : NaorVerstraeteBound r) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n →
      DisjointProductFree r A →
      (A.card : ℝ) ≤ Nat.primeCounting n +
        C * (n : ℝ) ^ ((1 : ℝ) / 2 + 2 / (3 * (r : ℝ))) / Real.log n ^ ((3 : ℝ) / 2 + 2 / (r : ℝ)) := by
  classical
  obtain ⟨KJ, hKJ⟩ := hJ
  obtain ⟨KN, hKN⟩ := hNV
  set K := max KJ 0 with hKdef
  set K' := max KN 0 with hK'def
  have hK : JanzerProp r K := janzer_max hKJ
  have hK' : NVProp r K' := nv_max hKN
  have hK0 : 0 ≤ K := le_max_right _ _
  have hK'0 : 0 ≤ K' := le_max_right _ _
  have hr2 : 2 ≤ r := by omega
  have hρ : (4 : ℝ) ≤ r := by exact_mod_cast hr4
  have hρ0 : (0 : ℝ) < r := by linarith
  obtain ⟨C₁, C₂, hC₁, hC₂, hH⟩ := H_bound hr4 hK0 hK
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / (r : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have hu4 : u ≤ 1 / 4 := by rw [hu]; exact one_div_le_one_div_of_le (by norm_num) hρ
  set γ : ℝ := (1 : ℝ) / 2 + 2 / (3 * (r : ℝ)) with hγ
  set δ : ℝ := (3 : ℝ) / 2 + 2 / (r : ℝ) with hδ
  set α : ℝ := (1 : ℝ) / 2 + 1 / (2 * (r : ℝ)) with hα
  set e : ℝ := 1 + 2 / (r : ℝ) with he
  have hγu : γ = 1 / 2 + 2 / 3 * u := by rw [hγ, hu]; field_simp
  have hαu : α = 1 / 2 + u / 2 := by rw [hα, hu]; field_simp
  have heu : e = 1 + 2 * u := by rw [he, hu]; field_simp
  have hδ0 : 0 < δ := by positivity
  obtain ⟨A1, hA1, hA1b⟩ := absorb (θ := (1 - α) * e) (γ := γ) (δ := δ)
    (by rw [hγu, hαu, heu]; nlinarith) hδ0 0
  obtain ⟨A2, hA2, hA2b⟩ := absorb (θ := α) (γ := γ) (δ := δ)
    (by rw [hγu, hαu]; linarith) hδ0 1
  obtain ⟨A3, hA3, hA3b⟩ := absorb (θ := 1 - α) (γ := γ) (δ := δ)
    (by rw [hγu, hαu]; linarith) hδ0 3
  obtain ⟨A4, hA4, hA4b⟩ := absorb (θ := (1 : ℝ) / 2 + 2 / (3 * (r : ℝ)) - 1 / (3 * (r : ℝ) ^ 2))
    (γ := γ) (δ := δ) (by
      have : 0 < 1 / (3 * (r : ℝ) ^ 2) := by positivity
      rw [hγ]; linarith) hδ0 3
  obtain ⟨A5, hA5, hA5b⟩ := absorb (θ := 0) (γ := γ) (δ := δ)
    (by rw [hγu]; linarith) hδ0 0
  set cL : ℝ := 2 / Real.log 2 with hcL
  have hcL0 : 0 ≤ cL := by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  set Csmall : ℝ := (4 ^ r : ℝ) * Real.log ((4 : ℝ) ^ r) ^ δ with hCsmall
  have hCsmall0 : 0 ≤ Csmall := by
    have : 0 ≤ Real.log ((4 : ℝ) ^ r) := Real.log_nonneg (one_le_pow₀ (by norm_num))
    positivity
  set Cbig : ℝ := 14 * K * A1 + 3 * K' * cL * A2 + 2 * cL ^ 3 * A3 + C₁ * cL ^ 3 * A4 +
    2 * r * A5 + C₂ with hCbig
  have hCbig0 : 0 ≤ Cbig := by positivity
  refine ⟨Cbig + Csmall, fun n hn A hA hDP => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hx2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set G : ℝ := (n : ℝ) ^ γ / Real.log n ^ δ with hG
  have hG0 : 0 ≤ G := by positivity
  rw [mul_div_assoc, ← hG]
  by_cases hbig : 4 ^ r ≤ n
  · obtain ⟨A', hA', h4, hDP', hcard⟩ := exists_no4eq hr hr2 hDP
    have hA'n : A' ⊆ Icc 1 n := hA'.trans hA
    set N : ℝ := (n : ℝ) ^ α with hN
    have hNdef : N = (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (2 * (r : ℝ))) := rfl
    have hN0 : 0 < N := by positivity
    have hN1 : 1 ≤ N := Real.one_le_rpow (by linarith) (by positivity)
    have hnN : (n : ℝ) < N ^ 2 := by
      rw [N_sq hr4 (by omega) hNdef]
      have : (1 : ℝ) < (n : ℝ) ^ (1 / (r : ℝ)) :=
        Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < n)) (by positivity)
      nlinarith
    have hLb := L_bound hr4 hK0 hK hn hN1 hnN hA'n hDP' h4
    have hTb := T_bound hr4 hK'0 hK' hn hNdef hA'n hDP'
    have hHb := hH n hbig N hNdef A' hA'n hDP' h4
    have hsplit : (A'.card : ℝ) = (A'.filter (fun a => HasBigPrime N a)).card +
        (A'.filter (fun a => ¬ HasBigPrime N a ∧ HasSplit N a)).card +
        (A'.filter (fun a => ¬ HasBigPrime N a ∧ ¬ HasSplit N a)).card := by
      have h1 := card_filter_add_card_filter_not (s := A') (fun a => HasBigPrime N a)
      have h2 := card_filter_add_card_filter_not (s := A'.filter (fun a => ¬ HasBigPrime N a))
        (fun a => HasSplit N a)
      rw [filter_filter, filter_filter] at h2
      have : A'.card = (A'.filter (fun a => HasBigPrime N a)).card +
          (A'.filter (fun a => ¬ HasBigPrime N a ∧ HasSplit N a)).card +
          (A'.filter (fun a => ¬ HasBigPrime N a ∧ ¬ HasSplit N a)).card := by omega
      exact_mod_cast this
    -- converting the error terms
    have hnN' : (n : ℝ) / N = (n : ℝ) ^ (1 - α) := by
      rw [hN, Real.rpow_sub hn0, Real.rpow_one]
    have hnNe : ((n : ℝ) / N) ^ (1 + 2 / (r : ℝ)) = (n : ℝ) ^ ((1 - α) * e) := by
      rw [hnN', ← Real.rpow_mul hn0.le]
    have hLlog := log2_bound hn
    have hL0 : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by positivity
    have hL3 : ((Nat.log 2 n : ℝ) + 1) ^ 3 ≤ cL ^ 3 * Real.log n ^ 3 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hL0 hLlog 3
    have t1 : 14 * K * ((n : ℝ) / N) ^ (1 + 2 / (r : ℝ)) ≤ 14 * K * A1 * G := by
      rw [hnNe]
      have := hA1b n hx2
      simp only [pow_zero, mul_one] at this
      rw [mul_assoc (14 * K)]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have t2 : 3 * K' * N * ((Nat.log 2 n : ℝ) + 1) ≤ 3 * K' * cL * A2 * G := by
      have := hA2b n hx2
      simp only [pow_one] at this
      calc 3 * K' * N * ((Nat.log 2 n : ℝ) + 1) ≤ 3 * K' * N * (cL * Real.log n) := by
            gcongr
        _ = 3 * K' * cL * ((n : ℝ) ^ α * Real.log n) := by rw [hN]; ring
        _ ≤ 3 * K' * cL * (A2 * G) := by gcongr
        _ = 3 * K' * cL * A2 * G := by ring
    have t3 : 2 * ((Nat.log 2 n : ℝ) + 1) ^ 3 * ((n : ℝ) / N) ≤ 2 * cL ^ 3 * A3 * G := by
      have := hA3b n hx2
      rw [hnN']
      calc 2 * ((Nat.log 2 n : ℝ) + 1) ^ 3 * (n : ℝ) ^ (1 - α)
          ≤ 2 * (cL ^ 3 * Real.log n ^ 3) * (n : ℝ) ^ (1 - α) := by gcongr
        _ = 2 * cL ^ 3 * ((n : ℝ) ^ (1 - α) * Real.log n ^ 3) := by ring
        _ ≤ 2 * cL ^ 3 * (A3 * G) := by gcongr
        _ = 2 * cL ^ 3 * A3 * G := by ring
    have t4 : C₁ * ((Nat.log 2 n : ℝ) + 1) ^ 3 *
        (n : ℝ) ^ ((1 : ℝ) / 2 + 2 / (3 * (r : ℝ)) - 1 / (3 * (r : ℝ) ^ 2)) ≤ C₁ * cL ^ 3 * A4 * G := by
      have := hA4b n hx2
      calc C₁ * ((Nat.log 2 n : ℝ) + 1) ^ 3 *
            (n : ℝ) ^ ((1 : ℝ) / 2 + 2 / (3 * (r : ℝ)) - 1 / (3 * (r : ℝ) ^ 2))
          ≤ C₁ * (cL ^ 3 * Real.log n ^ 3) *
            (n : ℝ) ^ ((1 : ℝ) / 2 + 2 / (3 * (r : ℝ)) - 1 / (3 * (r : ℝ) ^ 2)) := by gcongr
        _ = C₁ * cL ^ 3 * ((n : ℝ) ^ ((1 : ℝ) / 2 + 2 / (3 * (r : ℝ)) - 1 / (3 * (r : ℝ) ^ 2)) *
            Real.log n ^ 3) := by ring
        _ ≤ C₁ * cL ^ 3 * (A4 * G) := by gcongr
        _ = C₁ * cL ^ 3 * A4 * G := by ring
    have t5 : (2 * r : ℝ) ≤ 2 * r * A5 * G := by
      have := hA5b n hx2
      simp only [Real.rpow_zero, pow_zero, mul_one] at this
      have h2r : (0 : ℝ) ≤ 2 * r := by positivity
      calc (2 * r : ℝ) = 2 * r * 1 := by ring
        _ ≤ 2 * r * (A5 * G) := mul_le_mul_of_nonneg_left this h2r
        _ = 2 * r * A5 * G := by ring
    have hHb' : ((A'.filter (fun a => ¬ HasBigPrime N a ∧ ¬ HasSplit N a)).card : ℝ) ≤
        12 * K * ((n : ℝ) / N) ^ (1 + 2 / (r : ℝ)) +
        2 * ((Nat.log 2 n : ℝ) + 1) ^ 3 * ((n : ℝ) / N) +
        C₁ * ((Nat.log 2 n : ℝ) + 1) ^ 3 *
          (n : ℝ) ^ ((1 : ℝ) / 2 + 2 / (3 * (r : ℝ)) - 1 / (3 * (r : ℝ) ^ 2)) + C₂ * G := hHb
    have hcardR : (A.card : ℝ) ≤ A'.card + 2 * r := by exact_mod_cast hcard
    have hsmall : 0 ≤ Csmall * G := mul_nonneg hCsmall0 hG0
    have hKe : 0 ≤ K * ((n : ℝ) / N) ^ (1 + 2 / (r : ℝ)) := by positivity
    rw [add_mul, hCbig]
    linarith [hLb, hTb, hHb', hsplit, t1, t2, t3, t4, t5, hcardR, hsmall, hKe]
  · -- small `n`
    rw [not_le] at hbig
    have hAn : (A.card : ℝ) ≤ n := by
      have := card_le_card hA
      rw [Nat.card_Icc, Nat.add_sub_cancel] at this
      exact_mod_cast this
    have hπ : (0 : ℝ) ≤ Nat.primeCounting n := Nat.cast_nonneg _
    have hnγ : 1 ≤ (n : ℝ) ^ γ := Real.one_le_rpow (by linarith) (by positivity)
    have hlogle : Real.log n ^ δ ≤ Real.log ((4 : ℝ) ^ r) ^ δ := by
      apply Real.rpow_le_rpow hl.le _ hδ0.le
      exact Real.log_le_log hn0 (by exact_mod_cast hbig.le)
    have hlδ : 0 < Real.log n ^ δ := Real.rpow_pos_of_pos hl δ
    have hsm : (4 ^ r : ℝ) ≤ Csmall * G := by
      have hL4 : 0 ≤ Real.log ((4 : ℝ) ^ r) ^ δ :=
        Real.rpow_nonneg (Real.log_nonneg (one_le_pow₀ (by norm_num))) _
      have h4r : (0 : ℝ) ≤ 4 ^ r := by positivity
      have hkey : Real.log n ^ δ ≤ Real.log ((4 : ℝ) ^ r) ^ δ * (n : ℝ) ^ γ := by
        calc Real.log n ^ δ ≤ Real.log ((4 : ℝ) ^ r) ^ δ := hlogle
          _ = Real.log ((4 : ℝ) ^ r) ^ δ * 1 := by ring
          _ ≤ Real.log ((4 : ℝ) ^ r) ^ δ * (n : ℝ) ^ γ := by gcongr
      have hdiv : 1 ≤ Real.log ((4 : ℝ) ^ r) ^ δ * ((n : ℝ) ^ γ / Real.log n ^ δ) := by
        rw [mul_div_assoc', le_div_iff₀ hlδ, one_mul]; exact hkey
      rw [hCsmall, hG, mul_assoc]
      calc (4 ^ r : ℝ) = 4 ^ r * 1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hdiv h4r
    have hn4 : (n : ℝ) ≤ 4 ^ r := by exact_mod_cast hbig.le
    have hbigG : 0 ≤ Cbig * G := mul_nonneg hCbig0 hG0
    rw [add_mul]
    linarith


end Erdos425EvenProducts

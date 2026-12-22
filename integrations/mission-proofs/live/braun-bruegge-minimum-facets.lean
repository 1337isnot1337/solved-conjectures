import Mathlib
import Definitions.Def_Prove2MeBraunBrueggeMinimum

/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b, the
modules in the import closure of lean/Conjectures/BraunBrueggeMinimum.lean (BraunBrueggeMinimum*
files), curated by OpenAI Codex and Cinna Davis (discovery issue #484). The conjecture is
Conjecture 2(3)-(4) of B. Braun and K. Bruegge, "Facets of Symmetric Edge Polytopes for Graphs
with Few Edges", J. Integer Seq. 26 (2023), Article 23.7.2. Used under the MIT License:

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Changes for Prove2Me: imports removed and each module wrapped in a `section`; no other change to
the source. The namespace `BraunMinBridge` and the final theorem `solution` are new: they identify
the platform's `polytope`, `IsFacet`, `facetCount` and `minimum` with the repository's definitions
and apply `braun_bruegge_minimum_facets`.
-/

-- ===== from lean/Conjectures/BraunBrueggeMinimumAugmenting.lean =====
section
/-! A path between two different uncovered vertices augments an actual
indexed matching. Permuting the right endpoints along the path keeps all
new endpoints disjoint. -/

open Set

namespace BraunBruegge

variable {V M J : Type*}

structure IndexedMatching (G : SimpleGraph V) (M : Type*) where
  endpoints : M ⊕ M ↪ V
  edge : ∀ i : M, G.Adj (endpoints (.inl i)) (endpoints (.inr i))

namespace IndexedMatching

variable {G : SimpleGraph V}

def low (m : IndexedMatching G M) (i : M) : V := m.endpoints (.inl i)

def high (m : IndexedMatching G M) (i : M) : V := m.endpoints (.inr i)

def Unmatched (m : IndexedMatching G M) (u : V) : Prop := u ∉ Set.range m.endpoints

def Arc (m : IndexedMatching G M) (i j : M) : Prop := G.Adj (m.high i) (m.low j)

def IsMaximum [Fintype M] (_m : IndexedMatching G M) : Prop :=
  ∀ (k : ℕ), IndexedMatching G (Fin k) → k ≤ Fintype.card M

def reindex (m : IndexedMatching G M) (e : J ≃ M) : IndexedMatching G J :=
  ⟨(e.sumCongr e).toEmbedding.trans m.endpoints, fun i => m.edge (e i)⟩

theorem low_ne_high (m : IndexedMatching G M) (i j : M) : m.low i ≠ m.high j := by
  intro h
  exact Sum.inl_ne_inr (m.endpoints.injective h)

theorem unmatched_ne_low (m : IndexedMatching G M) {u : V} (hu : m.Unmatched u) (i : M) : u ≠ m.low i :=
  fun h => hu ⟨.inl i, h.symm⟩

theorem unmatched_ne_high (m : IndexedMatching G M) {u : V} (hu : m.Unmatched u) (i : M) : u ≠ m.high i :=
  fun h => hu ⟨.inr i, h.symm⟩

end IndexedMatching

theorem list_simple_path_of_reachable {α : Type*} {r : α → α → Prop} {i j : α}
    (h : Relation.ReflTransGen r i j) :
    ∃ l : List α, l.head? = some i ∧ l.getLast? = some j ∧ l.IsChain r ∧ l.Nodup := by
  classical
  induction h with
  | refl => exact ⟨[i], by simp⟩
  | @tail u v _ he ih =>
    obtain ⟨l, hl, hr, hc, hn⟩ := ih
    by_cases hv : v ∈ l
    · obtain ⟨a, b, rfl, _⟩ := List.eq_append_cons_of_mem hv
      have hp : a ++ [v] <+: a ++ v :: b := ⟨b, by simp [List.append_assoc]⟩
      refine ⟨a ++ [v], ?_, by simp, hc.prefix hp, hp.sublist.nodup hn⟩
      cases a <;> simpa using hl
    · refine ⟨l ++ [v], by simp [hl], by simp, ?_, ?_⟩
      · apply hc.append (by simp)
        intro a ha b hb
        rw [hr] at ha
        simp at ha hb
        subst a
        subst b
        exact he
      · refine List.nodup_append.mpr ⟨hn, by simp, ?_⟩
        intro a ha b hb e
        simp only [List.mem_singleton] at hb
        rw [hb] at e
        exact hv (e ▸ ha)

private def optionEndpoint (f : M → V) (u : V) : Option M → V := fun x => x.elim u f

private theorem optionEndpoint_injective {f : M → V} {u : V} (hf : Function.Injective f)
    (hu : ∀ i, u ≠ f i) : Function.Injective (optionEndpoint f u) := by
  rintro (_ | i) (_ | j) h
  · rfl
  · exact (hu j h).elim
  · exact (hu i h.symm).elim
  · exact congrArg some (hf h)

private theorem augmenting_endpoints_injective {G : SimpleGraph V} (m : IndexedMatching G M)
    {u v : V} (hu : m.Unmatched u) (hv : m.Unmatched v) (hne : u ≠ v) (c : Equiv.Perm (Option M)) :
    Function.Injective (Sum.elim (optionEndpoint m.high u) (optionEndpoint m.low v ∘ c)) := by
  have hhigh : Function.Injective m.high := fun i j h => Sum.inr.inj (m.endpoints.injective h)
  have hlow : Function.Injective m.low := fun i j h => Sum.inl.inj (m.endpoints.injective h)
  have distinct (i j : Option M) : optionEndpoint m.high u i ≠ optionEndpoint m.low v j := by
    cases i with
    | none => cases j with
      | none => exact hne
      | some j => exact m.unmatched_ne_low hu j
    | some i => cases j with
      | none => exact (m.unmatched_ne_high hv i).symm
      | some j => exact (m.low_ne_high j i).symm
  rintro (i | i) (j | j) e
  · exact congrArg Sum.inl (optionEndpoint_injective hhigh (m.unmatched_ne_high hu) e)
  · exact (distinct i (c j) e).elim
  · exact (distinct j (c i) e.symm).elim
  · exact congrArg Sum.inr (c.injective (optionEndpoint_injective hlow (m.unmatched_ne_low hv) e))

private theorem cycle_nodup {α : Type*} {l : List α} (hn : l.Nodup) : (none :: l.map some).Nodup :=
  List.nodup_cons.mpr ⟨by simp, hn.map (fun _ _ e => Option.some.inj e)⟩

private theorem cycle_head {α : Type*} [DecidableEq α] {l : List α} {i : α}
    (hl : l.head? = some i) (hn : l.Nodup) :
    (none :: l.map some).formPerm none = some i := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hl
  exact List.formPerm_apply_head _ _ _ (cycle_nodup hn)

private theorem augmenting_arc {G : SimpleGraph V} [DecidableEq M] (m : IndexedMatching G M)
    {i j : M} {l : List M} (hl : l.head? = some i) (hr : l.getLast? = some j)
    (hchain : l.IsChain m.Arc) (hn : l.Nodup) {u v : V}
    (hstart : G.Adj u (m.low i)) (hfinish : G.Adj (m.high j) v) :
    ∀ k : Option M, G.Adj (optionEndpoint m.high u k)
      (optionEndpoint m.low v ((none :: l.map some).formPerm k)) := by
  intro k
  cases k with
  | none =>
    rw [cycle_head hl hn]
    exact hstart
  | some x =>
    by_cases hx : x ∈ l
    · obtain ⟨n, hlt, rfl⟩ := List.mem_iff_getElem.mp hx
      let t := none :: l.map some
      have ht : t.Nodup := cycle_nodup hn
      have htn : n + 1 < t.length := by simpa [t] using hlt
      have htidx : t[n + 1] = some l[n] := by simp [t]
      have hcycle := List.formPerm_apply_getElem t ht (n + 1) htn
      rw [htidx] at hcycle
      change G.Adj (m.high l[n]) (optionEndpoint m.low v (t.formPerm (some l[n])))
      rw [hcycle]
      by_cases hnext : n + 1 < l.length
      · have hmod : (n + 1 + 1) % t.length = n + 1 + 1 := Nat.mod_eq_of_lt (by simpa [t] using hnext)
        have hidx : t[(n + 1 + 1) % t.length]'(Nat.mod_lt _ (by omega)) = some l[n + 1] := by
          simp only [hmod]
          simp [t]
        rw [hidx]
        exact (List.isChain_iff_getElem.mp hchain) n hnext
      · have hen : n + 1 = l.length := by omega
        have hmod : (n + 1 + 1) % t.length = 0 := by simp [t, hen]
        have hidx : t[(n + 1 + 1) % t.length]'(Nat.mod_lt _ (by omega)) = none := by
          simp only [hmod]
          rfl
        rw [hidx]
        have hlne : l ≠ [] := by intro e; simp [e] at hl
        have hj : l[n] = j := by
          rw [List.getLast?_eq_some_getLast hlne, List.getLast_eq_getElem] at hr
          have he : l.length - 1 = n := by omega
          simpa only [he, Option.some.injEq] using hr
        rw [hj]
        exact hfinish
    · have hnot : some x ∉ none :: l.map some := by simpa using hx
      rw [List.formPerm_apply_of_notMem hnot]
      exact (m.edge x).symm

theorem no_alternating_path_between_unmatched {G : SimpleGraph V} [Fintype M]
    (m : IndexedMatching G M) (hm : m.IsMaximum) {u v : V} (hu : m.Unmatched u) (hv : m.Unmatched v)
    (hne : u ≠ v) {i j : M} (hi : G.Adj u (m.low i)) (hj : G.Adj (m.high j) v) :
    ¬Relation.ReflTransGen m.Arc i j := by
  classical
  intro h
  obtain ⟨l, hl, hr, hc, hn⟩ := list_simple_path_of_reachable h
  let c := (none :: l.map some).formPerm
  let e : Option M ⊕ Option M ↪ V := ⟨Sum.elim (optionEndpoint m.high u) (optionEndpoint m.low v ∘ c),
    augmenting_endpoints_injective m hu hv hne c⟩
  let m' : IndexedMatching G (Option M) := ⟨e, augmenting_arc m hl hr hc hn hi hj⟩
  have hcard := hm _ (m'.reindex (Fintype.equivFin (Option M)).symm)
  simp at hcard

theorem unmatched_independent {G : SimpleGraph V} [Fintype M] (m : IndexedMatching G M)
    (hm : m.IsMaximum) {u v : V} (hu : m.Unmatched u) (hv : m.Unmatched v) : ¬G.Adj u v := by
  classical
  intro he
  let e : Option M ⊕ Option M ↪ V := ⟨Sum.elim (optionEndpoint m.high u)
    (optionEndpoint m.low v ∘ (1 : Equiv.Perm (Option M))),
    augmenting_endpoints_injective m hu hv he.ne 1⟩
  let m' : IndexedMatching G (Option M) := ⟨e, fun i => by
    cases i with
    | none => exact he
    | some i => exact (m.edge i).symm⟩
  have hcard := hm _ (m'.reindex (Fintype.equivFin (Option M)).symm)
  simp at hcard

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeMinimumMatchingModel.lean =====
section
/-! Matching endpoints and uncovered vertices partition the vertex type. -/

open Set

namespace BraunBruegge

variable {V M : Type*} {G : SimpleGraph V}

namespace IndexedMatching

abbrev Uncovered (m : IndexedMatching G M) := {v : V // m.Unmatched v}

noncomputable def endpointsEquiv (m : IndexedMatching G M) : (M ⊕ M) ⊕ m.Uncovered ≃ V := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective m.endpoints m.endpoints.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (fun v => v ∈ Set.range m.endpoints))

@[simp] theorem endpointsEquiv_inl (m : IndexedMatching G M) (i : M ⊕ M) :
    m.endpointsEquiv (.inl i) = m.endpoints i := rfl

@[simp] theorem endpointsEquiv_inr (m : IndexedMatching G M) (v : m.Uncovered) :
    m.endpointsEquiv (.inr v) = v.val := rfl

noncomputable def label (m : IndexedMatching G M) (t : M → ℝ) (u : m.Uncovered → ℝ) : V → ℝ :=
  Sum.elim (Sum.elim t (fun i => t i + 1)) u ∘ m.endpointsEquiv.symm

@[simp] theorem label_low (m : IndexedMatching G M) (t : M → ℝ) (u : m.Uncovered → ℝ) (i : M) :
    m.label t u (m.low i) = t i := by
  rw [low, ← m.endpointsEquiv_inl (.inl i)]
  simp only [label, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]

@[simp] theorem label_high (m : IndexedMatching G M) (t : M → ℝ) (u : m.Uncovered → ℝ) (i : M) :
    m.label t u (m.high i) = t i + 1 := by
  rw [high, ← m.endpointsEquiv_inl (.inr i)]
  simp only [label, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]

@[simp] theorem label_uncovered (m : IndexedMatching G M) (t : M → ℝ) (u : m.Uncovered → ℝ)
    (v : m.Uncovered) : m.label t u v.val = u v := by
  rw [← m.endpointsEquiv_inr v]
  simp only [label, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]

theorem card_eq [Fintype V] [Fintype M] (m : IndexedMatching G M) :
    Fintype.card V = 2 * Fintype.card M + Nat.card m.Uncovered := by
  have h := Nat.card_congr m.endpointsEquiv
  have hv : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  have hm : Nat.card M = Fintype.card M := Nat.card_eq_fintype_card
  simp only [Nat.card_sum, hv, hm] at h
  omega

theorem exists_matched_neighbor [Fintype M] [Nontrivial V] (m : IndexedMatching G M)
    (hm : m.IsMaximum) (hG : G.Connected) (u : m.Uncovered) :
    ∃ v : M ⊕ M, G.Adj u.val (m.endpoints v) := by
  obtain ⟨v, he⟩ := hG.preconnected.exists_adj_of_nontrivial u.val
  have hv : v ∈ Set.range m.endpoints := by
    by_contra! hn
    exact unmatched_independent m hm u.property hn he
  obtain ⟨i, rfl⟩ := hv
  exact ⟨i, he⟩

end IndexedMatching

theorem exists_maximum_matching [Fintype V] (G : SimpleGraph V) :
    ∃ (m : ℕ) (M : IndexedMatching G (Fin m)), M.IsMaximum := by
  classical
  let P (n : ℕ) := Nonempty (IndexedMatching G (Fin n))
  have h0 : P 0 := ⟨⟨⟨fun i => isEmptyElim i, fun i _ _ => isEmptyElim i⟩, fun i => i.elim0⟩⟩
  let m := Nat.findGreatest P (Fintype.card V)
  have hm : P m := Nat.findGreatest_spec (Nat.zero_le _) h0
  obtain ⟨M⟩ := hm
  refine ⟨m, M, ?_⟩
  intro k K
  have hcard := Fintype.card_le_of_injective K.endpoints K.endpoints.injective
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard ⊢
  exact Nat.le_findGreatest (by omega) ⟨K⟩

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeMinimumPolar.lean =====
section
/-! The normalized polar of a symmetric edge polytope and its extreme
point criterion. Tight edges determine the label on each connected
component up to a constant. -/

open Finset Set

namespace BraunBruegge

variable {V : Type*}

def polar (G : SimpleGraph V) (root : V) : Set (V → ℝ) :=
  {f | f root = 0 ∧ ∀ ⦃u v⦄, G.Adj u v → |f u - f v| ≤ 1}

def tightGraph (G : SimpleGraph V) (f : V → ℝ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ |f u - f v| = 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [abs_sub_comm]; exact h.2⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

theorem eq_of_reachable {G : SimpleGraph V} {A : Type*} (f : V → A)
    (h : ∀ ⦃u v⦄, G.Adj u v → f u = f v) {u v : V} (hr : G.Reachable u v) : f u = f v := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => rfl
  | cons e _ ih => exact (h e).trans ih

theorem endpoint_eq_of_tight {a b x y z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : a + b = 1)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : a * x + b * y = z) (he : |z| = 1) : x = z := by
  have upper (a b x y : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hs : a + b = 1)
      (hx : x ≤ 1) (hy : y ≤ 1) (he : a * x + b * y = 1) : x = 1 := by
    apply le_antisymm hx
    by_contra! hh
    have h1 := mul_lt_mul_of_pos_left hh ha
    have h2 := mul_le_mul_of_nonneg_left hy hb
    linarith
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  by_cases h : 0 ≤ z
  · rw [abs_of_nonneg h] at he
    exact (upper a b x y ha hb.le hs hx'.2 hy'.2 (hz.trans he)).trans he.symm
  · rw [abs_of_neg (lt_of_not_ge h)] at he
    have e := upper a b (-x) (-y) ha hb.le hs (by linarith [hx'.1]) (by linarith [hy'.1]) (by linarith)
    linarith

private theorem extreme_of_tight_connected {G : SimpleGraph V} {root : V} {f : V → ℝ}
    (hf : f ∈ polar G root) (hc : (tightGraph G f).Connected) :
    f ∈ (polar G root).extremePoints ℝ := by
  apply mem_extremePoints_iff_left.mpr
  refine ⟨hf, ?_⟩
  intro x hx y hy hseg
  obtain ⟨a, b, ha, hb, hab, hz⟩ := hseg
  have hdiff {u v : V} (h : (tightGraph G f).Adj u v) : x u - f u = x v - f v := by
    have hu := congrFun hz u
    have hv := congrFun hz v
    change a * x u + b * y u = f u at hu
    change a * x v + b * y v = f v at hv
    have e := endpoint_eq_of_tight ha hb hab (hx.2 h.1) (hy.2 h.1)
      (by linear_combination hu - hv) h.2
    linarith
  funext v
  have hr := eq_of_reachable (G := tightGraph G f) (fun u => x u - f u)
    (fun _ _ h => hdiff h) (hc root v)
  change x root - f root = x v - f v at hr
  rw [hx.1, hf.1] at hr
  linarith

private theorem tight_connected_of_extreme [Fintype V] {G : SimpleGraph V} {root : V}
    {f : V → ℝ} (hf : f ∈ (polar G root).extremePoints ℝ) : (tightGraph G f).Connected := by
  classical
  let : Nonempty V := ⟨root⟩
  rw [mem_extremePoints_iff_left] at hf
  let H := tightGraph G f
  by_contra hnot
  have hv : ∃ v, ¬H.Reachable root v := by
    by_contra! h
    have hconnected : H.Connected := { preconnected := fun u w => (h u).symm.trans (h w) }
    exact hnot hconnected
  obtain ⟨v, hv⟩ := hv
  let shift (u : V) : ℝ := if H.Reachable root u then 0 else 1
  have shift_root : shift root = 0 := by simp [shift]
  have shift_v : shift v = 1 := by simp [shift, hv]
  have shift_tight {u w : V} (h : H.Adj u w) : shift u = shift w := by
    have he : H.Reachable root u ↔ H.Reachable root w :=
      ⟨fun hu => hu.trans h.reachable, fun hw => hw.trans h.symm.reachable⟩
    simp only [shift, he]
  let slack (p : V × V) : ℝ := if |f p.1 - f p.2| < 1 then 1 - |f p.1 - f p.2| else 1
  have hslack (p : V × V) : 0 < slack p := by
    dsimp [slack]
    split_ifs <;> linarith
  let gaps := Finset.univ.image slack
  have hgaps : gaps.Nonempty := ⟨slack (root, root), mem_image_of_mem _ (mem_univ _)⟩
  let ε := gaps.min' hgaps
  have hε : 0 < ε := by
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (min'_mem gaps hgaps)
    rw [← show slack p = ε from hp]
    exact hslack p
  let perturbed (t : ℝ) (u : V) := f u + t * shift u
  have valid (t : ℝ) (ht : |t| ≤ ε) : perturbed t ∈ polar G root := by
    refine ⟨by simp [perturbed, shift_root, hf.1.1], ?_⟩
    intro u w he
    have hbound := hf.1.2 he
    by_cases htight : |f u - f w| = 1
    · have hshift := shift_tight (show H.Adj u w from ⟨he, htight⟩)
      have habs : perturbed t u - perturbed t w = f u - f w := by
        simp only [perturbed, hshift]
        ring
      rwa [habs]
    · have hs : |f u - f w| < 1 := lt_of_le_of_ne hbound htight
      have hmin : ε ≤ 1 - |f u - f w| := by
        have hle := min'_le gaps (slack (u, w)) (mem_image_of_mem _ (mem_univ _))
        simpa only [ε, slack, hs, ite_true] using hle
      have hshift : |shift u - shift w| ≤ 1 := by
        unfold shift
        split_ifs <;> norm_num
      calc
        |perturbed t u - perturbed t w| = |(f u - f w) + t * (shift u - shift w)| := by
          congr 1
          unfold perturbed
          ring
        _ ≤ |f u - f w| + |t| * |shift u - shift w| := by
          rw [← abs_mul]
          exact abs_add_le _ _
        _ ≤ 1 := by
          have hmul := mul_le_mul_of_nonneg_left hshift (abs_nonneg t)
          linarith
  have hp := valid ε (by simp [abs_of_pos hε])
  have hm := valid (-ε) (by simp [abs_of_pos hε])
  have hseg : f ∈ openSegment ℝ (perturbed ε) (perturbed (-ε)) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext u
    change 1 / 2 * perturbed ε u + 1 / 2 * perturbed (-ε) u = f u
    unfold perturbed
    ring
  have he := congrFun (hf.2 _ hp _ hm hseg) v
  simp only [perturbed, shift_v, mul_one] at he
  linarith

/-- A normalized feasible potential is an extreme point exactly when its
tight edges form a connected spanning graph. -/
theorem mem_extreme_polar_iff [Fintype V] {G : SimpleGraph V} {root : V} {f : V → ℝ} :
    f ∈ (polar G root).extremePoints ℝ ↔ f ∈ polar G root ∧ (tightGraph G f).Connected :=
  ⟨fun hf => ⟨hf.1, tight_connected_of_extreme hf⟩,
    fun ⟨hf, hc⟩ => extreme_of_tight_connected hf hc⟩

theorem int_difference_of_tight_reachable {G : SimpleGraph V} {f : V → ℝ} {u v : V}
    (h : (tightGraph G f).Reachable u v) : ∃ z : ℤ, f u - f v = z := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ⟨0, by simp⟩
  | @cons u w v he _ ih =>
    obtain ⟨z, hz⟩ := ih
    have ha : |f u - f w| = 1 := he.2
    by_cases hnonneg : 0 ≤ f u - f w
    · rw [abs_of_nonneg hnonneg] at ha
      refine ⟨1 + z, ?_⟩
      push_cast
      linarith
    · rw [abs_of_neg (lt_of_not_ge hnonneg)] at ha
      refine ⟨-1 + z, ?_⟩
      push_cast
      linarith

theorem int_label_of_mem_extreme_polar [Fintype V] {G : SimpleGraph V} {root : V}
    {f : V → ℝ} (hf : f ∈ (polar G root).extremePoints ℝ) (v : V) : ∃ z : ℤ, f v = z := by
  obtain ⟨hmem, hconn⟩ := mem_extreme_polar_iff.mp hf
  obtain ⟨z, hz⟩ := int_difference_of_tight_reachable (hconn v root)
  exact ⟨z, by simpa [hmem.1] using hz⟩

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeMinimumCompact.lean =====
section
/-! A connected graph gives a compact normalized polar with finitely many
vertices. The bounds come from walk lengths and the integer labels. -/

open Finset Set

namespace BraunBruegge

variable {V : Type*} {G : SimpleGraph V} {root : V}

private theorem abs_difference_le_walk_length {f : V → ℝ} (hf : f ∈ polar G root)
    {u v : V} (p : G.Walk u v) : |f u - f v| ≤ (p.length : ℝ) := by
  induction p with
  | nil => simp
  | @cons u w v h p ih =>
    have he := hf.2 h
    calc
      |f u - f v| = |(f u - f w) + (f w - f v)| := by congr 1; ring
      _ ≤ |f u - f w| + |f w - f v| := abs_add_le _ _
      _ ≤ ((p.cons h).length : ℝ) := by simp [SimpleGraph.Walk.length_cons]; linarith

theorem polar_isClosed (G : SimpleGraph V) (root : V) : IsClosed (polar G root) := by
  have he : polar G root = {f | f root = 0} ∩ ⋂ u, ⋂ v, ⋂ (_ : G.Adj u v),
      {f | |f u - f v| ≤ (1 : ℝ)} := by
    ext f
    simp [polar]
  rw [he]
  apply (isClosed_eq (continuous_apply root) continuous_const).inter
  apply isClosed_iInter fun u => isClosed_iInter fun v => isClosed_iInter fun _ => ?_
  exact isClosed_le ((continuous_apply u).sub (continuous_apply v)).abs continuous_const

private theorem polar_uniform_bound [Fintype V] (hG : G.Connected) (root : V) :
    ∃ N : ℕ, ∀ f ∈ polar G root, ∀ v, |f v| ≤ (N : ℝ) := by
  classical
  let p (v : V) := (hG root v).some
  refine ⟨∑ v, (p v).length, ?_⟩
  intro f hf v
  have h := abs_difference_le_walk_length hf (p v)
  rw [hf.1, zero_sub, abs_neg] at h
  exact h.trans (by exact_mod_cast (single_le_sum (f := fun u => (p u).length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ v) :
    (p v).length ≤ ∑ u, (p u).length))

theorem polar_isCompact [Fintype V] (hG : G.Connected) (root : V) : IsCompact (polar G root) := by
  obtain ⟨N, hN⟩ := polar_uniform_bound hG root
  apply (isCompact_closedBall (0 : V → ℝ) (N : ℝ)).of_isClosed_subset (polar_isClosed G root)
  intro f hf
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg N)).mpr
  intro v
  exact (Real.norm_eq_abs _).symm ▸ hN f hf v

theorem finite_polar_vertices [Fintype V] (hG : G.Connected) (root : V) :
    Finite ((polar G root).extremePoints ℝ) := by
  classical
  obtain ⟨N, hN⟩ := polar_uniform_bound hG root
  let bounds : Set ℤ := Set.Icc (-(N : ℤ)) (N : ℤ)
  have : Finite bounds := Set.finite_Icc _ _
  let label (p : ((polar G root).extremePoints ℝ)) (v : V) : ℤ :=
    (int_label_of_mem_extreme_polar p.property v).choose
  have he (p : ((polar G root).extremePoints ℝ)) (v : V) : p.val v = label p v :=
    (int_label_of_mem_extreme_polar p.property v).choose_spec
  let phi (p : ((polar G root).extremePoints ℝ)) (v : V) : bounds :=
    ⟨label p v, by
      have hbound := abs_le.mp (hN p.val p.property.1 v)
      rw [he p v] at hbound
      exact ⟨by exact_mod_cast hbound.1, by exact_mod_cast hbound.2⟩⟩
  apply Finite.of_injective phi
  intro f g h
  apply Subtype.ext
  funext v
  have eq := congrArg Subtype.val (congrFun h v)
  change label f v = label g v at eq
  rw [he f v, he g v, eq]

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeMinimumMatchingFaces.lean =====
section
/-! Nonempty oriented tight-edge faces supply vertices of the actual
normalized polar. A matching gives a disjoint family of these faces. -/

open Set

namespace BraunBruegge

variable {V : Type*}

def orientedEdgeFace (G : SimpleGraph V) (root : V) (E : Set (V × V)) : Set (V → ℝ) :=
  {f ∈ polar G root | ∀ uv ∈ E, f uv.2 - f uv.1 = 1}

theorem orientedEdgeFace_isClosed (G : SimpleGraph V) (root : V) (E : Set (V × V)) :
    IsClosed (orientedEdgeFace G root E) := by
  have he : orientedEdgeFace G root E = polar G root ∩ ⋂ uv ∈ E, {f | f uv.2 - f uv.1 = 1} := by
    ext f
    simp [orientedEdgeFace]
  rw [he]
  exact (polar_isClosed G root).inter <| isClosed_iInter fun uv => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply uv.2).sub (continuous_apply uv.1)) continuous_const

theorem orientedEdgeFace_isExtreme (G : SimpleGraph V) (root : V) (E : Set (V × V))
    (hE : ∀ uv ∈ E, G.Adj uv.1 uv.2) : IsExtreme ℝ (polar G root) (orientedEdgeFace G root E) := by
  refine ⟨fun _ h => h.1, ?_⟩
  intro x hx y hy f hf hseg
  refine ⟨hx, ?_⟩
  intro uv huv
  obtain ⟨a, b, ha, hb, hab, h⟩ := hseg
  have h₀ := congrFun h uv.1
  have h₁ := congrFun h uv.2
  change a * x uv.1 + b * y uv.1 = f uv.1 at h₀
  change a * x uv.2 + b * y uv.2 = f uv.2 at h₁
  have ht := hf.2 uv huv
  have he := (hE uv huv).symm
  have e := endpoint_eq_of_tight (z := f uv.2 - f uv.1) ha hb hab (hx.2 he) (hy.2 he)
    (by linear_combination h₁ - h₀) (by rw [ht, abs_one])
  exact e.trans ht

theorem exists_polar_vertex_of_nonempty_orientedEdgeFace [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (root : V) (E : Set (V × V)) (hE : ∀ uv ∈ E, G.Adj uv.1 uv.2)
    (hn : (orientedEdgeFace G root E).Nonempty) :
    ∃ f ∈ orientedEdgeFace G root E, f ∈ (polar G root).extremePoints ℝ := by
  have hf := orientedEdgeFace_isExtreme G root E hE
  have hc := (polar_isCompact hG root).of_isClosed_subset (orientedEdgeFace_isClosed G root E) hf.subset
  obtain ⟨f, h⟩ := hc.extremePoints_nonempty hn
  exact ⟨f, h.1, hf.extremePoints_subset_extremePoints h⟩

def swapEnds {M : Type*} (d : M → Bool) : M ⊕ M ≃ M ⊕ M where
  toFun := Sum.elim (fun i => if d i then .inl i else .inr i) (fun i => if d i then .inr i else .inl i)
  invFun := Sum.elim (fun i => if d i then .inl i else .inr i) (fun i => if d i then .inr i else .inl i)
  left_inv v := by cases v with | inl i | inr i => cases he : d i <;> simp [he]
  right_inv v := by cases v with | inl i | inr i => cases he : d i <;> simp [he]

private def low {M : Type*} (m : M ⊕ M ↪ V) (d : M → Bool) (i : M) : V := m (swapEnds d (.inl i))

private def high {M : Type*} (m : M ⊕ M ↪ V) (d : M → Bool) (i : M) : V := m (swapEnds d (.inr i))

private theorem low_ne_high {M : Type*} (m : M ⊕ M ↪ V) (d : M → Bool) (i j : M) :
    low m d i ≠ high m d j := by
  intro h
  exact Sum.inl_ne_inr ((swapEnds d).injective (m.injective h))

private def matchingEdges {M : Type*} (m : M ⊕ M ↪ V) (d : M → Bool) : Set (V × V) :=
  Set.range (fun i : M => (low m d i, high m d i))

private theorem matchingEdges_adj {M : Type*} {G : SimpleGraph V} (m : M ⊕ M ↪ V)
    (hm : ∀ i : M, G.Adj (m (.inl i)) (m (.inr i))) (d : M → Bool) :
    ∀ uv ∈ matchingEdges m d, G.Adj uv.1 uv.2 := by
  rintro _ ⟨i, rfl⟩
  cases e : d i
  · simpa [low, high, swapEnds, e] using (hm i).symm
  · simpa [low, high, swapEnds, e] using hm i

private theorem matchingFace_nonempty {M : Type*} (G : SimpleGraph V) (root : V)
    (m : M ⊕ M ↪ V) (d : M → Bool) : (orientedEdgeFace G root (matchingEdges m d)).Nonempty := by
  classical
  let label (x : V) : ℝ := if x ∈ Set.range (high m d) then 1 else
    if x ∈ Set.range (low m d) then 0 else 1 / 2
  have hhi (i : M) : label (high m d i) = 1 := by simp [label]
  have hlo (i : M) : label (low m d i) = 0 := by
    have hx : low m d i ∉ Set.range (high m d) := by
      rintro ⟨j, he⟩
      exact low_ne_high m d i j he.symm
    simp only [label, hx, ite_false, Set.mem_range_self, ite_true]
  have hb (v : V) : 0 ≤ label v ∧ label v ≤ 1 := by
    unfold label
    split_ifs <;> norm_num
  let f (v : V) := label v - label root
  refine ⟨f, ⟨by simp [f], ?_⟩, ?_⟩
  · intro u v _
    apply abs_le.mpr
    dsimp [f]
    constructor <;> linarith [(hb u).1, (hb u).2, (hb v).1, (hb v).2]
  · rintro _ ⟨i, rfl⟩
    change f (high m d i) - f (low m d i) = 1
    unfold f
    rw [hhi, hlo]
    ring

private theorem distinct_orientations_disjoint {M : Type*} {G : SimpleGraph V} (root : V)
    (m : M ⊕ M ↪ V) {a b : M → Bool} {f : V → ℝ}
    (ha : f ∈ orientedEdgeFace G root (matchingEdges m a))
    (hb : f ∈ orientedEdgeFace G root (matchingEdges m b)) : a = b := by
  funext i
  have h₁ := ha.2 (low m a i, high m a i) ⟨i, rfl⟩
  have h₂ := hb.2 (low m b i, high m b i) ⟨i, rfl⟩
  cases ea : a i <;> cases eb : b i <;> simp [ea, eb, low, high, swapEnds] at h₁ h₂ ⊢ <;> linarith

/-- Every matching of size `m` supplies `2^m` distinct vertices through its
two orientations on each edge. Later matching arguments can impose extra
tight equalities inside these same faces. -/
theorem pow_card_matching_le_polar_vertices [Fintype V] {M : Type*} [Fintype M]
    {G : SimpleGraph V} (hG : G.Connected) (root : V) (m : M ⊕ M ↪ V)
    (hm : ∀ i : M, G.Adj (m (.inl i)) (m (.inr i))) :
    2 ^ Fintype.card M ≤ Nat.card ((polar G root).extremePoints ℝ) := by
  classical
  have : Finite ((polar G root).extremePoints ℝ) := finite_polar_vertices hG root
  have h (d : M → Bool) := exists_polar_vertex_of_nonempty_orientedEdgeFace hG root
    (matchingEdges m d) (matchingEdges_adj m hm d) (matchingFace_nonempty G root m d)
  let f (d : M → Bool) : ((polar G root).extremePoints ℝ) := ⟨(h d).choose, (h d).choose_spec.2⟩
  have hi : Function.Injective f := by
    intro a b e
    have eq : (h a).choose = (h b).choose := congrArg Subtype.val e
    exact distinct_orientations_disjoint root m (h a).choose_spec.1 (eq ▸ (h b).choose_spec.1)
  simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective f hi

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeMinimumUncoveredFaces.lean =====
section
/-! Independent tight-face choices for the uncovered vertices of an
oriented maximum matching. -/

open Set

namespace BraunBruegge
namespace IndexedMatching

variable {V M : Type*} {G : SimpleGraph V} (m : IndexedMatching G M)

def Anchored (u : m.Uncovered) : Prop :=
  ∃ i j : M, G.Adj u.val (m.low i) ∧ G.Adj (m.high j) u.val ∧ Relation.ReflTransGen m.Arc i j

private def fromUnanchored (j : M) : Prop :=
  ∃ u : m.Uncovered, ¬m.Anchored u ∧ ∃ i : M, G.Adj u.val (m.low i) ∧ Relation.ReflTransGen m.Arc i j

private theorem fromUnanchored_step {i j : M} (hi : m.fromUnanchored i) (he : m.Arc i j) :
    m.fromUnanchored j := by
  obtain ⟨u, h, k, hk, hr⟩ := hi
  exact ⟨u, h, k, hk, hr.tail he⟩

private theorem fromUnanchored_trans {i j : M} (hi : m.fromUnanchored i)
    (he : Relation.ReflTransGen m.Arc i j) : m.fromUnanchored j := by
  induction he with
  | refl => exact hi
  | tail _ he ih => exact m.fromUnanchored_step ih he

private theorem not_fromUnanchored_of_adj_high [Fintype M] (hm : m.IsMaximum)
    {u : m.Uncovered} {i : M} (h : G.Adj (m.high i) u.val) : ¬m.fromUnanchored i := by
  rintro ⟨v, hv, j, he, hp⟩
  by_cases hc : v = u
  · subst v
    exact hv ⟨j, i, he, h, hp⟩
  · exact no_alternating_path_between_unmatched m hm v.property u.property
      (fun e => hc (Subtype.ext e)) he h hp

private noncomputable def shift (i : M) : ℝ := by
  classical
  exact if m.fromUnanchored i then 1 else 0

private theorem shift_bounds (i : M) : 0 ≤ m.shift i ∧ m.shift i ≤ 1 := by
  unfold shift
  split_ifs <;> norm_num

private theorem shift_mono {i j : M} (h : m.Arc i j) : m.shift i ≤ m.shift j := by
  classical
  by_cases hi : m.fromUnanchored i
  · simp [shift, hi, m.fromUnanchored_step hi h]
  · simpa [shift, hi] using (m.shift_bounds j).1

private theorem shift_high_zero [Fintype M] (hm : m.IsMaximum) {u : m.Uncovered} {i : M}
    (h : G.Adj (m.high i) u.val) : m.shift i = 0 := by
  simp [shift, m.not_fromUnanchored_of_adj_high hm h]

private theorem shift_low_one {u : m.Uncovered} (hu : ¬m.Anchored u) {i : M}
    (h : G.Adj u.val (m.low i)) : m.shift i = 1 := by
  have hreach : m.fromUnanchored i := ⟨u, hu, i, h, Relation.ReflTransGen.refl⟩
  simp [shift, hreach]

private noncomputable def uncoveredLabel (b : m.Uncovered → Bool) (u : m.Uncovered) : ℝ := by
  classical
  exact if b u then (if m.Anchored u then 1 else 2) else 0

private noncomputable def rawLabel (b : m.Uncovered → Bool) : V → ℝ := m.label m.shift (m.uncoveredLabel b)

private theorem rawLabel_matched (b : m.Uncovered → Bool) (s t : M ⊕ M)
    (h : G.Adj (m.endpoints s) (m.endpoints t)) : |m.rawLabel b (m.endpoints s) - m.rawLabel b (m.endpoints t)| ≤ 1 := by
  apply abs_le.mpr
  cases s with
  | inl i =>
    cases t with
    | inl j =>
      change -1 ≤ m.rawLabel b (m.low i) - m.rawLabel b (m.low j) ∧
        m.rawLabel b (m.low i) - m.rawLabel b (m.low j) ≤ 1
      simp only [rawLabel, label_low]
      constructor <;> linarith [(m.shift_bounds i).1, (m.shift_bounds i).2,
        (m.shift_bounds j).1, (m.shift_bounds j).2]
    | inr j =>
      change -1 ≤ m.rawLabel b (m.low i) - m.rawLabel b (m.high j) ∧
        m.rawLabel b (m.low i) - m.rawLabel b (m.high j) ≤ 1
      simp only [rawLabel, label_low, label_high]
      have hmon := m.shift_mono (i := j) (j := i) h.symm
      constructor <;> linarith [(m.shift_bounds i).2, (m.shift_bounds j).1]
  | inr i =>
    cases t with
    | inl j =>
      change -1 ≤ m.rawLabel b (m.high i) - m.rawLabel b (m.low j) ∧
        m.rawLabel b (m.high i) - m.rawLabel b (m.low j) ≤ 1
      simp only [rawLabel, label_low, label_high]
      have hmon := m.shift_mono (i := i) (j := j) h
      constructor <;> linarith [(m.shift_bounds i).1, (m.shift_bounds j).2]
    | inr j =>
      change -1 ≤ m.rawLabel b (m.high i) - m.rawLabel b (m.high j) ∧
        m.rawLabel b (m.high i) - m.rawLabel b (m.high j) ≤ 1
      simp only [rawLabel, label_high]
      constructor <;> linarith [(m.shift_bounds i).1, (m.shift_bounds i).2,
        (m.shift_bounds j).1, (m.shift_bounds j).2]

private theorem rawLabel_uncovered_matched [Fintype M] (hm : m.IsMaximum) (b : m.Uncovered → Bool)
    (u : m.Uncovered) (s : M ⊕ M) (h : G.Adj u.val (m.endpoints s)) :
    |m.rawLabel b u.val - m.rawLabel b (m.endpoints s)| ≤ 1 := by
  classical
  cases s with
  | inl i =>
    change |m.rawLabel b u.val - m.rawLabel b (m.low i)| ≤ 1
    simp only [rawLabel, label_low, label_uncovered]
    by_cases hu : m.Anchored u
    · apply abs_le.mpr
      cases hb : b u <;> simp only [uncoveredLabel, hb, hu, Bool.false_eq_true, ite_false, ite_true] <;>
        constructor <;> linarith [(m.shift_bounds i).1, (m.shift_bounds i).2]
    · rw [m.shift_low_one hu h]
      cases hb : b u <;> norm_num [uncoveredLabel, hb, hu]
  | inr i =>
    change |m.rawLabel b u.val - m.rawLabel b (m.high i)| ≤ 1
    simp only [rawLabel, label_high, label_uncovered, m.shift_high_zero hm h.symm, zero_add]
    by_cases hu : m.Anchored u <;> cases hb : b u <;> norm_num [uncoveredLabel, hb, hu]

private theorem rawLabel_edge_bound [Fintype M] (hm : m.IsMaximum) (b : m.Uncovered → Bool)
    {v w : V} (h : G.Adj v w) : |m.rawLabel b v - m.rawLabel b w| ≤ 1 := by
  obtain ⟨v, rfl⟩ := m.endpointsEquiv.surjective v
  obtain ⟨w, rfl⟩ := m.endpointsEquiv.surjective w
  rcases v with s | u <;> rcases w with t | v
  · simp only [endpointsEquiv_inl] at h ⊢
    exact m.rawLabel_matched b s t h
  · simp only [endpointsEquiv_inl, endpointsEquiv_inr] at h ⊢
    rw [abs_sub_comm]
    exact m.rawLabel_uncovered_matched hm b v s h.symm
  · simp only [endpointsEquiv_inl, endpointsEquiv_inr] at h ⊢
    exact m.rawLabel_uncovered_matched hm b u t h
  · simp only [endpointsEquiv_inr] at h
    exact (unmatched_independent m hm u.property v.property h).elim

def pairEdges : Set (V × V) := Set.range fun i : M => (m.low i, m.high i)

private def onAnchoredPath (i j : M) : Prop :=
  m.Arc i j ∧ ∃ u : m.Uncovered, ∃ a z : M, G.Adj u.val (m.low a) ∧ G.Adj (m.high z) u.val ∧
    Relation.ReflTransGen m.Arc a i ∧ Relation.ReflTransGen m.Arc j z

private def anchorEdges : Set (V × V) :=
  {e | ∃ i j, m.onAnchoredPath i j ∧ e = (m.low j, m.high i)}

private structure AnchorEnds (u : m.Uncovered) where
  start : M
  finish : M
  start_adj : G.Adj u.val (m.low start)
  finish_adj : G.Adj (m.high finish) u.val
  path : Relation.ReflTransGen m.Arc start finish

private noncomputable def chooseAnchorEnds {u : m.Uncovered} (h : m.Anchored u) : m.AnchorEnds u :=
  Classical.choice (by
    obtain ⟨i, j, h₁, h₂, h₃⟩ := h
    exact ⟨⟨i, j, h₁, h₂, h₃⟩⟩)

private theorem zero_shift_at_anchor_start [Fintype M] (hm : m.IsMaximum) {u : m.Uncovered}
    {a z : M} (he : G.Adj (m.high z) u.val) (hp : Relation.ReflTransGen m.Arc a z) : m.shift a = 0 := by
  have hnot : ¬m.fromUnanchored a := fun e =>
    m.not_fromUnanchored_of_adj_high hm he (m.fromUnanchored_trans e hp)
  simp [shift, hnot]

private theorem both_shifts_zero_on_anchor [Fintype M] (hm : m.IsMaximum) {i j : M}
    (h : m.onAnchoredPath i j) : m.shift i = 0 ∧ m.shift j = 0 := by
  obtain ⟨e, u, _, z, _, h₂, _, hp⟩ := h
  exact ⟨m.zero_shift_at_anchor_start hm h₂ ((Relation.ReflTransGen.single e).trans hp),
    m.zero_shift_at_anchor_start hm h₂ hp⟩

private noncomputable def chooseNeighbor [Fintype M] [Nontrivial V]
    (hm : m.IsMaximum) (hG : G.Connected) (u : m.Uncovered) : M ⊕ M :=
  (m.exists_matched_neighbor hm hG u).choose

private theorem chooseNeighbor_adj [Fintype M] [Nontrivial V]
    (hm : m.IsMaximum) (hG : G.Connected) (u : m.Uncovered) :
    G.Adj u.val (m.endpoints (m.chooseNeighbor hm hG u)) :=
  (m.exists_matched_neighbor hm hG u).choose_spec

private theorem neighbor_label_of_unanchored [Fintype M] (hm : m.IsMaximum) {u : m.Uncovered}
    (hu : ¬m.Anchored u) (b : m.Uncovered → Bool) (s : M ⊕ M) (hs : G.Adj u.val (m.endpoints s)) :
    m.rawLabel b (m.endpoints s) = 1 := by
  cases s with
  | inl i =>
    change m.rawLabel b (m.low i) = 1
    simp only [rawLabel, label_low, m.shift_low_one hu hs]
  | inr i =>
    change m.rawLabel b (m.high i) = 1
    simp only [rawLabel, label_high, m.shift_high_zero hm hs.symm, zero_add]

private noncomputable def selectedEdge [Fintype M] [Nontrivial V] (hm : m.IsMaximum) (hG : G.Connected)
    (b : m.Uncovered → Bool) (u : m.Uncovered) : V × V := by
  classical
  exact if hu : m.Anchored u then
    let d := m.chooseAnchorEnds hu
    if b u then (m.low d.start, u.val) else (u.val, m.high d.finish)
  else
    let w := m.endpoints (m.chooseNeighbor hm hG u)
    if b u then (w, u.val) else (u.val, w)

private theorem selectedEdge_adj [Fintype M] [Nontrivial V] (hm : m.IsMaximum) (hG : G.Connected)
    (b : m.Uncovered → Bool) (u : m.Uncovered) :
    G.Adj (m.selectedEdge hm hG b u).1 (m.selectedEdge hm hG b u).2 := by
  classical
  by_cases hu : m.Anchored u
  · cases hbit : b u
    · simpa [selectedEdge, hu, hbit] using (m.chooseAnchorEnds hu).finish_adj.symm
    · simpa [selectedEdge, hu, hbit] using (m.chooseAnchorEnds hu).start_adj.symm
  · cases hbit : b u
    · simpa [selectedEdge, hu, hbit] using m.chooseNeighbor_adj hm hG u
    · simpa [selectedEdge, hu, hbit] using (m.chooseNeighbor_adj hm hG u).symm

private theorem selectedEdge_tight [Fintype M] [Nontrivial V] (hm : m.IsMaximum) (hG : G.Connected)
    (b : m.Uncovered → Bool) (u : m.Uncovered) :
    m.rawLabel b (m.selectedEdge hm hG b u).2 - m.rawLabel b (m.selectedEdge hm hG b u).1 = 1 := by
  classical
  by_cases hu : m.Anchored u
  · let d := m.chooseAnchorEnds hu
    have hstart := m.zero_shift_at_anchor_start hm d.finish_adj d.path
    have hfinish := m.shift_high_zero hm d.finish_adj
    cases hb : b u
    · simp [selectedEdge, hu, hb, rawLabel, uncoveredLabel, hfinish, d]
    · simp [selectedEdge, hu, hb, rawLabel, uncoveredLabel, hstart, d]
  · have h := m.neighbor_label_of_unanchored hm hu b _ (m.chooseNeighbor_adj hm hG u)
    cases hb : b u
    · simp only [selectedEdge, hu, dite_false, hb, Bool.false_eq_true, ite_false, h]
      norm_num [rawLabel, uncoveredLabel, hu, hb]
    · simp only [selectedEdge, hu, dite_false, hb, ite_true, h]
      norm_num [rawLabel, uncoveredLabel, hu, hb]

def uncoveredEdges [Fintype M] [Nontrivial V] (hm : m.IsMaximum) (hG : G.Connected)
    (b : m.Uncovered → Bool) : Set (V × V) := (m.pairEdges ∪ m.anchorEdges) ∪ Set.range (m.selectedEdge hm hG b)

theorem uncoveredEdges_adj [Fintype M] [Nontrivial V] (hm : m.IsMaximum) (hG : G.Connected)
    (b : m.Uncovered → Bool) : ∀ uv ∈ m.uncoveredEdges hm hG b, G.Adj uv.1 uv.2 := by
  rintro uv ((⟨i, rfl⟩ | ⟨i, j, h, rfl⟩) | ⟨u, rfl⟩)
  · exact m.edge i
  · exact h.1.symm
  · exact m.selectedEdge_adj hm hG b u

theorem uncoveredFace_nonempty [Fintype M] [Nontrivial V] (hm : m.IsMaximum) (hG : G.Connected)
    (root : V) (b : m.Uncovered → Bool) : (orientedEdgeFace G root (m.uncoveredEdges hm hG b)).Nonempty := by
  let f (v : V) := m.rawLabel b v - m.rawLabel b root
  have hdiff (u v : V) : f u - f v = m.rawLabel b u - m.rawLabel b v := by unfold f; ring
  refine ⟨f, ⟨by simp [f], ?_⟩, ?_⟩
  · intro u v he
    rw [hdiff]
    exact m.rawLabel_edge_bound hm b he
  · rintro uv ((⟨i, rfl⟩ | ⟨i, j, h, rfl⟩) | ⟨u, rfl⟩)
    · rw [hdiff]
      simp [rawLabel]
    · rw [hdiff]
      have hs := m.both_shifts_zero_on_anchor hm h
      simp [rawLabel, hs.1, hs.2]
    · rw [hdiff]
      exact m.selectedEdge_tight hm hG b u

theorem pair_edges_tight_of_mem_uncoveredFace [Fintype M] [Nontrivial V]
    (hm : m.IsMaximum) (hG : G.Connected) {root : V} {b : m.Uncovered → Bool} {f : V → ℝ}
    (hf : f ∈ orientedEdgeFace G root (m.uncoveredEdges hm hG b)) (i : M) :
    f (m.high i) - f (m.low i) = 1 :=
  hf.2 _ (Or.inl (Or.inl ⟨i, rfl⟩))

private theorem lows_eq_of_anchor [Fintype M] [Nontrivial V]
    (hm : m.IsMaximum) (hG : G.Connected) {root : V} {b : m.Uncovered → Bool} {f : V → ℝ}
    (hf : f ∈ orientedEdgeFace G root (m.uncoveredEdges hm hG b)) {u : m.Uncovered} (d : m.AnchorEnds u) :
    f (m.low d.start) = f (m.low d.finish) := by
  suffices ∀ k, Relation.ReflTransGen m.Arc d.start k → Relation.ReflTransGen m.Arc k d.finish →
      f (m.low d.start) = f (m.low k) from this _ d.path .refl
  intro k hpath
  induction hpath with
  | refl => intro _; rfl
  | @tail i j p e ih =>
    intro htail
    have he : m.onAnchoredPath i j := ⟨e, u, d.start, d.finish, d.start_adj, d.finish_adj, p, htail⟩
    have h1 : f (m.high i) - f (m.low j) = 1 := hf.2 _ (Or.inl (Or.inr ⟨i, j, he, rfl⟩))
    have h2 := m.pair_edges_tight_of_mem_uncoveredFace hm hG hf i
    exact (ih ((Relation.ReflTransGen.single e).trans htail)).trans (by linarith)

theorem uncoveredFaces_disjoint [Fintype M] [Nontrivial V]
    (hm : m.IsMaximum) (hG : G.Connected) {root : V} {b c : m.Uncovered → Bool} {f : V → ℝ}
    (hf : f ∈ orientedEdgeFace G root (m.uncoveredEdges hm hG b))
    (hg : f ∈ orientedEdgeFace G root (m.uncoveredEdges hm hG c)) : b = c := by
  classical
  funext u
  have ha := hf.2 (m.selectedEdge hm hG b u) (Or.inr ⟨u, rfl⟩)
  have hb := hg.2 (m.selectedEdge hm hG c u) (Or.inr ⟨u, rfl⟩)
  by_cases hu : m.Anchored u
  · let d := m.chooseAnchorEnds hu
    have he := m.lows_eq_of_anchor hm hG hf d
    have h := m.pair_edges_tight_of_mem_uncoveredFace hm hG hf d.finish
    simp only [d] at he h
    cases hbit : b u <;> cases hbit' : c u <;>
      simp [selectedEdge, hu, hbit, hbit'] at ha hb ⊢ <;> linarith
  · cases hbit : b u <;> cases hbit' : c u <;>
      simp [selectedEdge, hu, hbit, hbit'] at ha hb ⊢ <;> linarith

theorem exists_vertex_with_uncovered_choices [Fintype V] [Fintype M] [Nontrivial V]
    (hm : m.IsMaximum) (hG : G.Connected) (root : V) (b : m.Uncovered → Bool) :
    ∃ f ∈ orientedEdgeFace G root (m.uncoveredEdges hm hG b), f ∈ (polar G root).extremePoints ℝ :=
  exists_polar_vertex_of_nonempty_orientedEdgeFace hG root _ (m.uncoveredEdges_adj hm hG b)
    (m.uncoveredFace_nonempty hm hG root b)

end IndexedMatching
end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeMinimumGeometry.lean =====
section
/-! The geometric symmetric edge polytope and the spanning property of
its actual oriented edge vectors. -/

open Finset Set

namespace BraunBruegge

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def edgeVector (u v : V) : V → ℝ := Pi.single u 1 - Pi.single v 1

def edgeVectors (G : SimpleGraph V) : Set (V → ℝ) :=
  {z | ∃ u v, G.Adj u v ∧ z = edgeVector u v}

def symmetricEdgePolytope (G : SimpleGraph V) : Set (V → ℝ) := convexHull ℝ (edgeVectors G)

noncomputable def pairing (f : V → ℝ) : (V → ℝ) →ₗ[ℝ] ℝ :=
  ∑ u, (f u) • LinearMap.proj u

omit [DecidableEq V] in
theorem pairing_apply (f z : V → ℝ) : pairing f z = ∑ u, f u * z u := by
  simp [pairing, LinearMap.sum_apply]

@[simp] theorem pairing_edgeVector (f : V → ℝ) (u v : V) :
    pairing f (edgeVector u v) = f u - f v := by
  simp only [edgeVector, map_sub, pairing_apply]
  simp [Pi.single_apply, mul_ite]

theorem polar_iff_polytope_pairing (G : SimpleGraph V) (root : V) (f : V → ℝ) :
    f ∈ polar G root ↔ f root = 0 ∧ ∀ z ∈ symmetricEdgePolytope G, pairing f z ≤ 1 := by
  constructor
  · rintro ⟨h0, hf⟩
    refine ⟨h0, ?_⟩
    change symmetricEdgePolytope G ⊆ (pairing f) ⁻¹' Set.Iic 1
    apply convexHull_min _ ((convex_Iic (1 : ℝ)).linear_preimage (pairing f))
    rintro z ⟨u, v, huv, rfl⟩
    change pairing f (edgeVector u v) ≤ 1
    rw [pairing_edgeVector]
    exact (abs_le.mp (hf huv)).2
  · rintro ⟨h0, hf⟩
    refine ⟨h0, ?_⟩
    intro u v huv
    have h1 := hf _ (subset_convexHull ℝ _ ⟨u, v, huv, rfl⟩)
    have h2 := hf _ (subset_convexHull ℝ _ ⟨v, u, huv.symm, rfl⟩)
    rw [pairing_edgeVector] at h1 h2
    exact abs_le.mpr ⟨by linarith, h1⟩

noncomputable def zeroSumSpace : Submodule ℝ (V → ℝ) := LinearMap.ker (pairing (fun _ => 1))

omit [DecidableEq V] in
@[simp] theorem mem_zeroSumSpace_iff (z : V → ℝ) :
    z ∈ (zeroSumSpace : Submodule ℝ (V → ℝ)) ↔ ∑ u, z u = 0 := by
  simp [zeroSumSpace, pairing_apply]

omit [Fintype V] in
private theorem edgeVector_add (u v w : V) : edgeVector u v + edgeVector v w = edgeVector u w := by
  unfold edgeVector
  abel

omit [Fintype V] in
private theorem difference_mem_span_of_reachable {G : SimpleGraph V} {u v : V} (h : G.Reachable u v) :
    edgeVector u v ∈ Submodule.span ℝ (edgeVectors G) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => simp [edgeVector]
  | cons h _ ih =>
    rw [← edgeVector_add _ _ _]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨_, _, h, rfl⟩) ih

theorem sum_smul_edgeVector_eq_of_zeroSum (root : V) {z : V → ℝ} (hz : ∑ u, z u = 0) :
    (∑ u, z u • edgeVector u root) = z := by
  change (∑ u, z u • (Pi.single u 1 - Pi.single root 1)) = z
  simp_rw [smul_sub, sum_sub_distrib, ← sum_smul, hz, zero_smul, sub_zero]
  exact (pi_eq_sum_univ' z).symm

theorem span_edgeVectors_of_connected {G : SimpleGraph V} (hG : G.Connected) :
    Submodule.span ℝ (edgeVectors G) = zeroSumSpace := by
  obtain ⟨root⟩ := hG.nonempty
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro z ⟨u, v, _, rfl⟩
    change pairing (fun _ => 1) (edgeVector u v) = 0
    simp
  · intro z hz
    have hsum := (mem_zeroSumSpace_iff z).mp hz
    rw [← sum_smul_edgeVector_eq_of_zeroSum root hsum]
    exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _
      (difference_mem_span_of_reachable (hG u root))

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeMinimumFacets.lean =====
section
/-! Actual geometric facets of the symmetric edge polytope are in
bijection with the vertices of the normalized polar. A facet is a maximal
proper nonempty exposed face of the polytope. -/

open Finset Set

namespace BraunBruegge

variable {V : Type*} [Fintype V] [DecidableEq V]

def tightFace (G : SimpleGraph V) (f : V → ℝ) : Set (V → ℝ) :=
  {x ∈ symmetricEdgePolytope G | pairing f x = 1}

def IsFacet (G : SimpleGraph V) (F : Set (V → ℝ)) : Prop :=
  IsExposed ℝ (symmetricEdgePolytope G) F ∧ F.Nonempty ∧ F ≠ symmetricEdgePolytope G ∧
    ∀ S : Set (V → ℝ), IsExposed ℝ (symmetricEdgePolytope G) S →
      S ≠ symmetricEdgePolytope G → F ⊆ S → F = S

omit [Fintype V] in
private theorem zero_mem_polytope [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (root : V) :
    (0 : V → ℝ) ∈ symmetricEdgePolytope G := by
  obtain ⟨v, hv⟩ := hG.preconnected.exists_adj_of_nontrivial root
  have h₁ : edgeVector root v ∈ symmetricEdgePolytope G := subset_convexHull ℝ _ ⟨root, v, hv, rfl⟩
  have h₂ : edgeVector v root ∈ symmetricEdgePolytope G := subset_convexHull ℝ _ ⟨v, root, hv.symm, rfl⟩
  have h := (convex_convexHull ℝ (edgeVectors G)) h₁ h₂ (a := (1 : ℝ) / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have he : (1 / 2 : ℝ) • edgeVector root v + (1 / 2 : ℝ) • edgeVector v root = 0 := by
    rw [← smul_add]
    unfold edgeVector
    rw [sub_add_sub_cancel, sub_self, smul_zero]
  rwa [he] at h

private theorem zeroSum_of_mem_polytope {G : SimpleGraph V} {z : V → ℝ}
    (hz : z ∈ symmetricEdgePolytope G) : ∑ u, z u = 0 := by
  apply (mem_zeroSumSpace_iff _).mp
  apply convexHull_min _ (zeroSumSpace : Submodule ℝ (V → ℝ)).convex hz
  rintro _ ⟨u, v, _, rfl⟩
  change pairing (fun _ => 1) (edgeVector u v) = 0
  simp

theorem tightFace_exposed {G : SimpleGraph V} {root : V} {f : V → ℝ} (hf : f ∈ polar G root) :
    IsExposed ℝ (symmetricEdgePolytope G) (tightFace G f) := by
  rintro ⟨w, hw⟩
  let l : StrongDual ℝ (V → ℝ) := ⟨pairing f, (pairing f).continuous_of_finiteDimensional⟩
  have hle := ((polar_iff_polytope_pairing G root f).mp hf).2
  refine ⟨l, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, he⟩
    exact ⟨hx, fun y hy => by change pairing f y ≤ pairing f x; rw [he]; exact hle y hy⟩
  · rintro ⟨hx, hopt⟩
    have hlo : pairing f w ≤ pairing f x := hopt w hw.1
    exact ⟨hx, (hle x hx).antisymm (hw.2 ▸ hlo)⟩

private theorem exposed_eq_tightFace [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (root : V)
    {F : Set (V → ℝ)} (he : IsExposed ℝ (symmetricEdgePolytope G) F) (hn : F.Nonempty)
    (hp : F ≠ symmetricEdgePolytope G) : ∃ f ∈ polar G root, F = tightFace G f := by
  obtain ⟨l, hF⟩ := he hn
  obtain ⟨w, hw⟩ := hn
  have hmax : ∀ z ∈ symmetricEdgePolytope G, l z ≤ l w := (hF ▸ hw).2
  have h0 : 0 ≤ l w := by simpa using hmax 0 (zero_mem_polytope hG root)
  have hp' : 0 < l w := by
    by_contra! h
    have hz : l w = 0 := le_antisymm h h0
    have he₀ : symmetricEdgePolytope G ⊆ LinearMap.ker l.toLinearMap := by
      apply convexHull_min _ (LinearMap.ker l.toLinearMap).convex
      rintro _ ⟨u, v, huv, rfl⟩
      have h₁ := hmax _ (subset_convexHull ℝ _ ⟨u, v, huv, rfl⟩)
      have h₂ := hmax _ (subset_convexHull ℝ _ ⟨v, u, huv.symm, rfl⟩)
      simp only [edgeVector, map_sub, hz] at h₁ h₂ ⊢
      change l (Pi.single u 1 - Pi.single v 1) = 0
      rw [map_sub]
      linarith
    apply hp
    ext z
    rw [hF]
    exact ⟨fun h => h.1, fun h => ⟨h, fun y hy => by
      have hy0 : l y = 0 := he₀ hy
      have hz0 : l z = 0 := he₀ h
      rw [hy0, hz0]⟩⟩
  let f (v : V) := l (edgeVector v root) / l w
  have hf (z : V → ℝ) (hz : z ∈ symmetricEdgePolytope G) : pairing f z = l z / l w := by
    have hsum := sum_smul_edgeVector_eq_of_zeroSum root (zeroSum_of_mem_polytope hz)
    calc
      pairing f z = (∑ v, z v * l (edgeVector v root)) / l w := by
        rw [pairing_apply, sum_div]
        apply sum_congr rfl
        intro v _
        unfold f
        ring
      _ = l z / l w := by
        have hlin := congrArg l hsum
        simp only [map_sum, map_smul, smul_eq_mul] at hlin
        rw [hlin]
  refine ⟨f, (polar_iff_polytope_pairing G root f).mpr ⟨by simp [f, edgeVector], ?_⟩, ?_⟩
  · intro z hz
    rw [hf z hz, div_le_one hp']
    exact hmax z hz
  · rw [hF]
    ext z
    constructor
    · rintro ⟨hz, hzmax⟩
      refine ⟨hz, ?_⟩
      rw [hf z hz, div_eq_one_iff_eq hp'.ne']
      exact (hmax z hz).antisymm (hzmax w (hF ▸ hw).1)
    · rintro ⟨hz, hh⟩
      have ee : l z = l w := by rwa [hf z hz, div_eq_one_iff_eq hp'.ne'] at hh
      exact ⟨hz, fun a ha => ee ▸ hmax a ha⟩

private theorem tightFace_mono {G : SimpleGraph V} {root : V} {f g : V → ℝ}
    (hf : f ∈ polar G root)
    (h : ∀ u v, G.Adj u v → f u - f v = 1 → g u - g v = 1) : tightFace G f ⊆ tightFace G g := by
  rintro x ⟨hx, he⟩
  obtain ⟨ι, hi, w, p, h0, h1, hp, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hx
  have hf₀ i : pairing f (p i) ≤ 1 := ((polar_iff_polytope_pairing G root f).mp hf).2 _
    (subset_convexHull ℝ _ (hp i))
  have hd : (∑ i, w i * pairing f (p i)) = 1 := by
    have hh := congrArg (pairing f) hsum
    simp only [map_sum, map_smul, smul_eq_mul] at hh
    exact hh.trans he
  have hz : ∑ i, w i * (1 - pairing f (p i)) = 0 := by
    simp_rw [mul_sub, mul_one, sum_sub_distrib, h1, hd, sub_self]
  have hh (i : ι) : w i * pairing g (p i) = w i := by
    by_cases hn : w i = 0
    · simp [hn]
    · have hle : w i * (1 - pairing f (p i)) ≤ 0 := by
        rw [← hz]
        exact single_le_sum (f := fun j => w j * (1 - pairing f (p j)))
          (fun j _ => mul_nonneg (h0 j) (sub_nonneg.mpr (hf₀ j))) (Finset.mem_univ i)
      have he' : pairing f (p i) = 1 := by
        have hwi := lt_of_le_of_ne (h0 i) (Ne.symm hn)
        by_contra! nn
        have hlt := lt_of_le_of_ne (hf₀ i) nn
        have := mul_pos hwi (sub_pos.mpr hlt)
        linarith
      obtain ⟨u, v, huv, hu⟩ := hp i
      rw [hu, pairing_edgeVector] at he' ⊢
      rw [h u v huv he', mul_one]
  refine ⟨hx, ?_⟩
  rw [← hsum, map_sum]
  simp_rw [map_smul, smul_eq_mul, hh, h1]

private theorem tightGraph_le_of_face_le {G : SimpleGraph V} {f g : V → ℝ}
    (hfg : tightFace G f ⊆ tightFace G g) : tightGraph G f ≤ tightGraph G g := by
  intro u v he
  refine ⟨he.1, ?_⟩
  by_cases h : 0 ≤ f u - f v
  · have e : f u - f v = 1 := by simpa [abs_of_nonneg h] using he.2
    have hg := (hfg ⟨subset_convexHull ℝ _ ⟨u, v, he.1, rfl⟩, (pairing_edgeVector f u v).trans e⟩).2
    rw [pairing_edgeVector] at hg
    simp [hg]
  · have e : f v - f u = 1 := by
      have h' : |f u - f v| = 1 := he.2
      rw [abs_of_neg (lt_of_not_ge h)] at h'
      linarith
    have hg := (hfg ⟨subset_convexHull ℝ _ ⟨v, u, he.1.symm, rfl⟩, (pairing_edgeVector f v u).trans e⟩).2
    rw [pairing_edgeVector] at hg
    rw [abs_sub_comm, hg, abs_one]

private theorem normal_eq_of_face_le {G : SimpleGraph V} {root : V} {f g : V → ℝ}
    (hf : f ∈ polar G root) (hg : g ∈ polar G root) (hc : (tightGraph G f).Connected)
    (hle : tightFace G f ⊆ tightFace G g) : f = g := by
  have hsign (u v : V) (e : G.Adj u v) (h : f u - f v = 1) : g u - g v = 1 := by
    have ht : edgeVector u v ∈ tightFace G f :=
      ⟨subset_convexHull ℝ _ ⟨u, v, e, rfl⟩, (pairing_edgeVector f u v).trans h⟩
    have hh := (hle ht).2
    rwa [pairing_edgeVector] at hh
  have hstep {u v : V} (e : (tightGraph G f).Adj u v) : f u - g u = f v - g v := by
    have he : |f u - f v| = 1 := e.2
    by_cases hn : 0 ≤ f u - f v
    · rw [abs_of_nonneg hn] at he
      linarith [hsign u v e.1 he]
    · rw [abs_of_neg (lt_of_not_ge hn)] at he
      linarith [hsign v u e.1.symm (by linarith)]
  funext v
  have e := eq_of_reachable (G := tightGraph G f) (fun u => f u - g u)
    (fun _ _ e => hstep e) (hc root v)
  change f root - g root = f v - g v at e
  rw [hf.1, hg.1] at e
  linarith

private theorem tightFace_ne_polytope [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    (root : V) (f : V → ℝ) : tightFace G f ≠ symmetricEdgePolytope G := by
  intro e
  have h : (0 : V → ℝ) ∈ tightFace G f := e.symm ▸ zero_mem_polytope hG root
  have h' : pairing f 0 = 1 := h.2
  simp at h'

theorem facet_of_extreme_polar [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    (root : V) {f : V → ℝ} (hf : f ∈ (polar G root).extremePoints ℝ) : IsFacet G (tightFace G f) := by
  obtain ⟨hf0, hfc⟩ := mem_extreme_polar_iff.mp hf
  obtain ⟨v, e⟩ := hfc.preconnected.exists_adj_of_nontrivial root
  have hn : (tightFace G f).Nonempty := by
    have ee : |f root - f v| = 1 := e.2
    by_cases h : 0 ≤ f root - f v
    · rw [abs_of_nonneg h] at ee
      exact ⟨edgeVector root v, subset_convexHull ℝ _ ⟨root, v, e.1, rfl⟩,
        (pairing_edgeVector f root v).trans ee⟩
    · rw [abs_of_neg (lt_of_not_ge h)] at ee
      exact ⟨edgeVector v root, subset_convexHull ℝ _ ⟨v, root, e.1.symm, rfl⟩,
        (pairing_edgeVector f v root).trans (by linarith)⟩
  refine ⟨tightFace_exposed hf0, hn, tightFace_ne_polytope hG root f, ?_⟩
  intro S hS hp hle
  obtain ⟨g, hg, he⟩ := exposed_eq_tightFace hG root hS (hn.mono hle) hp
  rw [he] at hle ⊢
  rw [normal_eq_of_face_le hf0 hg hfc hle]

private theorem extreme_of_facet_normal [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    (root : V) {f : V → ℝ} (hf : f ∈ polar G root) (hfacet : IsFacet G (tightFace G f)) :
    f ∈ (polar G root).extremePoints ℝ := by
  let E : Set (V × V) := {uv | G.Adj uv.1 uv.2 ∧ f uv.2 - f uv.1 = 1}
  have hE (uv : V × V) (huv : uv ∈ E) : G.Adj uv.1 uv.2 := huv.1
  have hn : (orientedEdgeFace G root E).Nonempty := ⟨f, hf, fun _ huv => huv.2⟩
  obtain ⟨g, hg, hge⟩ := exists_polar_vertex_of_nonempty_orientedEdgeFace hG root E hE hn
  have hle : tightFace G f ⊆ tightFace G g := tightFace_mono hf fun u v e he =>
    hg.2 (v, u) ⟨e.symm, he⟩
  have he := hfacet.2.2.2 (tightFace G g) (tightFace_exposed hge.1) (tightFace_ne_polytope hG root g) hle
  have hc := (mem_extreme_polar_iff.mp hge).2.mono (tightGraph_le_of_face_le he.ge)
  exact mem_extreme_polar_iff.mpr ⟨hf, hc⟩

/-- Actual facets of the symmetric edge polytope correspond to extreme
points of the normalized polar, with the normal fixed by its root value. -/
noncomputable def polarVerticesEquivFacets [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (root : V) : ((polar G root).extremePoints ℝ) ≃ {F // IsFacet G F} := by
  let f (p : ((polar G root).extremePoints ℝ)) : {F // IsFacet G F} :=
    ⟨tightFace G p.val, facet_of_extreme_polar hG root p.property⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro p q he
    have hpq : tightFace G p.val = tightFace G q.val := congrArg Subtype.val he
    exact Subtype.ext (normal_eq_of_face_le p.property.1 q.property.1
      (mem_extreme_polar_iff.mp p.property).2 hpq.le)
  · intro F
    obtain ⟨g, hg, he⟩ := exposed_eq_tightFace hG root F.property.1 F.property.2.1 F.property.2.2.1
    have hfacet : IsFacet G (tightFace G g) := he ▸ F.property
    exact ⟨⟨g, extreme_of_facet_normal hG root hg hfacet⟩, Subtype.ext he.symm⟩

theorem finite_facets [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (root : V) :
    Finite {F // IsFacet G F} := by
  have := finite_polar_vertices hG root
  exact Finite.of_equiv _ (polarVerticesEquivFacets hG root)

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeMinimumBipartite.lean =====
section
/-! For bipartite graphs every edge is tight at a normalized polar
vertex. This is the parity input for the equality case. -/

namespace BraunBruegge

variable {V : Type*} [Fintype V]

theorem tightGraph_eq_of_bipartition {G : SimpleGraph V} {root : V}
    (color : V → Bool) (hcolor : ∀ ⦃u v⦄, G.Adj u v → color u ≠ color v)
    {f : V → ℝ} (hf : f ∈ (polar G root).extremePoints ℝ) : tightGraph G f = G := by
  classical
  obtain ⟨hmem, hconnected⟩ := mem_extreme_polar_iff.mp hf
  choose z hz using int_label_of_mem_extreme_polar hf
  let parity (v : V) : ℤ := (z v + (if color v then 1 else 0)) % 2
  have hzedge {u v : V} (h : (tightGraph G f).Adj u v) : z u - z v = 1 ∨ z u - z v = -1 := by
    have he : |f u - f v| = 1 := h.2
    rw [hz u, hz v] at he
    by_cases hp : (0 : ℝ) ≤ (z u : ℝ) - z v
    · left
      rw [abs_of_nonneg hp] at he
      exact_mod_cast he
    · right
      rw [abs_of_neg (lt_of_not_ge hp)] at he
      have he' : (z u : ℝ) - z v = -1 := by linarith
      exact_mod_cast he'
  have hstep {u v : V} (he : (tightGraph G f).Adj u v) : parity u = parity v := by
    have hne := hcolor he.1
    have hdiff := hzedge he
    cases hu : color u <;> cases hv : color v <;> simp [hu, hv, parity] at hne ⊢ <;> omega
  ext u v
  constructor
  · exact fun h => h.1
  · intro he
    have hs := eq_of_reachable (G := tightGraph G f) parity (fun _ _ h => hstep h) (hconnected u v)
    have hne := hcolor he
    have hneq : z u ≠ z v := by
      intro heq
      cases hu : color u <;> cases hv : color v <;> simp [hu, hv, parity, heq] at hne hs <;> omega
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hmem.2 he)
    rw [hz u, hz v] at hlo hhi
    have hlo' : (-1 : ℤ) ≤ z u - z v := by exact_mod_cast hlo
    have hhi' : z u - z v ≤ 1 := by exact_mod_cast hhi
    have hd : z u - z v = 1 ∨ z u - z v = -1 := by omega
    refine ⟨he, ?_⟩
    rw [hz u, hz v, ← Int.cast_sub]
    rcases hd with h | h <;> rw [h] <;> norm_num

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeMinimumCompleteBipartite.lean =====
section
/-! Exact normalized polar-vertex count for the actual complete bipartite
graph, with one vertex of the left part fixed at zero. -/

namespace BraunBruegge

variable {L R : Type*} [Fintype L] [Fintype R] [Nonempty R]

private abbrev complete := completeBipartiteGraph L R

omit [Fintype L] [Fintype R] [Nonempty R] in
private theorem cross_edge (l : L) (r : R) : (complete (L := L) (R := R)).Adj (.inl l) (.inr r) := by
  simp [complete, completeBipartiteGraph]

omit [Fintype L] [Fintype R] in
theorem complete_bipartite_connected (root : L) : (completeBipartiteGraph L R).Connected := by
  obtain ⟨r⟩ := (inferInstance : Nonempty R)
  have ha (x : L ⊕ R) : (complete (L := L) (R := R)).Reachable (.inl root) x := by
    cases x with
    | inl l => exact (cross_edge root r).reachable.trans (cross_edge l r).reachable.symm
    | inr s => exact (cross_edge root s).reachable
  have : Nonempty (L ⊕ R) := ⟨.inl root⟩
  exact { preconnected := fun u v => (ha u).symm.trans (ha v) }

private theorem complete_extreme_iff (root : L) (f : L ⊕ R → ℝ) :
    f ∈ (polar complete (.inl root)).extremePoints ℝ ↔
      f (.inl root) = 0 ∧ ∀ l : L, ∀ r : R, |f (.inl l) - f (.inr r)| = 1 := by
  constructor
  · intro h
    have he := tightGraph_eq_of_bipartition Sum.isLeft (f := f) (by
      intro u v h
      cases u <;> cases v <;> simp [complete, completeBipartiteGraph] at h ⊢) h
    refine ⟨h.1.1, fun l r => ?_⟩
    have ht : (tightGraph complete f).Adj (.inl l) (.inr r) := he.symm ▸ cross_edge l r
    exact ht.2
  · rintro ⟨h0, h⟩
    have ht : tightGraph complete f = complete := by
      ext u v
      constructor
      · exact fun he => he.1
      · intro he
        refine ⟨he, ?_⟩
        cases u <;> cases v <;> simp [complete, completeBipartiteGraph] at he
        · exact h _ _
        · rw [abs_sub_comm]
          exact h _ _
    apply mem_extreme_polar_iff.mpr
    refine ⟨⟨h0, ?_⟩, ht.symm ▸ complete_bipartite_connected root⟩
    intro u v huv
    have h' : (tightGraph complete f).Adj u v := ht.symm ▸ huv
    exact h'.2.le

private def mixed {R : Type*} (b : R → Bool) : Prop :=
  ∃ r₀, b r₀ = false ∧ ∃ r₁, b r₁ = true

private theorem flags_eq_of_not_mixed {R : Type*} {b : R → Bool} (h : ¬mixed b) (r s : R) : b r = b s := by
  cases hr : b r <;> cases hs : b s
  · rfl
  · exact (h ⟨r, hr, s, hs⟩).elim
  · exact (h ⟨s, hs, r, hr⟩).elim
  · rfl

private noncomputable def sign (b : Bool) : ℝ := if b then 1 else -1

private theorem sign_injective : Function.Injective sign := by
  intro x y h
  cases x <;> cases y <;> first | rfl | norm_num [sign] at h

private theorem sign_ne_zero (b : Bool) : sign b ≠ 0 := by cases b <;> norm_num [sign]

private theorem eq_sign_of_abs_eq {x : ℝ} (hx : |x| = 1) : x = sign (decide (0 < x)) := by
  by_cases hp : 0 < x
  · rw [abs_of_pos hp] at hx
    simp [sign, hx]
  · rw [abs_of_nonpos (le_of_not_gt hp)] at hx
    simp [sign, hp]
    linarith

private abbrev Parameters (L R : Type*) := (L → Bool) ⊕ {b : R → Bool // mixed b}

private noncomputable def label [DecidableEq L] (root : L) (p : Parameters L R) : L ⊕ R → ℝ :=
  match p with
  | .inl b => Sum.elim (fun l => if l ≠ root ∧ b l then 2 * sign (b root) else 0) (fun _ => sign (b root))
  | .inr b => Sum.elim (fun _ => 0) (fun r => sign (b.val r))

private theorem label_extreme [DecidableEq L] (root : L) (p : Parameters L R) :
    label root p ∈ (polar complete (.inl root)).extremePoints ℝ := by
  apply (complete_extreme_iff root _).mpr
  cases p with
  | inl b =>
    refine ⟨by simp [label], ?_⟩
    intro l r
    by_cases h : l ≠ root ∧ b l
    · cases he : b root <;> norm_num [label, h, he, sign]
    · cases he : b root <;> norm_num [label, h, he, sign]
  | inr b =>
    refine ⟨rfl, fun l r => ?_⟩
    cases he : b.val r <;> norm_num [label, he, sign]

omit [Fintype L] [Fintype R] in
private theorem label_injective [DecidableEq L] (root : L) : Function.Injective (label (R := R) root) := by
  obtain ⟨r⟩ := (inferInstance : Nonempty R)
  have impossible {b : L → Bool} {c : {x : R → Bool // mixed x}}
      (h : label root (.inl b) = label root (.inr c)) : False := by
    obtain ⟨r₀, h₀, r₁, h₁⟩ := c.property
    have e (s : R) : b root = c.val s := sign_injective (congrFun h (.inr s))
    have h0 := e r₀
    have h1 := e r₁
    simp only [h₀, h₁] at h0 h1
    rw [h0] at h1
    contradiction
  rintro (b | b) (c | c) h
  · have hh : b root = c root := sign_injective (congrFun h (.inr r))
    congr 1
    funext l
    by_cases hl : l = root
    · simpa [hl] using hh
    · have he : (if b l then 2 * sign (c root) else 0) =
          (if c l then 2 * sign (c root) else 0) := by
        simpa [label, hl, hh] using congrFun h (.inl l)
      cases hb : b l <;> cases hc : c l <;> simp [hb, hc, sign_ne_zero] at he ⊢
  · exact (impossible h).elim
  · exact (impossible h.symm).elim
  · apply congrArg Sum.inr
    apply Subtype.ext
    funext r
    exact sign_injective (congrFun h (.inr r))

private theorem label_surjective [DecidableEq L] (root : L) (f : L ⊕ R → ℝ)
    (hf : f ∈ (polar complete (.inl root)).extremePoints ℝ) :
    ∃ p : Parameters L R, label root p = f := by
  obtain ⟨r⟩ := (inferInstance : Nonempty R)
  obtain ⟨hroot, hcross⟩ := (complete_extreme_iff root f).mp hf
  let b (s : R) : Bool := decide (0 < f (.inr s))
  have hr (s : R) : f (.inr s) = sign (b s) := by
    have he := hcross root s
    rw [hroot, zero_sub, abs_neg] at he
    exact eq_sign_of_abs_eq he
  by_cases hm : mixed b
  · refine ⟨.inr ⟨b, hm⟩, ?_⟩
    obtain ⟨r₀, h₀, r₁, h₁⟩ := hm
    funext v
    cases v with
    | inr s => exact (hr s).symm
    | inl l =>
      have h0 := hcross l r₀
      have h1 := hcross l r₁
      rw [hr r₀, h₀] at h0
      rw [hr r₁, h₁] at h1
      simp only [sign, Bool.false_eq_true, ite_false, ite_true] at h0 h1
      change 0 = f (.inl l)
      linarith [(abs_le.mp h0.le).2, (abs_le.mp h1.le).1]
  · let c (l : L) : Bool := if l = root then b r else decide (f (.inl l) ≠ 0)
    have hc : c root = b r := by simp [c]
    refine ⟨.inl c, ?_⟩
    funext v
    cases v with
    | inr s =>
      change sign (c root) = f (.inr s)
      rw [hc, hr, flags_eq_of_not_mixed hm s r]
    | inl l =>
      by_cases hl : l = root
      · simp [label, hl, hroot]
      · have hx := hcross l r
        rw [hr] at hx
        have he : f (.inl l) = 0 ∨ f (.inl l) = 2 * sign (b r) := by
          have hh : f (.inl l) - sign (b r) = 1 ∨ f (.inl l) - sign (b r) = -1 := by
            by_cases h : 0 ≤ f (.inl l) - sign (b r)
            · left; rwa [abs_of_nonneg h] at hx
            · right; rw [abs_of_neg (lt_of_not_ge h)] at hx; linarith
          cases hb : b r <;> simp [hb, sign] at hh ⊢ <;>
            rcases hh with h | h <;> first | (left; linarith) | (right; linarith)
        rcases he with h0 | h2
        · simp [label, c, hl, h0]
        · simp [label, c, hl, h2, sign_ne_zero]

private noncomputable def constantFlagsEquiv (r : R) : {b : R → Bool // ¬mixed b} ≃ Bool where
  toFun b := b.val r
  invFun b := ⟨fun _ => b, by rintro ⟨_, h₀, _, h₁⟩; rw [h₀] at h₁; contradiction⟩
  left_inv b := Subtype.ext (funext fun s => flags_eq_of_not_mixed b.property r s)
  right_inv _ := rfl

private theorem card_mixed_add_two : Nat.card {b : R → Bool // mixed b} + 2 = 2 ^ Fintype.card R := by
  classical
  obtain ⟨r⟩ := (inferInstance : Nonempty R)
  have h := Nat.card_congr ((Equiv.sumCompl (mixed (R := R))).symm.trans
    (Equiv.sumCongr (Equiv.refl _) (constantFlagsEquiv r)))
  simpa [Nat.card_sum, Nat.card_eq_fintype_card, Fintype.card_fun] using h.symm

theorem finite_complete_bipartite_polar_vertices (root : L) :
    Finite ((polar (completeBipartiteGraph L R) (.inl root)).extremePoints ℝ) := by
  classical
  let f (p : Parameters L R) : ((polar complete (.inl root)).extremePoints ℝ) := ⟨label root p, label_extreme root p⟩
  exact Finite.of_surjective f fun q => by
    obtain ⟨p, hp⟩ := label_surjective root q.val q.property
    exact ⟨p, Subtype.ext hp⟩

/-- The complete bipartite polar has exactly `2^a + 2^b - 2` vertices. -/
theorem card_complete_bipartite_polar_vertices (root : L) :
    Nat.card ((polar (completeBipartiteGraph L R) (.inl root)).extremePoints ℝ) =
      2 ^ Fintype.card L + 2 ^ Fintype.card R - 2 := by
  classical
  let f (p : Parameters L R) : ((polar complete (.inl root)).extremePoints ℝ) := ⟨label root p, label_extreme root p⟩
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ h => label_injective root (congrArg Subtype.val h), ?_⟩
    intro q
    obtain ⟨p, hp⟩ := label_surjective root q.val q.property
    exact ⟨p, Subtype.ext hp⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  change Nat.card ((L → Bool) ⊕ {b : R → Bool // mixed b}) = _
  rw [Nat.card_sum]
  have h := card_mixed_add_two (R := R)
  have hL : Nat.card (L → Bool) = 2 ^ Fintype.card L := by simp [Nat.card_eq_fintype_card]
  omega

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeMinimumBipartiteFacets.lean =====
section
/-! Facet counts for complete bipartite graphs, and the basic bound from
distinct orientations of an arbitrary matching. -/

namespace BraunBruegge

theorem card_complete_bipartite_facets {L R : Type*} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] [Nonempty R] (root : L) :
    Nat.card {F // IsFacet (completeBipartiteGraph L R) F} = 2 ^ Fintype.card L + 2 ^ Fintype.card R - 2 := by
  have : Nontrivial (L ⊕ R) := by
    obtain ⟨r⟩ := (inferInstance : Nonempty R)
    exact ⟨⟨.inl root, .inr r, Sum.inl_ne_inr⟩⟩
  rw [← Nat.card_congr (polarVerticesEquivFacets (complete_bipartite_connected root) (.inl root))]
  exact card_complete_bipartite_polar_vertices root

theorem pow_card_matching_le_facets {V M : Type*} [Fintype V] [Fintype M] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) (root : V) (m : M ⊕ M ↪ V)
    (hm : ∀ i : M, G.Adj (m (.inl i)) (m (.inr i))) :
    2 ^ Fintype.card M ≤ Nat.card {F // IsFacet G F} := by
  rw [← Nat.card_congr (polarVerticesEquivFacets hG root)]
  exact pow_card_matching_le_polar_vertices hG root m hm

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeMinimumBipartiteComparison.lean =====
section
/-! Every connected bipartite graph has at least the facet count of its
complete bipartite supergraph. A missing cross-edge gives a new facet via
the distance potential. -/

namespace BraunBruegge

variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] [Nonempty R]

private abbrev K := completeBipartiteGraph L R

private def parityColor (v : L ⊕ R) : ℕ := if v.isLeft then 1 else 0

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] [Nonempty R] in
private theorem adjacent_color_ne {u v : L ⊕ R} (h : (K (L := L) (R := R)).Adj u v) :
    parityColor u ≠ parityColor v := by
  cases u <;> cases v <;> simp [K, completeBipartiteGraph, parityColor] at h ⊢

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] [Nonempty R] in
private theorem walk_color_parity {G : SimpleGraph (L ⊕ R)} (hK : G ≤ K) {u v : L ⊕ R}
    (p : G.Walk u v) : (p.length + parityColor u) % 2 = parityColor v := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.length_nil, zero_add]
    unfold parityColor
    split_ifs <;> decide
  | @cons u w v e p ih =>
    have hn := adjacent_color_ne (hK e)
    rw [SimpleGraph.Walk.length_cons]
    cases u <;> cases w <;> simp [parityColor] at hn ih ⊢ <;> omega

private noncomputable def distancePotential (G : SimpleGraph (L ⊕ R)) (a root : L ⊕ R) (v : L ⊕ R) : ℝ :=
  (G.dist a v : ℝ) - G.dist a root

omit [DecidableEq L] [DecidableEq R] [Nonempty R] in
private theorem distancePotential_vertex {G : SimpleGraph (L ⊕ R)} (hG : G.Connected) (hK : G ≤ K)
    (a root : L ⊕ R) : distancePotential G a root ∈ (polar G root).extremePoints ℝ := by
  have parity (v : L ⊕ R) : (G.dist a v + parityColor a) % 2 = parityColor v := by
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist a v
    exact hp ▸ walk_color_parity hK p
  have tight {u v : L ⊕ R} (e : G.Adj u v) :
      |distancePotential G a root u - distancePotential G a root v| = 1 := by
    have h₁ : G.dist a u ≤ G.dist a v + 1 := by
      simpa [(SimpleGraph.dist_eq_one_iff_adj).mpr e.symm] using
        (hG.dist_triangle (u := a) (v := v) (w := u))
    have h₂ : G.dist a v ≤ G.dist a u + 1 := by
      simpa [(SimpleGraph.dist_eq_one_iff_adj).mpr e] using
        (hG.dist_triangle (u := a) (v := u) (w := v))
    have hne : G.dist a u ≠ G.dist a v := by
      intro he
      have h := parity u
      rw [he, parity v] at h
      exact adjacent_color_ne (hK e) h.symm
    have hd : G.dist a u = G.dist a v + 1 ∨ G.dist a v = G.dist a u + 1 := by omega
    have he : distancePotential G a root u - distancePotential G a root v =
        (G.dist a u : ℝ) - (G.dist a v : ℝ) := by unfold distancePotential; ring
    rw [he]
    rcases hd with h | h
    · rw [h, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
      norm_num
    · rw [h, Nat.cast_add, Nat.cast_one]
      have eq : (G.dist a u : ℝ) - ((G.dist a u : ℝ) + 1) = -1 := by ring
      rw [eq, abs_neg, abs_one]
  have ht : tightGraph G (distancePotential G a root) = G := by
    ext u v
    exact ⟨fun h => h.1, fun e => ⟨e, tight e⟩⟩
  exact mem_extreme_polar_iff.mpr ⟨⟨by simp [distancePotential], fun _ _ h => (tight h).le⟩, ht.symm ▸ hG⟩

private def includeVertex {G : SimpleGraph (L ⊕ R)} (hG : G.Connected) (hK : G ≤ K) (root : L) :
    (polar (K (L := L) (R := R)) (.inl root)).extremePoints ℝ ↪ (polar G (.inl root)).extremePoints ℝ where
  toFun f := ⟨f.val, by
    have ht := tightGraph_eq_of_bipartition Sum.isLeft
      (by intro u v h; cases u <;> cases v <;> simp [K, completeBipartiteGraph] at h ⊢) f.property
    have h : ∀ ⦃u v⦄, G.Adj u v → |f.val u - f.val v| = 1 := by
      intro u v e
      have he : (tightGraph K f.val).Adj u v := ht.symm ▸ hK e
      exact he.2
    have eq : tightGraph G f.val = G := by
      ext u v
      exact ⟨fun he => he.1, fun e => ⟨e, h e⟩⟩
    exact mem_extreme_polar_iff.mpr ⟨⟨f.property.1.1, fun _ _ e => (h e).le⟩, eq.symm ▸ hG⟩⟩
  inj' := fun _ _ e => Subtype.ext (congrArg
    (fun q : (polar G (.inl root)).extremePoints ℝ => q.val) e)

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] in
private theorem nontrivial_sum (root : L) : Nontrivial (L ⊕ R) := by
  obtain ⟨r⟩ := (inferInstance : Nonempty R)
  exact ⟨⟨.inl root, .inr r, Sum.inl_ne_inr⟩⟩

theorem complete_bipartite_facets_le {G : SimpleGraph (L ⊕ R)} (hG : G.Connected) (hK : G ≤ K)
    (root : L) : 2 ^ Fintype.card L + 2 ^ Fintype.card R - 2 ≤ Nat.card {F // IsFacet G F} := by
  have := nontrivial_sum (R := R) root
  have := finite_polar_vertices hG (.inl root)
  rw [← card_complete_bipartite_polar_vertices (R := R) root,
    ← Nat.card_congr (polarVerticesEquivFacets hG (.inl root))]
  exact Nat.card_le_card_of_injective _ (includeVertex hG hK root).injective

theorem complete_bipartite_facets_lt {G : SimpleGraph (L ⊕ R)} (hG : G.Connected) (hK : G ≤ K)
    (hne : G ≠ K) (root : L) : 2 ^ Fintype.card L + 2 ^ Fintype.card R - 2 < Nat.card {F // IsFacet G F} := by
  classical
  have := nontrivial_sum (R := R) root
  have := finite_polar_vertices hG (.inl root)
  have := finite_complete_bipartite_polar_vertices (R := R) root
  have hmissing : ∃ u v, (K (L := L) (R := R)).Adj u v ∧ ¬G.Adj u v := by
    by_contra! h
    exact hne (le_antisymm hK h)
  obtain ⟨u, v, e, hm⟩ := hmissing
  let p : (polar G (.inl root)).extremePoints ℝ :=
    ⟨distancePotential G u (.inl root), distancePotential_vertex hG hK u (.inl root)⟩
  have hp (f : (polar (K (L := L) (R := R)) (.inl root)).extremePoints ℝ) :
      includeVertex hG hK root f ≠ p := by
    intro he
    have eq : f.val = distancePotential G u (.inl root) := congrArg Subtype.val he
    have hdist := hG.one_lt_dist_of_ne_of_not_adj e.ne hm
    have hbound := f.property.1.2 e.symm
    rw [eq] at hbound
    have hh : distancePotential G u (.inl root) v - distancePotential G u (.inl root) u =
        (G.dist u v : ℝ) := by simp [distancePotential]
    rw [hh, abs_of_nonneg (by positivity)] at hbound
    exact (not_le_of_gt hdist) (by exact_mod_cast hbound)
  let : Fintype ((polar (K (L := L) (R := R)) (.inl root)).extremePoints ℝ) := Fintype.ofFinite _
  let : Fintype ((polar G (.inl root)).extremePoints ℝ) := Fintype.ofFinite _
  have hcard := Fintype.card_lt_of_injective_of_notMem (includeVertex hG hK root)
    (includeVertex hG hK root).injective (b := p) (by rintro ⟨f, hf⟩; exact hp f hf)
  rw [← card_complete_bipartite_polar_vertices (R := R) root,
    ← Nat.card_congr (polarVerticesEquivFacets hG (.inl root))]
  simpa [Nat.card_eq_fintype_card] using hcard

private def balancedPowerSum (n : ℕ) : ℕ := 2 ^ (n / 2) + 2 ^ ((n + 1) / 2)

private theorem balanced_powers_sorted (a b : ℕ) (hab : a ≤ b) :
    balancedPowerSum (a + b) ≤ 2 ^ a + 2 ^ b ∧
      (balancedPowerSum (a + b) = 2 ^ a + 2 ^ b ↔ b ≤ a + 1) := by
  generalize hd : b - a = d
  induction d using Nat.strong_induction_on generalizing a b with
  | h d ih =>
    by_cases hclose : b ≤ a + 1
    · have ha : (a + b) / 2 = a := by omega
      have hb : (a + b + 1) / 2 = b := by omega
      simp [balancedPowerSum, ha, hb, hclose]
    · have hsorted : a + 1 ≤ b - 1 := by omega
      have hsmall : b - 1 - (a + 1) < d := by omega
      have hIH := (ih (b - 1 - (a + 1)) hsmall (a + 1) (b - 1) hsorted rfl).1
      rw [show a + 1 + (b - 1) = a + b by omega] at hIH
      have hpow : (2 : ℕ) ^ a < 2 ^ (b - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
      have hleft : (2 : ℕ) ^ (a + 1) = 2 ^ a * 2 := by rw [pow_succ]
      have hright : (2 : ℕ) ^ b = 2 ^ (b - 1) * 2 := by
        nth_rw 1 [← Nat.sub_add_cancel (show 1 ≤ b by omega)]
        rw [pow_succ]
      have hlt : balancedPowerSum (a + b) < 2 ^ a + 2 ^ b := by omega
      exact ⟨hlt.le, by simp [hclose, hlt.ne]⟩

def balancedFacetMinimum (n : ℕ) : ℕ := balancedPowerSum n - 2

theorem balancedFacetMinimum_even (k : ℕ) : balancedFacetMinimum (2 * k) = 2 ^ (k + 1) - 2 := by
  rw [balancedFacetMinimum, balancedPowerSum, show 2 * k / 2 = k by omega,
    show (2 * k + 1) / 2 = k by omega, pow_succ]
  omega

theorem balancedFacetMinimum_odd (k : ℕ) : balancedFacetMinimum (2 * k + 1) = 3 * 2 ^ k - 2 := by
  rw [balancedFacetMinimum, balancedPowerSum, show (2 * k + 1) / 2 = k by omega,
    show (2 * k + 1 + 1) / 2 = k + 1 by omega, pow_succ]
  omega

theorem balanced_complete_bipartite_minimum {G : SimpleGraph (L ⊕ R)} (hG : G.Connected)
    (hK : G ≤ K) (root : L) :
    let a := Fintype.card L
    let b := Fintype.card R
    let minimum := balancedFacetMinimum (a + b)
    minimum ≤ Nat.card {F // IsFacet G F} ∧
      (minimum = Nat.card {F // IsFacet G F} ↔ G = K ∧ a ≤ b + 1 ∧ b ≤ a + 1) := by
  let a := Fintype.card L
  let b := Fintype.card R
  change balancedPowerSum (a + b) - 2 ≤ Nat.card {F // IsFacet G F} ∧
    (balancedPowerSum (a + b) - 2 = Nat.card {F // IsFacet G F} ↔ G = K ∧ a ≤ b + 1 ∧ b ≤ a + 1)
  have hpow : balancedPowerSum (a + b) ≤ 2 ^ a + 2 ^ b ∧
      (balancedPowerSum (a + b) = 2 ^ a + 2 ^ b ↔ a ≤ b + 1 ∧ b ≤ a + 1) := by
    by_cases h : a ≤ b
    · have ha : a ≤ b + 1 := by omega
      simpa only [ha, true_and] using balanced_powers_sorted a b h
    · have hb : b ≤ a + 1 := by omega
      have h' : b ≤ a := by omega
      simpa only [add_comm b a, add_comm ((2 : ℕ) ^ b) (2 ^ a), hb, and_true] using
        balanced_powers_sorted b a h'
  have hl : 2 ^ a + 2 ^ b - 2 ≤ Nat.card {F // IsFacet G F} := complete_bipartite_facets_le hG hK root
  have h2 : 2 ≤ balancedPowerSum (a + b) := by
    have ha : 0 < (2 : ℕ) ^ ((a + b) / 2) := by positivity
    have hb : 0 < (2 : ℕ) ^ ((a + b + 1) / 2) := by positivity
    unfold balancedPowerSum
    omega
  refine ⟨by omega, ?_⟩
  constructor
  · intro he
    have hg : G = K := by
      by_contra hg
      have hlt : 2 ^ a + 2 ^ b - 2 < Nat.card {F // IsFacet G F} :=
        complete_bipartite_facets_lt hG hK hg root
      omega
    exact ⟨hg, hpow.2.mp (by omega)⟩
  · rintro ⟨rfl, ha, hb⟩
    rw [hpow.2.mpr ⟨ha, hb⟩, card_complete_bipartite_facets root]

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeMinimumUncoveredCount.lean =====
section
/-! Each orientation and independent choice at uncovered vertices gives a distinct facet. -/

open Set

namespace BraunBruegge

variable {V M : Type*} {G : SimpleGraph V}

namespace IndexedMatching

variable (m : IndexedMatching G M)

def orient (d : M → Bool) : IndexedMatching G M where
  endpoints := (swapEnds d).toEmbedding.trans m.endpoints
  edge i := by
    change G.Adj (m.endpoints (swapEnds d (.inl i))) (m.endpoints (swapEnds d (.inr i)))
    cases he : d i
    · simpa [swapEnds, he] using (m.edge i).symm
    · simpa [swapEnds, he] using m.edge i

theorem unmatched_orient (d : M → Bool) (v : V) : (m.orient d).Unmatched v ↔ m.Unmatched v := by
  unfold Unmatched
  apply not_congr
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨swapEnds d i, rfl⟩
  · rintro ⟨i, rfl⟩
    refine ⟨(swapEnds d).symm i, ?_⟩
    change m.endpoints (swapEnds d ((swapEnds d).symm i)) = m.endpoints i
    rw [Equiv.apply_symm_apply]

def uncoveredOrientEquiv (d : M → Bool) : (m.orient d).Uncovered ≃ m.Uncovered where
  toFun u := ⟨u.val, (m.unmatched_orient d u.val).mp u.property⟩
  invFun u := ⟨u.val, (m.unmatched_orient d u.val).mpr u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem orientations_eq_of_pair_tight {a b : M → Bool} {f : V → ℝ}
    (ha : ∀ i, f ((m.orient a).high i) - f ((m.orient a).low i) = 1)
    (hb : ∀ i, f ((m.orient b).high i) - f ((m.orient b).low i) = 1) : a = b := by
  funext i
  have h₁ := ha i
  have h₂ := hb i
  cases ea : a i <;> cases eb : b i <;>
    simp [high, low, orient, swapEnds, ea, eb] at h₁ h₂ ⊢ <;> linarith

theorem pow_card_matching_add_uncovered_le_facets [Fintype V] [DecidableEq V] [Fintype M] [Nontrivial V]
    (hm : m.IsMaximum) (hG : G.Connected) (root : V) :
    2 ^ (Fintype.card M + Nat.card m.Uncovered) ≤ Nat.card {F // IsFacet G F} := by
  classical
  rw [← Nat.card_congr (polarVerticesEquivFacets hG root)]
  let : Finite ((polar G root).extremePoints ℝ) := finite_polar_vertices hG root
  let : Fintype m.Uncovered := Fintype.ofFinite _
  let bits := (M → Bool) × (m.Uncovered → Bool)
  have h (c : bits) := (m.orient c.1).exists_vertex_with_uncovered_choices
    (show (m.orient c.1).IsMaximum from hm) hG root (c.2 ∘ m.uncoveredOrientEquiv c.1)
  let f (c : bits) : (polar G root).extremePoints ℝ := ⟨(h c).choose, (h c).choose_spec.2⟩
  have hi : Function.Injective f := by
    rintro ⟨a, b⟩ ⟨d, c⟩ he
    have he' : (h (a, b)).choose = (h (d, c)).choose := congrArg Subtype.val he
    have h₁ := (h (a, b)).choose_spec.1
    have h₂ := (h (d, c)).choose_spec.1
    rw [← he'] at h₂
    have hd : a = d := m.orientations_eq_of_pair_tight
      ((m.orient a).pair_edges_tight_of_mem_uncoveredFace hm hG h₁)
      ((m.orient d).pair_edges_tight_of_mem_uncoveredFace hm hG h₂)
    subst d
    have hc := (m.orient a).uncoveredFaces_disjoint hm hG h₁ h₂
    congr 1
    funext u
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun hc ((m.uncoveredOrientEquiv a).symm u)
  rw [pow_add, Nat.card_eq_fintype_card (α := m.Uncovered)]
  simpa [bits, Nat.card_eq_fintype_card (α := bits)] using Nat.card_le_card_of_injective f hi

theorem balancedFacetMinimum_lt_of_two_uncovered [Fintype V] [DecidableEq V] [Fintype M] [Nontrivial V]
    (hm : m.IsMaximum) (hG : G.Connected) (root : V) (hr : 2 ≤ Nat.card m.Uncovered) :
    balancedFacetMinimum (Fintype.card V) < Nat.card {F // IsFacet G F} := by
  have he := m.card_eq
  have hb := m.pow_card_matching_add_uncovered_le_facets hm hG root
  let k := Fintype.card V / 2
  have hk : Fintype.card V = 2 * k ∨ Fintype.card V = 2 * k + 1 := by omega
  rcases hk with hk | hk
  · rw [hk, balancedFacetMinimum_even]
    have hpow : (2 : ℕ) ^ (k + 1) ≤ 2 ^ (Fintype.card M + Nat.card m.Uncovered) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hp : 0 < (2 : ℕ) ^ (k + 1) := by positivity
    omega
  · rw [hk, balancedFacetMinimum_odd]
    have hpow : (2 : ℕ) ^ (k + 2) ≤ 2 ^ (Fintype.card M + Nat.card m.Uncovered) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add] at hpow
    norm_num at hpow
    have hp : 0 < (2 : ℕ) ^ k := by positivity
    omega

end IndexedMatching
end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeMinimumAlmostPerfectFaces.lean =====
section
/-! Affine variations inside matching faces give extra vertices when the pair
arcs do not connect all pairs in both directions. -/

open Set

namespace BraunBruegge

variable {V M : Type*} {G : SimpleGraph V}

theorem orientedEdgeFace_convex (G : SimpleGraph V) (root : V) (E : Set (V × V)) :
    Convex ℝ (orientedEdgeFace G root E) := by
  intro f hf g hg a b ha hb hab
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change a * f root + b * g root = 0
    rw [hf.1.1, hg.1.1, mul_zero, mul_zero, add_zero]
  · intro u v he
    have hf' := abs_le.mp (hf.1.2 he)
    have hg' := abs_le.mp (hg.1.2 he)
    apply abs_le.mpr
    change -1 ≤ a * f u + b * g u - (a * f v + b * g v) ∧
      a * f u + b * g u - (a * f v + b * g v) ≤ 1
    constructor <;> nlinarith [mul_nonneg ha (sub_nonneg.mpr hf'.1),
      mul_nonneg hb (sub_nonneg.mpr hg'.1), mul_nonneg ha (sub_nonneg.mpr hf'.2),
      mul_nonneg hb (sub_nonneg.mpr hg'.2)]
  · intro uv he
    change a * f uv.2 + b * g uv.2 - (a * f uv.1 + b * g uv.1) = 1
    calc
      _ = a * (f uv.2 - f uv.1) + b * (g uv.2 - g uv.1) := by ring
      _ = 1 := by rw [hf.2 uv he, hg.2 uv he, mul_one, mul_one, hab]

private theorem extreme_card_of_affineIndependent [Fintype V] {S : Set (V → ℝ)}
    (hC : IsCompact S) (hS : Convex ℝ S) (hN : S.Nonempty)
    (hF : (S.extremePoints ℝ).Finite) {ι : Type*} [Fintype ι] {p : ι → V → ℝ}
    (hp : ∀ i, p i ∈ S) (hI : AffineIndependent ℝ p) :
    Fintype.card ι ≤ Nat.card (S.extremePoints ℝ) := by
  classical
  let E := S.extremePoints ℝ
  let : Fintype E := hF.fintype
  let : Nonempty E := (hC.extremePoints_nonempty hN).to_subtype
  have hH : convexHull ℝ E = S :=
    (hF.isCompact_convexHull ℝ).isClosed.closure_eq ▸ closure_convexHull_extremePoints hC hS
  have hspan : vectorSpan ℝ (Set.range p) ≤ vectorSpan ℝ E := by
    rw [← direction_affineSpan ℝ (Set.range p), ← direction_affineSpan ℝ E,
      ← affineSpan_convexHull (𝕜 := ℝ) E, hH]
    apply AffineSubspace.direction_le (affineSpan_mono ℝ ?_)
    rintro _ ⟨i, rfl⟩
    exact hp i
  have h₁ := hI.card_le_finrank_succ
  have h₂ := finrank_vectorSpan_range_add_one_le ℝ ((↑) : E → V → ℝ)
  rw [Subtype.range_coe] at h₂
  rw [Nat.card_eq_fintype_card]
  exact h₁.trans ((Nat.add_le_add_right (Submodule.finrank_mono hspan) 1).trans h₂)

namespace IndexedMatching

variable (m : IndexedMatching G M)

def Strong : Prop := ∀ i j, Relation.ReflTransGen m.Arc i j

abbrev MatchFace (root : V) := orientedEdgeFace G root m.pairEdges

theorem matchFace_tight {root : V} {f : V → ℝ} (hf : f ∈ m.MatchFace root) (i : M) :
    f (m.high i) - f (m.low i) = 1 := hf.2 _ ⟨i, rfl⟩

theorem matchFace_extreme (root : V) :
    IsExtreme ℝ (polar G root) (m.MatchFace root) :=
  orientedEdgeFace_isExtreme G root m.pairEdges (by rintro _ ⟨i, rfl⟩; exact m.edge i)

private noncomputable def centered (root : V) (t : M → ℝ) (u : m.Uncovered → ℝ) : V → ℝ :=
  fun x => m.label t u x - m.label t u root

private theorem centered_mem_matchFace (root : V) (t : M → ℝ) (u : m.Uncovered → ℝ)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1 / 4) (hu : ∀ v, 1 / 2 ≤ u v ∧ u v ≤ 3 / 4)
    (ha : ∀ i j, m.Arc i j → t i ≤ t j) : m.centered root t u ∈ m.MatchFace root := by
  have hd (x y : V) : m.centered root t u x - m.centered root t u y = m.label t u x - m.label t u y := by
    unfold centered
    ring
  refine ⟨⟨by simp [centered], ?_⟩, ?_⟩
  · intro x y he
    obtain ⟨i, rfl⟩ := m.endpointsEquiv.surjective x
    obtain ⟨j, rfl⟩ := m.endpointsEquiv.surjective y
    rcases i with i | p <;> rcases j with j | q
    · cases i with
      | inl i =>
        cases j with
        | inl j =>
          change |m.centered root t u (m.low i) - m.centered root t u (m.low j)| ≤ 1
          rw [hd, label_low, label_low]
          exact abs_le.mpr ⟨by linarith [(ht i).1, (ht j).2], by linarith [(ht i).2, (ht j).1]⟩
        | inr j =>
          change |m.centered root t u (m.low i) - m.centered root t u (m.high j)| ≤ 1
          rw [hd, label_low, label_high]
          exact abs_le.mpr ⟨by linarith [ha j i he.symm], by linarith [(ht i).2, (ht j).1]⟩
      | inr i =>
        cases j with
        | inl j =>
          change |m.centered root t u (m.high i) - m.centered root t u (m.low j)| ≤ 1
          rw [hd, label_high, label_low]
          exact abs_le.mpr ⟨by linarith [(ht i).1, (ht j).2], by linarith [ha i j he]⟩
        | inr j =>
          change |m.centered root t u (m.high i) - m.centered root t u (m.high j)| ≤ 1
          rw [hd, label_high, label_high]
          exact abs_le.mpr ⟨by linarith [(ht i).1, (ht j).2], by linarith [(ht i).2, (ht j).1]⟩
    · cases i with
      | inl i =>
        change |m.centered root t u (m.low i) - m.centered root t u q.val| ≤ 1
        rw [hd, label_low, label_uncovered]
        exact abs_le.mpr ⟨by linarith [(ht i).1, (hu q).2], by linarith [(ht i).2, (hu q).1]⟩
      | inr i =>
        change |m.centered root t u (m.high i) - m.centered root t u q.val| ≤ 1
        rw [hd, label_high, label_uncovered]
        exact abs_le.mpr ⟨by linarith [(ht i).1, (hu q).2], by linarith [(ht i).2, (hu q).1]⟩
    · cases j with
      | inl j =>
        change |m.centered root t u p.val - m.centered root t u (m.low j)| ≤ 1
        rw [hd, label_uncovered, label_low]
        exact abs_le.mpr ⟨by linarith [(hu p).1, (ht j).2], by linarith [(hu p).2, (ht j).1]⟩
      | inr j =>
        change |m.centered root t u p.val - m.centered root t u (m.high j)| ≤ 1
        rw [hd, label_uncovered, label_high]
        exact abs_le.mpr ⟨by linarith [(hu p).1, (ht j).2], by linarith [(hu p).2, (ht j).1]⟩
    · change |m.centered root t u p.val - m.centered root t u q.val| ≤ 1
      rw [hd, label_uncovered, label_uncovered]
      exact abs_le.mpr ⟨by linarith [(hu p).1, (hu q).2], by linarith [(hu p).2, (hu q).1]⟩
  · rintro _ ⟨i, rfl⟩
    rw [hd, label_high, label_low, add_sub_cancel_left]

private theorem matchFace_minimum_of_points [Fintype V] (hG : G.Connected) (root : V)
    {ι : Type*} [Fintype ι] [Nonempty ι] {p : ι → V → ℝ}
    (hp : ∀ i, p i ∈ m.MatchFace root) (hi : AffineIndependent ℝ p) :
    Fintype.card ι ≤ Nat.card ((m.MatchFace root).extremePoints ℝ) := by
  classical
  have he := m.matchFace_extreme root
  have hF : (polar G root).extremePoints ℝ |>.Finite := finite_polar_vertices hG root
  apply extreme_card_of_affineIndependent
    ((polar_isCompact hG root).of_isClosed_subset (orientedEdgeFace_isClosed G root _) he.subset)
    (orientedEdgeFace_convex G root _) ⟨p (Classical.choice ‹Nonempty ι›), hp _⟩
    (hF.subset he.extremePoints_subset_extremePoints) hp hi

private theorem centered_low_difference (root : V) (t : M → ℝ) (u : m.Uncovered → ℝ) (i j : M) :
    m.centered root t u (m.low i) - m.centered root t u (m.low j) = t i - t j := by
  simp only [centered, label_low]
  ring

private theorem centered_uncovered_difference (root : V) (t : M → ℝ) (u : m.Uncovered → ℝ)
    (v : m.Uncovered) (i : M) :
    m.centered root t u v.val - m.centered root t u (m.low i) = u v - t i := by
  simp only [centered, label_uncovered, label_low]
  ring

private theorem exists_nonconstant_quarter_shift (h : ¬m.Strong) :
    ∃ (t : M → ℝ) (i j : M), t i ≠ t j ∧ (∀ k, 0 ≤ t k ∧ t k ≤ 1 / 4) ∧
      (∀ k l, m.Arc k l → t k ≤ t l) := by
  classical
  unfold Strong at h
  push Not at h
  obtain ⟨i, j, hij⟩ := h
  let t (k : M) : ℝ := if Relation.ReflTransGen m.Arc i k then 1 / 4 else 0
  refine ⟨t, i, j, by norm_num [t, Relation.ReflTransGen.refl, hij], ?_, ?_⟩
  · intro k
    unfold t
    split_ifs <;> norm_num
  · intro k l e
    by_cases hk : Relation.ReflTransGen m.Arc i k
    · have hl := hk.tail e
      simp [t, hk, hl]
    · simp [t, hk]
      split_ifs <;> norm_num

noncomputable def matchFaceVertexLower (r : ℕ) : ℕ := by
  classical
  exact 1 + r + if m.Strong then 0 else 1

theorem matchFaceVertexLower_le_card [Fintype V] [Nonempty M] (hG : G.Connected) (root : V)
    (hr : Nat.card m.Uncovered ≤ 1) :
    m.matchFaceVertexLower (Nat.card m.Uncovered) ≤ Nat.card ((m.MatchFace root).extremePoints ℝ) := by
  classical
  let t₀ : M → ℝ := fun _ => 0
  let u₀ : m.Uncovered → ℝ := fun _ => 1 / 2
  let u₁ : m.Uncovered → ℝ := fun _ => 3 / 4
  let f := m.centered root t₀ u₀
  let g := m.centered root t₀ u₁
  have hf : f ∈ m.MatchFace root := m.centered_mem_matchFace root t₀ u₀
    (by intro i; norm_num [t₀]) (by intro v; norm_num [u₀]) (by intros; rfl)
  have hg : g ∈ m.MatchFace root := m.centered_mem_matchFace root t₀ u₁
    (by intro i; norm_num [t₀]) (by intro v; norm_num [u₁]) (by intros; rfl)
  have hfg (v : m.Uncovered) : f ≠ g := by
    intro e
    let i : M := Classical.choice ‹Nonempty M›
    have e₀ := m.centered_uncovered_difference root t₀ u₀ v i
    have e₁ := m.centered_uncovered_difference root t₀ u₁ v i
    change f v.val - f (m.low i) = u₀ v - t₀ i at e₀
    change g v.val - g (m.low i) = u₁ v - t₀ i at e₁
    rw [e] at e₀
    norm_num [u₀, u₁, t₀] at e₀ e₁
    linarith
  have hone : Nat.card m.Uncovered = 0 ∨ Nat.card m.Uncovered = 1 := by omega
  by_cases hs : m.Strong
  · rcases hone with h0 | h1
    · simp only [matchFaceVertexLower, h0, hs, ite_true, add_zero]
      let p : Fin 1 → V → ℝ := fun _ => f
      simpa using m.matchFace_minimum_of_points hG root (p := p) (fun _ => hf)
        (affineIndependent_of_subsingleton ℝ p)
    · have hu := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card m.Uncovered)).1
      obtain ⟨v⟩ := hu
      simpa only [Fintype.card_fin, matchFaceVertexLower, h1, hs, ite_true, ite_false] using m.matchFace_minimum_of_points hG root
        (p := ![f, g]) (by intro k; fin_cases k <;> first | exact hf | exact hg)
        (affineIndependent_of_ne ℝ (hfg v))
  · obtain ⟨t, i, j, hij, ht, ha⟩ := m.exists_nonconstant_quarter_shift hs
    let q := m.centered root t u₀
    have hq : q ∈ m.MatchFace root :=
      m.centered_mem_matchFace root t u₀ ht (by intro v; norm_num [u₀]) ha
    let L : (V → ℝ) →ₗ[ℝ] ℝ :=
      (LinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) (m.low i)) - LinearMap.proj (m.low j)
    have hfL : L f = 0 := by
      change f (m.low i) - f (m.low j) = 0
      rw [m.centered_low_difference root t₀ u₀]
      simp [t₀]
    have hgL : L g = 0 := by
      change g (m.low i) - g (m.low j) = 0
      rw [m.centered_low_difference root t₀ u₁]
      simp [t₀]
    have hqL : L q ≠ 0 := by
      change q (m.low i) - q (m.low j) ≠ 0
      rw [m.centered_low_difference root t u₀]
      exact sub_ne_zero.mpr hij
    rcases hone with h0 | h1
    · have he : f ≠ q := fun h => hqL (h ▸ hfL)
      simpa only [Fintype.card_fin, matchFaceVertexLower, h0, hs, ite_true, ite_false] using m.matchFace_minimum_of_points hG root
        (p := ![f, q]) (by intro k; fin_cases k <;> first | exact hf | exact hq)
        (affineIndependent_of_ne ℝ he)
    · obtain ⟨v⟩ := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card m.Uncovered)).1
      have hi : AffineIndependent ℝ ![f, g, q] :=
        affineIndependent_of_ne_of_mem_of_mem_of_notMem (s := L.ker.toAffineSubspace)
          (hfg v) (LinearMap.mem_ker.mpr hfL) (LinearMap.mem_ker.mpr hgL)
          (fun h => hqL (LinearMap.mem_ker.mp h))
      simpa only [Fintype.card_fin, matchFaceVertexLower, h1, hs, ite_true, ite_false] using m.matchFace_minimum_of_points hG root
        (p := ![f, g, q]) (by intro k; fin_cases k <;> first | exact hf | exact hg | exact hq) hi

end IndexedMatching
end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeMinimumCrossing.lean =====
section
/-! Strong connectivity of the matching arcs keeps the crossing graph of the
matched vertices connected after any one endpoint is deleted. -/

open Set

namespace BraunBruegge

variable {V M : Type*} {G : SimpleGraph V}

def crossingGraph (G : SimpleGraph V) (b : V → Bool) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ b u ≠ b v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

noncomputable def binaryValue (b : Bool) : ℝ := if b then 1 else 0

noncomputable def binaryPotential (root : V) (b : V → Bool) : V → ℝ :=
  fun v => binaryValue (b v) - binaryValue (b root)

theorem binaryPotential_diff (root : V) (b : V → Bool) (u v : V) :
    binaryPotential root b u - binaryPotential root b v = binaryValue (b u) - binaryValue (b v) := by
  unfold binaryPotential
  ring

theorem tightGraph_binaryPotential (G : SimpleGraph V) (root : V) (b : V → Bool) :
    tightGraph G (binaryPotential root b) = crossingGraph G b := by
  ext u v
  change (_ ∧ |_| = 1) ↔ _ ∧ b u ≠ b v
  rw [binaryPotential_diff]
  cases b u <;> cases b v <;> simp [binaryValue]

theorem binaryPotential_vertex [Fintype V] (root : V) (b : V → Bool)
    (h : (crossingGraph G b).Connected) : binaryPotential root b ∈ (polar G root).extremePoints ℝ := by
  apply mem_extreme_polar_iff.mpr
  refine ⟨⟨by simp [binaryPotential], ?_⟩, by rwa [tightGraph_binaryPotential]⟩
  intro u v _
  rw [binaryPotential_diff]
  cases hu : b u <;> cases hv : b v <;> norm_num [binaryValue, hu, hv]

theorem binaryPotential_injective_of_nonconstant {root : V} {a b : V → Bool}
    (ha : ∃ u v, a u ≠ a v) (h : binaryPotential root a = binaryPotential root b) : a = b := by
  obtain ⟨u, v, hn⟩ := ha
  have hd (x y : V) : binaryValue (a x) - binaryValue (a y) = binaryValue (b x) - binaryValue (b y) := by
    rw [← binaryPotential_diff root a, ← binaryPotential_diff root b, h]
  have he := hd u v
  have ha₀ : a u = b u := by
    revert he hn
    cases a u <;> cases a v <;> cases b u <;> cases b v <;> norm_num [binaryValue]
  funext x
  have hx := hd x u
  rw [ha₀, sub_left_inj] at hx
  revert hx
  cases a x <;> cases b x <;> norm_num [binaryValue]

namespace IndexedMatching

variable (m : IndexedMatching G M)

def endpointIndex : M ⊕ M → M := Sum.elim id id

def endpointSide : M ⊕ M → Bool := Sum.elim (fun _ => false) (fun _ => true)

def oppositeEndpoint : M ⊕ M → M ⊕ M := Sum.elim Sum.inr Sum.inl

@[simp] theorem oppositeEndpoint_index (t : M ⊕ M) : endpointIndex (oppositeEndpoint t) = endpointIndex t := by
  cases t <;> rfl

@[simp] theorem oppositeEndpoint_ne (t : M ⊕ M) : oppositeEndpoint t ≠ t := by
  cases t <;> simp [oppositeEndpoint]

def AgreesOutside (b : V → Bool) (s : M ⊕ M) : Prop :=
  ∀ t : M ⊕ M, t ≠ s → b (m.endpoints t) = endpointSide t

private theorem reaches_low_after_high_deleted {H : SimpleGraph V} {i j : M}
    (h : Relation.ReflTransGen m.Arc j i)
    (hp : ∀ k, k ≠ i → H.Adj (m.low k) (m.high k))
    (he : ∀ k l, k ≠ i → m.Arc k l → H.Adj (m.high k) (m.low l)) :
    H.Reachable (m.low j) (m.low i) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact SimpleGraph.Reachable.refl _
  | @head j k e _ ih =>
    by_cases hj : j = i
    · subst j
      exact SimpleGraph.Reachable.refl _
    · exact (hp j hj).reachable.trans ((he j k hj e).reachable.trans ih)

private theorem reaches_high_after_low_deleted {H : SimpleGraph V} {i j : M}
    (h : Relation.ReflTransGen m.Arc i j)
    (hp : ∀ k, k ≠ i → H.Adj (m.low k) (m.high k))
    (he : ∀ k l, l ≠ i → m.Arc k l → H.Adj (m.high k) (m.low l)) :
    H.Reachable (m.high i) (m.high j) := by
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail k l _ e ih =>
    by_cases hl : l = i
    · subst l
      exact SimpleGraph.Reachable.refl _
    · exact ih.trans ((he k l hl e).reachable.trans (hp l hl).reachable)

theorem reaches_opposite_of_agreesOutside (hs : m.Strong) {s : M ⊕ M} {b : V → Bool}
    (hb : m.AgreesOutside b s) (t : M ⊕ M) (ht : t ≠ s) :
    (crossingGraph G b).Reachable (m.endpoints t) (m.endpoints (oppositeEndpoint s)) := by
  cases s with
  | inl i =>
    have hh (k : M) : b (m.high k) = true := hb (.inr k) (by simp)
    have hl (k : M) (hk : k ≠ i) : b (m.low k) = false := hb (.inl k) (by simpa)
    have hp (k : M) (hk : k ≠ i) : (crossingGraph G b).Adj (m.low k) (m.high k) :=
      ⟨m.edge k, by rw [hl k hk, hh]; decide⟩
    have he (k l : M) (hl' : l ≠ i) (e : m.Arc k l) :
        (crossingGraph G b).Adj (m.high k) (m.low l) := ⟨e, by rw [hh, hl l hl']; decide⟩
    have h (j : M) := (m.reaches_high_after_low_deleted (hs i j) hp he).symm
    cases t with
    | inl j => exact (hp j (by simpa using ht)).reachable.trans (h j)
    | inr j => exact h j
  | inr i =>
    have hl (k : M) : b (m.low k) = false := hb (.inl k) (by simp)
    have hh (k : M) (hk : k ≠ i) : b (m.high k) = true := hb (.inr k) (by simpa)
    have hp (k : M) (hk : k ≠ i) : (crossingGraph G b).Adj (m.low k) (m.high k) :=
      ⟨m.edge k, by rw [hl, hh k hk]; decide⟩
    have he (k l : M) (hk : k ≠ i) (e : m.Arc k l) :
        (crossingGraph G b).Adj (m.high k) (m.low l) := ⟨e, by rw [hh k hk, hl]; decide⟩
    have h (j : M) := m.reaches_low_after_high_deleted (hs j i) hp he
    cases t with
    | inl j => exact h j
    | inr j => exact (hp j (by simpa using ht)).symm.reachable.trans (h j)

end IndexedMatching
end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeMinimumRecovery.lean =====
section
/-! A strong matching orientation in a nonbipartite graph has two ways to
flip one endpoint and still obtain a connected binary crossing graph. -/

open Set

namespace BraunBruegge

variable {V M : Type*} {G : SimpleGraph V}

namespace IndexedMatching

variable (m : IndexedMatching G M)

structure RecoveryColor (s : M ⊕ M) where
  color : V → Bool
  agrees : m.AgreesOutside color s
  flips : color (m.endpoints s) ≠ endpointSide s
  connected : (crossingGraph G color).Connected

private noncomputable def putColors (a : M ⊕ M → Bool) (b : m.Uncovered → Bool) : V → Bool :=
  Sum.elim a b ∘ m.endpointsEquiv.symm

@[simp] private theorem putColors_endpoint (a : M ⊕ M → Bool) (b : m.Uncovered → Bool)
    (t : M ⊕ M) : m.putColors a b (m.endpoints t) = a t := by
  rw [← m.endpointsEquiv_inl t]
  simp only [putColors, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]

@[simp] private theorem putColors_uncovered (a : M ⊕ M → Bool) (b : m.Uncovered → Bool)
    (u : m.Uncovered) : m.putColors a b u.val = b u := by
  rw [← m.endpointsEquiv_inr u]
  simp only [putColors, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]

private noncomputable def flippedSide (s : M ⊕ M) (t : M ⊕ M) : Bool := by
  classical
  exact if t = s then !endpointSide t else endpointSide t

private theorem agrees_putColors_flipped (s : M ⊕ M) (b : m.Uncovered → Bool) :
    m.AgreesOutside (m.putColors (flippedSide s) b) s := by
  intro t ht
  simp [flippedSide, ht]

private theorem flips_putColors_flipped (s : M ⊕ M) (b : m.Uncovered → Bool) :
    m.putColors (flippedSide s) b (m.endpoints s) ≠ endpointSide s := by
  rw [putColors_endpoint]
  cases h : endpointSide s <;> simp [flippedSide, h]

private theorem connected_of_reaches_survivor (hs : m.Strong) {s : M ⊕ M} {b : V → Bool}
    (hb : m.AgreesOutside b s)
    (he : (crossingGraph G b).Reachable (m.endpoints s) (m.endpoints (oppositeEndpoint s)))
    (hu : ∀ u : m.Uncovered, ∃ t, (crossingGraph G b).Adj u.val (m.endpoints t)) :
    (crossingGraph G b).Connected := by
  classical
  have hr (t : M ⊕ M) : (crossingGraph G b).Reachable (m.endpoints t) (m.endpoints (oppositeEndpoint s)) := by
    by_cases h : t = s
    · simpa only [h] using he
    · exact m.reaches_opposite_of_agreesOutside hs hb t h
  have hreach (v : V) : (crossingGraph G b).Reachable v (m.endpoints (oppositeEndpoint s)) := by
    obtain ⟨(t | u), rfl⟩ := m.endpointsEquiv.surjective v
    · exact hr t
    · obtain ⟨t, ht⟩ := hu u
      exact ht.reachable.trans (hr t)
  let : Nonempty V := ⟨m.endpoints s⟩
  exact ⟨fun v w => (hreach v).trans (hreach w).symm⟩

private noncomputable def matchedNeighbor [Fintype M] [Nontrivial V]
    (hm : m.IsMaximum) (hG : G.Connected) (u : m.Uncovered) : M ⊕ M :=
  (m.exists_matched_neighbor hm hG u).choose

private theorem matchedNeighbor_adj [Fintype M] [Nontrivial V]
    (hm : m.IsMaximum) (hG : G.Connected) (u : m.Uncovered) :
    G.Adj u.val (m.endpoints (m.matchedNeighbor hm hG u)) :=
  (m.exists_matched_neighbor hm hG u).choose_spec

private theorem recover_from_same_side_edge [Fintype M] [Nontrivial V]
    (hm : m.IsMaximum) (hG : G.Connected) (hs : m.Strong) {s t : M ⊕ M}
    (he : G.Adj (m.endpoints s) (m.endpoints t)) (hc : endpointSide s = endpointSide t) :
    Nonempty (m.RecoveryColor s) := by
  have hne : t ≠ s := fun h => he.ne (congrArg m.endpoints h.symm)
  let c (u : m.Uncovered) : Bool := !flippedSide s (m.matchedNeighbor hm hG u)
  let b := m.putColors (flippedSide s) c
  have ha : m.AgreesOutside b s := m.agrees_putColors_flipped s c
  have hf : b (m.endpoints s) ≠ endpointSide s := m.flips_putColors_flipped s c
  have ht : (crossingGraph G b).Adj (m.endpoints s) (m.endpoints t) :=
    ⟨he, by
      rw [ha t hne, ← hc]
      exact hf⟩
  refine ⟨⟨b, ha, hf, m.connected_of_reaches_survivor hs ha
    (ht.reachable.trans (m.reaches_opposite_of_agreesOutside hs ha t hne)) ?_⟩⟩
  intro u
  refine ⟨m.matchedNeighbor hm hG u, m.matchedNeighbor_adj hm hG u, ?_⟩
  change m.putColors (flippedSide s) c u.val ≠ m.putColors (flippedSide s) c (m.endpoints _)
  simp only [putColors_endpoint, putColors_uncovered, c]
  cases flippedSide s (m.matchedNeighbor hm hG u) <;> decide

private theorem exists_uncovered_both_sides [Fintype M] (hm : m.IsMaximum)
    (hG : ¬G.IsBipartite)
    (ha : ∀ s t : M ⊕ M, G.Adj (m.endpoints s) (m.endpoints t) → endpointSide s ≠ endpointSide t) :
    ∃ u : m.Uncovered, ∀ c : Bool, ∃ t : M ⊕ M, G.Adj u.val (m.endpoints t) ∧ endpointSide t = c := by
  classical
  by_contra! hn
  let c (u : m.Uncovered) : Bool := (hn u).choose
  have hc (u : m.Uncovered) (t : M ⊕ M) (he : G.Adj u.val (m.endpoints t)) : endpointSide t ≠ c u :=
    (hn u).choose_spec t he
  let b := m.putColors endpointSide c
  apply hG
  refine ⟨finTwoEquiv.symm ∘ b, fun {v w} e eq => ?_⟩
  have heb : b v = b w := finTwoEquiv.symm.injective eq
  obtain ⟨(s | u), rfl⟩ := m.endpointsEquiv.surjective v <;>
    obtain ⟨(t | z), rfl⟩ := m.endpointsEquiv.surjective w
  · exact ha s t e (by simpa [b] using heb)
  · exact hc z s e.symm (by simpa [b] using heb)
  · exact hc u t e (by simpa [b] using heb.symm)
  · exact unmatched_independent m hm u.property z.property e

private theorem recover_from_uncovered [Fintype M] [Nontrivial V]
    (hm : m.IsMaximum) (hG : G.Connected) (hs : m.Strong) (u : m.Uncovered) {s t : M ⊕ M}
    (h₁ : G.Adj u.val (m.endpoints s)) (h₂ : G.Adj u.val (m.endpoints t))
    (hc : endpointSide t ≠ endpointSide s) : Nonempty (m.RecoveryColor s) := by
  classical
  have hne : t ≠ s := fun e => hc (congrArg endpointSide e)
  let c (w : m.Uncovered) : Bool := if w = u then endpointSide s else !flippedSide s (m.matchedNeighbor hm hG w)
  let b := m.putColors (flippedSide s) c
  have ha : m.AgreesOutside b s := m.agrees_putColors_flipped s c
  have hf : b (m.endpoints s) ≠ endpointSide s := m.flips_putColors_flipped s c
  have hu : b u.val = endpointSide s := by simp [b, c]
  have hsu : (crossingGraph G b).Adj (m.endpoints s) u.val := ⟨h₁.symm, hu.symm ▸ hf⟩
  have hut : (crossingGraph G b).Adj u.val (m.endpoints t) := ⟨h₂, by
    rw [hu, ha t hne]
    exact hc.symm⟩
  have hreach := hsu.reachable.trans (hut.reachable.trans (m.reaches_opposite_of_agreesOutside hs ha t hne))
  refine ⟨⟨b, ha, hf, m.connected_of_reaches_survivor hs ha hreach ?_⟩⟩
  intro w
  by_cases hw : w = u
  · subst w
    exact ⟨t, hut⟩
  · refine ⟨m.matchedNeighbor hm hG w, m.matchedNeighbor_adj hm hG w, ?_⟩
    change m.putColors (flippedSide s) c w.val ≠ m.putColors (flippedSide s) c (m.endpoints _)
    simp only [putColors_endpoint, putColors_uncovered, c, hw, ite_false]
    cases flippedSide s (m.matchedNeighbor hm hG w) <;> decide

theorem exists_two_recovery_colors [Fintype M] [Nontrivial V]
    (hm : m.IsMaximum) (hG : G.Connected) (hn : ¬G.IsBipartite) (hs : m.Strong) :
    ∃ s t : M ⊕ M, s ≠ t ∧ Nonempty (m.RecoveryColor s) ∧ Nonempty (m.RecoveryColor t) := by
  classical
  by_cases he : ∃ s t : M ⊕ M, G.Adj (m.endpoints s) (m.endpoints t) ∧ endpointSide s = endpointSide t
  · obtain ⟨s, t, h, hc⟩ := he
    exact ⟨s, t, fun e => h.ne (congrArg m.endpoints e),
      m.recover_from_same_side_edge hm hG hs h hc, m.recover_from_same_side_edge hm hG hs h.symm hc.symm⟩
  · push Not at he
    obtain ⟨u, hu⟩ := m.exists_uncovered_both_sides hm hn he
    obtain ⟨s, h₁, e₁⟩ := hu false
    obtain ⟨t, h₂, e₂⟩ := hu true
    have hc : endpointSide s ≠ endpointSide t := by rw [e₁, e₂]; decide
    exact ⟨s, t, fun e => hc (congrArg endpointSide e),
      m.recover_from_uncovered hm hG hs u h₁ h₂ hc.symm, m.recover_from_uncovered hm hG hs u h₂ h₁ hc⟩

end IndexedMatching
end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeMinimumRecoveryCount.lean =====
section
/-! An outside vertex produced by a flip has a unique unsplit pair. Specifying
which endpoint of that pair was flipped determines the original orientation. -/

open Set

namespace BraunBruegge

variable {V M : Type*} {G : SimpleGraph V}

namespace IndexedMatching

variable (m : IndexedMatching G M)

abbrev StrongOrientation := {d : M → Bool // (m.orient d).Strong}

abbrev InsideVertex (root : V) :=
  {p : (polar G root).extremePoints ℝ // ∃ d : M → Bool, p.val ∈ (m.orient d).MatchFace root}

abbrev OutsideVertex (root : V) :=
  {p : (polar G root).extremePoints ℝ // ¬∃ d : M → Bool, p.val ∈ (m.orient d).MatchFace root}

private theorem eq_of_ne_bool {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

private theorem unsplit_iff {s : M ⊕ M} (q : m.RecoveryColor s) (i : M) :
    q.color (m.low i) = q.color (m.high i) ↔ i = endpointIndex s := by
  cases s with
  | inl j =>
    have hh : q.color (m.high i) = true := q.agrees (.inr i) (by simp)
    have hf : q.color (m.low j) = true := eq_of_ne_bool q.flips
    rw [hh]
    change _ ↔ i = j
    by_cases he : i = j
    · subst i
      simp [hf]
    · have hl : q.color (m.low i) = false := q.agrees (.inl i) (by simpa)
      simp [hl, he]
  | inr j =>
    have hl : q.color (m.low i) = false := q.agrees (.inl i) (by simp)
    have hf : q.color (m.high j) = false := eq_of_ne_bool q.flips
    rw [hl]
    change _ ↔ i = j
    by_cases he : i = j
    · subst i
      simp [hf]
    · have hh : q.color (m.high i) = true := q.agrees (.inr i) (by simpa)
      simp [hh, he]

private theorem unsplit_orient_iff (d : M → Bool) (b : V → Bool) (i : M) :
    b ((m.orient d).low i) = b ((m.orient d).high i) ↔ b (m.low i) = b (m.high i) := by
  cases he : d i
  · simpa [orient, low, high, swapEnds, he] using
      (eq_comm (a := b (m.endpoints (.inr i))) (b := b (m.endpoints (.inl i))))
  · simp [orient, low, high, swapEnds, he]

private theorem endpointIndex_swapEnds (d : M → Bool) (s : M ⊕ M) :
    endpointIndex (swapEnds d s) = endpointIndex s := by
  cases s with | inl i | inr i => cases he : d i <;> simp [swapEnds, he, endpointIndex]

private theorem endpoint_eq_of_side_and_index {s t : M ⊕ M}
    (hi : endpointIndex s = endpointIndex t) (hs : endpointSide s = endpointSide t) : s = t := by
  cases s <;> cases t <;> simp_all [endpointIndex, endpointSide]

private noncomputable def flipAt (v : V) (b : V → Bool) (w : V) : Bool := by
  classical
  exact if w = v then !b w else b w

private theorem flipAt_recovery (d : M → Bool) {s : M ⊕ M} (q : (m.orient d).RecoveryColor s)
    (i : M) : flipAt (m.endpoints (swapEnds d s)) q.color (m.low i) = !d i := by
  classical
  have h (t : M ⊕ M) : flipAt (m.endpoints (swapEnds d s)) q.color ((m.orient d).endpoints t) = endpointSide t := by
    by_cases hts : t = s
    · subst t
      have hf := eq_of_ne_bool q.flips
      change q.color (m.endpoints (swapEnds d s)) = !endpointSide s at hf
      change flipAt (m.endpoints (swapEnds d s)) q.color (m.endpoints (swapEnds d s)) = _
      simp [flipAt, hf]
    · have hn : (m.orient d).endpoints t ≠ m.endpoints (swapEnds d s) :=
        fun e => hts ((m.orient d).endpoints.injective e)
      exact (by simpa only [flipAt, hn, ite_false] using q.agrees t hts)
  cases he : d i
  · simpa [orient, swapEnds, he, low, endpointSide] using h (.inr i)
  · simpa [orient, swapEnds, he, low, endpointSide] using h (.inl i)

private theorem recovery_original_endpoint_eq {a b : M → Bool} {s t : M ⊕ M}
    (p : (m.orient a).RecoveryColor s) (q : (m.orient b).RecoveryColor t)
    (h : p.color = q.color) (he : endpointSide (swapEnds a s) = endpointSide (swapEnds b t)) :
    swapEnds a s = swapEnds b t := by
  apply endpoint_eq_of_side_and_index _ he
  rw [endpointIndex_swapEnds, endpointIndex_swapEnds]
  have hp := (m.orient a).unsplit_iff p (endpointIndex s)
  have hq := (m.orient b).unsplit_iff q (endpointIndex s)
  rw [m.unsplit_orient_iff a, h] at hp
  rw [m.unsplit_orient_iff b] at hq
  exact hq.mp (hp.mpr rfl)

private theorem recovery_orientation_eq {a b : M → Bool} {s t : M ⊕ M}
    (p : (m.orient a).RecoveryColor s) (q : (m.orient b).RecoveryColor t)
    (h : p.color = q.color) (he : swapEnds a s = swapEnds b t) : a = b := by
  funext i
  have hp := m.flipAt_recovery a p i
  have hq := m.flipAt_recovery b q i
  rw [h, he] at hp
  simpa using congrArg Bool.not (hp.symm.trans hq)

private theorem recovery_outside {d : M → Bool} {s : M ⊕ M} (q : (m.orient d).RecoveryColor s)
    (root : V) : ¬∃ a : M → Bool, binaryPotential root q.color ∈ (m.orient a).MatchFace root := by
  rintro ⟨a, ha⟩
  let i := endpointIndex s
  have hb := ((m.orient d).unsplit_iff q i).mpr rfl
  rw [m.unsplit_orient_iff d, ← m.unsplit_orient_iff a] at hb
  have h := (m.orient a).matchFace_tight ha i
  rw [binaryPotential_diff, hb, sub_self] at h
  norm_num at h

private theorem exists_indexed_recoveries [Fintype M] [Nontrivial V]
    (hm : m.IsMaximum) (hG : G.Connected) (hn : ¬G.IsBipartite) (hs : m.Strong) :
    ∃ s : Fin 2 ↪ M ⊕ M, ∀ k : Fin 2, Nonempty (m.RecoveryColor (s k)) := by
  obtain ⟨s, t, hst, hs₀, ht₀⟩ := m.exists_two_recovery_colors hm hG hn hs
  let f : Fin 2 ↪ M ⊕ M := ⟨![s, t], by
    intro i j e
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hst e).elim
    · exact (hst e.symm).elim
    · rfl⟩
  exact ⟨f, by intro k; fin_cases k <;> first | exact hs₀ | exact ht₀⟩

theorem strongOrientations_le_outside [Fintype V] [Fintype M] [Nontrivial V]
    (hm : m.IsMaximum) (hG : G.Connected) (hn : ¬G.IsBipartite) (root : V) :
    Nat.card m.StrongOrientation ≤ Nat.card (m.OutsideVertex root) := by
  classical
  let : Finite ((polar G root).extremePoints ℝ) := finite_polar_vertices hG root
  have h (d : m.StrongOrientation) := (m.orient d.val).exists_indexed_recoveries hm hG hn d.property
  let s (d : m.StrongOrientation) := (h d).choose
  let q (d : m.StrongOrientation) (k : Fin 2) : (m.orient d.val).RecoveryColor (s d k) :=
    Classical.choice ((h d).choose_spec k)
  let f (dk : m.StrongOrientation × Fin 2) : m.OutsideVertex root × Bool :=
    let r := q dk.1 dk.2
    (⟨⟨binaryPotential root r.color, binaryPotential_vertex root r.color r.connected⟩, m.recovery_outside r root⟩,
      endpointSide (swapEnds dk.1.val (s dk.1 dk.2)))
  have hi : Function.Injective f := by
    rintro ⟨a, i⟩ ⟨b, j⟩ e
    have hf : binaryPotential root (q a i).color = binaryPotential root (q b j).color :=
      congrArg (fun z => z.1.val.val) e
    obtain ⟨v, hv⟩ := (q a i).connected.preconnected.exists_adj_of_nontrivial root
    have hcolor := binaryPotential_injective_of_nonconstant ⟨root, v, hv.2⟩ hf
    have hside : endpointSide (swapEnds a.val (s a i)) = endpointSide (swapEnds b.val (s b j)) :=
      congrArg Prod.snd e
    have he := m.recovery_original_endpoint_eq (q a i) (q b j) hcolor hside
    have hd : a = b := Subtype.ext (m.recovery_orientation_eq (q a i) (q b j) hcolor he)
    subst b
    have hj : i = j := (s a).injective ((swapEnds a.val).injective he)
    subst j
    rfl
  have hc := Nat.card_le_card_of_injective f hi
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, show Nat.card Bool = 2 by simp] at hc
  omega

end IndexedMatching
end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeMinimumNonbipartite.lean =====
section
/-! Matching-face vertices and the vertices recovered by a single flip give
strictly more facets than the balanced minimum in a nonbipartite graph. -/

open Set

namespace BraunBruegge

variable {V M : Type*} {G : SimpleGraph V}

namespace IndexedMatching

variable (m : IndexedMatching G M)

private theorem sum_matchFaceVertexLower_le_inside [Fintype V] [Fintype M] [DecidableEq M] [Nonempty M]
    (hG : G.Connected) (root : V) (hr : Nat.card m.Uncovered ≤ 1) :
    (∑ d : M → Bool, (m.orient d).matchFaceVertexLower (Nat.card m.Uncovered)) ≤
      Nat.card (m.InsideVertex root) := by
  classical
  let P := (polar G root).extremePoints ℝ
  let : Finite P := finite_polar_vertices hG root
  let Q (d : M → Bool) := ((m.orient d).MatchFace root).extremePoints ℝ
  have hsub (d : M → Bool) : Q d ⊆ P := ((m.orient d).matchFace_extreme root).extremePoints_subset_extremePoints
  let finiteQ (d : M → Bool) : Finite (Q d) :=
    Finite.of_injective (Set.inclusion (hsub d)) (Set.inclusion_injective _)
  let fintypeQ (d : M → Bool) : Fintype (Q d) := @Fintype.ofFinite _ (finiteQ d)
  let number (d : M → Bool) := (m.orient d).matchFaceVertexLower (Nat.card m.Uncovered)
  have h (d : M → Bool) : number d ≤ @Fintype.card (Q d) (fintypeQ d) := by
    have hr' := Nat.card_congr (m.uncoveredOrientEquiv d)
    rw [← Nat.card_eq_fintype_card]
    change (m.orient d).matchFaceVertexLower (Nat.card m.Uncovered) ≤ Nat.card (Q d)
    rw [← hr']
    exact (m.orient d).matchFaceVertexLower_le_card hG root (hr'.symm ▸ hr)
  let pick (d : M → Bool) : Fin (number d) ↪ Q d := by
    let : Fintype (Q d) := fintypeQ d
    exact (Fin.castLEEmb (h d)).trans (Fintype.equivFin (Q d)).symm.toEmbedding
  let toInside (p : Σ d : M → Bool, Fin (number d)) : m.InsideVertex root :=
    let v := pick p.1 p.2
    ⟨⟨v.val, hsub p.1 v.property⟩, ⟨p.1, v.property.1⟩⟩
  have hi : Function.Injective toInside := by
    rintro ⟨d, i⟩ ⟨e, j⟩ he
    have hp : (pick d i).val = (pick e j).val := congrArg (fun v => v.val.val) he
    have hpe : (pick d i).val ∈ (m.orient e).MatchFace root := hp.symm ▸ (pick e j).property.1
    have hd : d = e := m.orientations_eq_of_pair_tight
      ((m.orient d).matchFace_tight (pick d i).property.1)
      ((m.orient e).matchFace_tight hpe)
    subst e
    have hje : i = j := (pick d).injective (Subtype.ext hp)
    subst j
    rfl
  have hc := Nat.card_le_card_of_injective toInside hi
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma] at hc
  simpa only [Fintype.card_fin, number] using hc

theorem almostPerfect_facet_lower [Fintype V] [DecidableEq V] [Nontrivial V] [Fintype M] [Nonempty M]
    (hm : m.IsMaximum) (hG : G.Connected) (hn : ¬G.IsBipartite) (root : V)
    (hr : Nat.card m.Uncovered ≤ 1) :
    (2 + Nat.card m.Uncovered) * 2 ^ Fintype.card M ≤ Nat.card {F // IsFacet G F} := by
  classical
  let n := Nat.card m.Uncovered
  let p (d : M → Bool) := (m.orient d).Strong
  let : Fintype m.StrongOrientation := Fintype.ofFinite _
  have hs : (∑ d : M → Bool, if p d then 1 else 0) = Nat.card m.StrongOrientation := by
    rw [Finset.sum_boole, Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype p).symm
  have hterm (d : M → Bool) :
      (m.orient d).matchFaceVertexLower n + (if p d then 1 else 0) = 2 + n := by
    by_cases he : p d <;> simp only [p, matchFaceVertexLower] at he ⊢ <;> simp [he] <;> omega
  have htotal : (∑ d : M → Bool, (m.orient d).matchFaceVertexLower n) + Nat.card m.StrongOrientation =
      (2 + n) * 2 ^ Fintype.card M := by
    rw [← hs, ← Finset.sum_add_distrib]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, smul_eq_mul]
    exact Nat.mul_comm _ _
  have hi := m.sum_matchFaceVertexLower_le_inside hG root hr
  have ho := m.strongOrientations_le_outside hm hG hn root
  let : Finite ((polar G root).extremePoints ℝ) := finite_polar_vertices hG root
  let q (v : (polar G root).extremePoints ℝ) := ∃ d : M → Bool, v.val ∈ (m.orient d).MatchFace root
  have hc := Nat.card_congr (Equiv.sumCompl q)
  change Nat.card (m.InsideVertex root ⊕ m.OutsideVertex root) = Nat.card ((polar G root).extremePoints ℝ) at hc
  rw [Nat.card_sum, Nat.card_congr (polarVerticesEquivFacets hG root)] at hc
  exact htotal.symm.trans_le ((Nat.add_le_add hi ho).trans_eq hc)

end IndexedMatching

theorem balancedFacetMinimum_lt_nonbipartite [Fintype V] [DecidableEq V] [Nontrivial V]
    (hG : G.Connected) (hn : ¬G.IsBipartite) (root : V) :
    balancedFacetMinimum (Fintype.card V) < Nat.card {F // IsFacet G F} := by
  obtain ⟨k, m, hm⟩ := exists_maximum_matching G
  by_cases hr : 2 ≤ Nat.card m.Uncovered
  · exact m.balancedFacetMinimum_lt_of_two_uncovered hm hG root hr
  have hcard := m.card_eq
  rw [Fintype.card_fin] at hcard
  have hnV := Fintype.one_lt_card (α := V)
  let : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have h := m.almostPerfect_facet_lower hm hG hn root (by omega)
  rw [Fintype.card_fin] at h
  have hu : Nat.card m.Uncovered = 0 ∨ Nat.card m.Uncovered = 1 := by omega
  rcases hu with hu | hu
  · rw [hu, add_zero] at h hcard
    rw [hcard, balancedFacetMinimum_even, pow_succ]
    have hp : 0 < (2 : ℕ) ^ k := by positivity
    omega
  · rw [hu] at h hcard
    rw [hcard, balancedFacetMinimum_odd]
    have hp : 0 < (2 : ℕ) ^ k := by positivity
    omega

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeMinimum.lean =====
section
/-! The global minimum and the unique isomorphism class of minimizers in
Braun–Bruegge, Conjecture 2(3)–(4). -/

open Set

namespace BraunBruegge

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private theorem polar_vertex_relabel [Fintype V] [Fintype W] (e : G ≃g H) {root : V} {f : V → ℝ}
    (hf : f ∈ (polar G root).extremePoints ℝ) : f ∘ e.symm ∈ (polar H (e root)).extremePoints ℝ := by
  obtain ⟨hp, ht⟩ := mem_extreme_polar_iff.mp hf
  refine mem_extreme_polar_iff.mpr ⟨⟨?_, ?_⟩, ?_⟩
  · simpa only [Function.comp_apply, RelIso.symm_apply_apply] using hp.1
  · intro u v he
    exact hp.2 (e.symm.map_rel_iff.mpr he)
  · let i : tightGraph G f ≃g tightGraph H (f ∘ e.symm) := {
      toEquiv := e.toEquiv
      map_rel_iff' := by
        intro u v
        change H.Adj (e u) (e v) ∧ |f (e.symm (e u)) - f (e.symm (e v))| = 1 ↔
          G.Adj u v ∧ |f u - f v| = 1
        rw [e.map_rel_iff, e.symm_apply_apply, e.symm_apply_apply] }
    exact i.connected_iff.mp ht

noncomputable def polarVerticesRelabel [Fintype V] [Fintype W] (e : G ≃g H) (root : V) :
    (polar G root).extremePoints ℝ ≃ (polar H (e root)).extremePoints ℝ where
  toFun f := ⟨f.val ∘ e.symm, polar_vertex_relabel e f.property⟩
  invFun f := ⟨f.val ∘ e, by
    simpa only [RelIso.symm_apply_apply, RelIso.symm_symm] using polar_vertex_relabel e.symm f.property⟩
  left_inv f := by
    apply Subtype.ext
    funext v
    simp [Function.comp_apply]
  right_inv f := by
    apply Subtype.ext
    funext v
    simp [Function.comp_apply]

theorem facet_card_relabel [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [Nontrivial V] [Nontrivial W] (e : G ≃g H) (hG : G.Connected) (root : V) :
    Nat.card {F // IsFacet G F} = Nat.card {F // IsFacet H F} := by
  rw [← Nat.card_congr (polarVerticesEquivFacets hG root),
    ← Nat.card_congr (polarVerticesEquivFacets (e.connected_iff.mp hG) (e root))]
  exact Nat.card_congr (polarVerticesRelabel e root)

def balancedCompleteBipartite (n : ℕ) : SimpleGraph (Fin (n / 2) ⊕ Fin ((n + 1) / 2)) :=
  completeBipartiteGraph _ _

theorem balancedCompleteBipartite_connected (n : ℕ) (hn : 2 ≤ n) : (balancedCompleteBipartite n).Connected := by
  let : Nonempty (Fin ((n + 1) / 2)) := ⟨⟨0, by omega⟩⟩
  exact complete_bipartite_connected ⟨0, by omega⟩

theorem card_balancedCompleteBipartite_facets (n : ℕ) (hn : 2 ≤ n) :
    Nat.card {F // IsFacet (balancedCompleteBipartite n) F} = balancedFacetMinimum n := by
  let : Nonempty (Fin ((n + 1) / 2)) := ⟨⟨0, by omega⟩⟩
  change Nat.card {F // IsFacet (completeBipartiteGraph (Fin (n / 2)) (Fin ((n + 1) / 2))) F} =
    2 ^ (n / 2) + 2 ^ ((n + 1) / 2) - 2
  simpa only [Fintype.card_fin] using
    (card_complete_bipartite_facets (R := Fin ((n + 1) / 2)) (⟨0, by omega⟩ : Fin (n / 2)))

private def completeBipartiteSwap (L R : Type*) : completeBipartiteGraph L R ≃g completeBipartiteGraph R L where
  toEquiv := Equiv.sumComm L R
  map_rel_iff' := by
    rintro (u | u) (v | v) <;> simp [completeBipartiteGraph]

private theorem bipartite_minimum_and_class [Fintype V] [DecidableEq V] [Nontrivial V]
    (hG : G.Connected) (hB : G.IsBipartite) (root : V) :
    balancedFacetMinimum (Fintype.card V) ≤ Nat.card {F // IsFacet G F} ∧
      (balancedFacetMinimum (Fintype.card V) = Nat.card {F // IsFacet G F} →
        Nonempty (G ≃g balancedCompleteBipartite (Fintype.card V))) := by
  classical
  obtain ⟨c, hc⟩ := hB
  let b : V → Bool := finTwoEquiv ∘ c
  let L := {v : V // b v = true}
  let R := {v : V // b v ≠ true}
  let E : L ⊕ R ≃ V := Equiv.sumCompl (fun v => b v = true)
  let K := G.comap E
  let iso : K ≃g G := SimpleGraph.Iso.comap E G
  have adj_ne {u v : V} (e : G.Adj u v) : b u ≠ b v := fun he => hc e (finTwoEquiv.injective he)
  obtain ⟨v, hv⟩ := hG.preconnected.exists_adj_of_nontrivial root
  have hl : Nonempty L := by
    cases h : b root
    · exact ⟨⟨v, by simpa [h] using (adj_ne hv).symm⟩⟩
    · exact ⟨⟨root, h⟩⟩
  let : Nonempty R := by
    cases h : b root
    · exact ⟨⟨root, by simp [h]⟩⟩
    · exact ⟨⟨v, h ▸ (adj_ne hv).symm⟩⟩
  obtain ⟨a⟩ := hl
  let : Fintype L := Fintype.ofFinite _
  let : Fintype R := Fintype.ofFinite _
  let : Nontrivial (L ⊕ R) := ⟨⟨.inl a, .inr (Classical.choice ‹Nonempty R›), Sum.inl_ne_inr⟩⟩
  have hK : K ≤ completeBipartiteGraph L R := by
    intro x y he
    have h := adj_ne (show G.Adj (E x) (E y) from he)
    cases x with
    | inl x =>
      cases y with
      | inl y => exact False.elim (h (x.property.trans y.property.symm))
      | inr y => simp [completeBipartiteGraph]
    | inr x =>
      cases y with
      | inl y => simp [completeBipartiteGraph]
      | inr y =>
        have hx : b x.val = false := Bool.eq_false_iff.mpr x.property
        have hy : b y.val = false := Bool.eq_false_iff.mpr y.property
        exact False.elim (h (hx.trans hy.symm))
  have h := balanced_complete_bipartite_minimum (iso.connected_iff.mpr hG) hK a
  dsimp only at h
  have hn : Fintype.card L + Fintype.card R = Fintype.card V := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr E
  have hcard := facet_card_relabel iso (iso.connected_iff.mpr hG) (.inl a)
  rw [hn, hcard] at h
  refine ⟨h.1, fun he => ?_⟩
  obtain ⟨hk, hab, hba⟩ := h.2.mp he
  have hsort : (Fintype.card L = Fintype.card V / 2 ∧ Fintype.card R = (Fintype.card V + 1) / 2) ∨
      (Fintype.card R = Fintype.card V / 2 ∧ Fintype.card L = (Fintype.card V + 1) / 2) := by omega
  have hk' : K = completeBipartiteGraph L R := hk
  have j : G ≃g completeBipartiteGraph L R := by
    rw [← hk']
    exact iso.symm
  rcases hsort with ⟨hl, hr⟩ | ⟨hr, hl⟩
  · exact ⟨j.trans (SimpleGraph.completeBipartiteGraphCongr (Fintype.equivFinOfCardEq hl) (Fintype.equivFinOfCardEq hr))⟩
  · exact ⟨(j.trans (completeBipartiteSwap L R)).trans
      (SimpleGraph.completeBipartiteGraphCongr (Fintype.equivFinOfCardEq hr) (Fintype.equivFinOfCardEq hl))⟩

/-- Every finite connected graph on at least two vertices has at least as
many facets as the balanced complete bipartite graph, with equality precisely
for that graph up to isomorphism. -/
theorem braun_bruegge_minimum_facets [Fintype V] [DecidableEq V]
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    balancedFacetMinimum (Fintype.card V) ≤ Nat.card {F // IsFacet G F} ∧
      (balancedFacetMinimum (Fintype.card V) = Nat.card {F // IsFacet G F} ↔
        Nonempty (G ≃g balancedCompleteBipartite (Fintype.card V))) := by
  classical
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let root : V := Classical.choice hG.nonempty
  have hforward : balancedFacetMinimum (Fintype.card V) ≤ Nat.card {F // IsFacet G F} ∧
      (balancedFacetMinimum (Fintype.card V) = Nat.card {F // IsFacet G F} →
        Nonempty (G ≃g balancedCompleteBipartite (Fintype.card V))) := by
    by_cases hB : G.IsBipartite
    · exact bipartite_minimum_and_class hG hB root
    · have h := balancedFacetMinimum_lt_nonbipartite hG hB root
      exact ⟨h.le, fun he => (h.ne he).elim⟩
  refine ⟨hforward.1, hforward.2, ?_⟩
  rintro ⟨e⟩
  let : Nontrivial (Fin (Fintype.card V / 2) ⊕ Fin ((Fintype.card V + 1) / 2)) :=
    ⟨⟨.inl ⟨0, by omega⟩, .inr ⟨0, by omega⟩, Sum.inl_ne_inr⟩⟩
  rw [facet_card_relabel e hG root, card_balancedCompleteBipartite_facets _ hn]

end BraunBruegge
end

open Prove2MeBraunBrueggeMinimum

open scoped BigOperators

/-! Bridge (new for this port): with any decidable equality on `V`, the platform's `edgeVector`,
`polytope`, `IsFacet` and `minimum` are the repository's `edgeVector`, `symmetricEdgePolytope`,
`IsFacet` and `balancedFacetMinimum`. -/
namespace BraunMinBridge

theorem polytope_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    polytope G = BraunBruegge.symmetricEdgePolytope G := by
  unfold polytope BraunBruegge.symmetricEdgePolytope BraunBruegge.edgeVectors
  congr 1
  ext z
  simp only [Set.mem_setOf_eq]
  have he : ∀ u v : V, edgeVector u v = BraunBruegge.edgeVector u v := by
    intro u v
    unfold edgeVector BraunBruegge.edgeVector
    congr
    all_goals exact Subsingleton.elim _ _
  simp only [he]

theorem isFacet_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (F : Set (V → ℝ)) :
    IsFacet G F ↔ BraunBruegge.IsFacet G F := by
  unfold IsFacet BraunBruegge.IsFacet
  rw [polytope_eq]

theorem facetCount_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    facetCount G = Nat.card {F // BraunBruegge.IsFacet G F} := by
  unfold facetCount
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun F => isFacet_iff G F))

theorem minimum_eq (n : ℕ) : minimum n = BraunBruegge.balancedFacetMinimum n := rfl

end BraunMinBridge

theorem solution {V : Type*} [Fintype V] (G : SimpleGraph V) (_hG : G.Connected)
    (_hn : 2 ≤ Fintype.card V) :
    let n := Fintype.card V
    minimum n ≤ facetCount G ∧
      (minimum n = facetCount G ↔
        Nonempty (G ≃g completeBipartiteGraph (Fin (n/2)) (Fin ((n+1)/2)))) := by
  intro n
  classical
  have h := BraunBruegge.braun_bruegge_minimum_facets _hG _hn
  rw [BraunMinBridge.minimum_eq, BraunMinBridge.facetCount_eq]
  exact h

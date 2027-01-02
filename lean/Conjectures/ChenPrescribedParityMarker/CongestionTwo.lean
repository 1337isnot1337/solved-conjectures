import Conjectures.ChenPrescribedParityMarker.Cycles
import Conjectures.ChenPrescribedParityMarker.Signed
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Congestion one is not enough

In a grid with `n` rows and `n + 2` columns, join the left end of row `i` to the right end of row
`n - 1 - i`.  Any two paths for different demands meet, but fewer than `n / 2` vertices do not meet
all paths.  Subdividing every edge makes all demand paths even.
-/

namespace ChenPrescribedParityMarker

open SimpleGraph

/-- The grid with `m` rows and `k` columns. -/
abbrev Grid (m k : ℕ) : SimpleGraph (Fin m × Fin k) := pathGraph m □ pathGraph k

/-- Left ends of the rows, paired with the right ends in reversed order. -/
def gridPairs (n : ℕ) : Fin n × Bool ↪ Fin n × Fin (n + 2) where
  toFun x := if x.2 then (x.1.rev, Fin.last _) else (x.1, 0)
  inj' := by
    rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ h
    · simpa using h
    · exact absurd (Prod.ext_iff.mp h).2 (Fin.last_pos).ne
    · exact absurd (Prod.ext_iff.mp h).2 (Fin.last_pos).ne'
    · have := (Prod.ext_iff.mp h).1
      simpa using this

lemma grid_adj {m k : ℕ} {x y : Fin m × Fin k} (h : (Grid m k).Adj x y) :
    (x.1 = y.1 ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val)) ∨
      (x.2 = y.2 ∧ (x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val)) := by
  rw [boxProd_adj, pathGraph_adj, pathGraph_adj] at h
  tauto

/-- Summing a function over the darts of a walk. -/
def dsum {α : Type} {G : SimpleGraph α} (φ : α → α → ZMod 2) : ∀ {a b : α}, G.Walk a b → ZMod 2
  | _, _, .nil => 0
  | a, _, .cons (v := c) _ p => φ a c + dsum φ p

lemma dsum_eq {α : Type} {G : SimpleGraph α} {φ ψ : α → α → ZMod 2} {a b : α} (p : G.Walk a b)
    (h : ∀ x ∈ p.support, ∀ y ∈ p.support, G.Adj x y → φ x y = ψ x y) : dsum φ p = dsum ψ p := by
  induction p with
  | nil => rfl
  | cons h' p ih =>
    rw [dsum, dsum, h _ (by simp) _ (by simp) h', ih]
    exact fun x hx y hy => h x (by simp [hx]) y (by simp [hy])

lemma dsum_telescope {α : Type} {G : SimpleGraph α} (χ : α → ZMod 2) {a b : α} (p : G.Walk a b) :
    dsum (fun x y => χ x + χ y) p = χ a + χ b := by
  induction p with
  | nil => exact (CharTwo.add_self_eq_zero _).symm
  | @cons a c b _ p ih =>
    rw [dsum, ih]
    have := CharTwo.add_self_eq_zero (χ c)
    linear_combination this

lemma dsum_add {α : Type} {G : SimpleGraph α} (φ ψ : α → α → ZMod 2) {a b : α} (p : G.Walk a b) :
    dsum (fun x y => φ x y + ψ x y) p = dsum φ p + dsum ψ p := by
  induction p with
  | nil => simp [dsum]
  | cons _ p ih => rw [dsum, dsum, dsum, ih]; ring

section

variable {m k : ℕ}

/-- The edges between the columns `c` and `c + 1` in rows above `r`. -/
def across (r c : ℕ) (x y : Fin m × Fin k) : ZMod 2 :=
  if x.1.val < r ∧ ((x.2.val = c ∧ y.2.val = c + 1) ∨ (y.2.val = c ∧ x.2.val = c + 1)) then 1 else 0

/-- The vertices of column `c` in rows above `r`. -/
def above (r c : ℕ) (x : Fin m × Fin k) : ZMod 2 := if x.1.val < r ∧ x.2.val = c then 1 else 0

lemma across_row {r c : ℕ} (hr : r < m) (hc : c < k) {a b : Fin m × Fin k} (P : (Grid m k).Walk a b)
    (h : (⟨r, hr⟩, ⟨c, hc⟩) ∉ P.support) : dsum (across r c) P = dsum (across (r + 1) c) P := by
  refine dsum_eq P fun x hx y hy hxy => ?_
  have h1 : ¬ (x.1.val = r ∧ x.2.val = c) := fun h' =>
    h (by convert hx using 1; exact Prod.ext (Fin.ext h'.1.symm) (Fin.ext h'.2.symm))
  have h2 : ¬ (y.1.val = r ∧ y.2.val = c) := fun h' =>
    h (by convert hy using 1; exact Prod.ext (Fin.ext h'.1.symm) (Fin.ext h'.2.symm))
  have h3 := grid_adj hxy
  rw [Fin.ext_iff, Fin.ext_iff] at h3
  unfold across
  split_ifs <;> first | rfl | (exfalso; omega)

lemma across_col {r c : ℕ} (hr : r < m) (hc : c + 1 < k) {a b : Fin m × Fin k}
    (P : (Grid m k).Walk a b) (h : (⟨r, hr⟩, ⟨c + 1, hc⟩) ∉ P.support) :
    dsum (across r c) P + dsum (across r (c + 1)) P = above r (c + 1) a + above r (c + 1) b := by
  rw [← dsum_add, ← dsum_telescope]
  refine dsum_eq P fun x hx y hy hxy => ?_
  have h1 : ¬ (x.1.val = r ∧ x.2.val = c + 1) := fun h' =>
    h (by convert hx using 1; exact Prod.ext (Fin.ext h'.1.symm) (Fin.ext h'.2.symm))
  have h2 : ¬ (y.1.val = r ∧ y.2.val = c + 1) := fun h' =>
    h (by convert hy using 1; exact Prod.ext (Fin.ext h'.1.symm) (Fin.ext h'.2.symm))
  have h3 := grid_adj hxy
  rw [Fin.ext_iff, Fin.ext_iff] at h3
  unfold across above
  split_ifs <;> first | rfl | (exfalso; omega)

lemma across_zero {r : ℕ} (hr : r < m) (hk : 0 < k) {a b : Fin m × Fin k}
    (P : (Grid m k).Walk a b) (h : (⟨r, hr⟩, ⟨0, hk⟩) ∉ P.support) :
    dsum (across r 0) P = above r 0 a + above r 0 b := by
  rw [← dsum_telescope]
  refine dsum_eq P fun x hx y hy hxy => ?_
  have h1 : ¬ (x.1.val = r ∧ x.2.val = 0) := fun h' =>
    h (by convert hx using 1; exact Prod.ext (Fin.ext h'.1.symm) (Fin.ext h'.2.symm))
  have h2 : ¬ (y.1.val = r ∧ y.2.val = 0) := fun h' =>
    h (by convert hy using 1; exact Prod.ext (Fin.ext h'.1.symm) (Fin.ext h'.2.symm))
  have h3 := grid_adj hxy
  rw [Fin.ext_iff, Fin.ext_iff] at h3
  unfold across above
  split_ifs <;> first | rfl | (exfalso; omega)

/-- Crossing paths in a grid have a common vertex. -/
lemma grid_cross {s s' e e' : Fin m} (hk : 1 < k) (hs : s < s') (he : e' < e)
    (P : (Grid m k).Walk (s, ⟨0, by omega⟩) (e, ⟨k - 1, by omega⟩))
    (Q : (Grid m k).Walk (s', ⟨0, by omega⟩) (e', ⟨k - 1, by omega⟩)) :
    ∃ v, v ∈ P.support ∧ v ∈ Q.support := by
  by_contra hcon
  push Not at hcon
  -- the invariant along `Q`
  let F : Fin m × Fin k → ZMod 2 := fun x =>
    dsum (across x.1.val x.2.val) P + if x.2.val = k - 1 ∧ e.val < x.1.val then 1 else 0
  have hrow : ∀ x y : Fin m × Fin k, x ∉ P.support → y ∉ P.support → x.2 = y.2 →
      x.1.val + 1 = y.1.val → F x = F y := by
    intro x y hx _ h1 h2
    have h3 := across_row x.1.2 x.2.2 P hx
    have h4 : ¬ (x.1.val = e.val ∧ x.2.val = k - 1) := fun h' => hx (by
      have : x = (e, ⟨k - 1, by omega⟩) := Prod.ext (Fin.ext h'.1) (Fin.ext h'.2)
      rw [this]; exact P.end_mem_support)
    simp only [F]
    rw [h3, ← h2, ← h1]
    congr 1
    split_ifs <;> first | rfl | (exfalso; omega)
  have hcol : ∀ x y : Fin m × Fin k, x ∉ P.support → y ∉ P.support → x.1 = y.1 →
      x.2.val + 1 = y.2.val → F x = F y := by
    intro x y _ hy h1 h2
    obtain ⟨y1, y2, hy2⟩ := y
    simp only at h1 h2
    subst h2
    have h3 := across_col y1.2 hy2 P hy
    simp only [F]
    rw [h1]
    have h4 : above y1.val (x.2.val + 1) ((s, ⟨0, by omega⟩) : Fin m × Fin k) = 0 := by
      unfold above; rw [ite_eq_right]; simp
    have h5 : above y1.val (x.2.val + 1) ((e, ⟨k - 1, by omega⟩) : Fin m × Fin k) =
        if x.2.val + 1 = k - 1 ∧ e.val < y1.val then 1 else 0 := by
      unfold above; congr 1; exact propext ⟨fun h => ⟨h.2.symm, h.1⟩, fun h => ⟨h.2, h.1.symm⟩⟩
    rw [h4, h5, zero_add] at h3
    rw [← h3, ite_eq_right (by omega), add_zero]
    have := CharTwo.add_self_eq_zero (dsum (across y1.val (x.2.val + 1)) P)
    linear_combination -this
  have hinv : ∀ {a b : Fin m × Fin k} (R : (Grid m k).Walk a b), (∀ v ∈ R.support, v ∉ P.support) →
      F a = F b := by
    intro a b R
    induction R with
    | nil => intro _; rfl
    | @cons a c b h R ih =>
      intro hR
      rw [← ih (fun v hv => hR v (by simp [hv]))]
      have ha := hR a (by simp)
      have hc := hR c (by simp)
      rcases grid_adj h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
      · exact hcol a c ha hc h1 h2
      · exact (hcol c a hc ha h1.symm h2).symm
      · exact hrow a c ha hc h1 h2
      · exact (hrow c a hc ha h1.symm h2).symm
  have h1 := hinv Q (fun v hv hv' => hcon v hv' hv)
  have h2 : F (s', ⟨0, by omega⟩) = 1 := by
    simp only [F]
    rw [across_zero s'.2 (by omega) P (fun h => hcon _ h Q.start_mem_support)]
    unfold above
    have hs' : s.val < s'.val := hs
    have hk1 : k - 1 ≠ 0 := by omega
    simp [hs', hk1, hk1.symm]
  have h3 : F (e', ⟨k - 1, by omega⟩) = 0 := by
    simp only [F]
    have he' : e'.val < e.val := he
    rw [ite_eq_right (by omega), add_zero]
    have : dsum (across e'.val (k - 1)) P = dsum (fun _ _ => 0) P := by
      refine dsum_eq P fun x _ y _ _ => ?_
      have := x.2.2
      have := y.2.2
      unfold across
      rw [ite_eq_right (by omega)]
    rw [this]
    have h0 := dsum_telescope (fun _ => (0 : ZMod 2)) P
    simpa using h0
  rw [h2, h3] at h1
  exact one_ne_zero h1

end

/-- Any two paths for different demands of the grid meet. -/
lemma grid_pairs_cross {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (P : (Grid n (n + 2)).Walk (gridPairs n (i, false)) (gridPairs n (i, true)))
    (Q : (Grid n (n + 2)).Walk (gridPairs n (j, false)) (gridPairs n (j, true))) :
    ∃ v, v ∈ P.support ∧ v ∈ Q.support := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact grid_cross (k := n + 2) (by omega) h (Fin.rev_lt_rev.mpr h) P Q
  · obtain ⟨v, h1, h2⟩ := grid_cross (k := n + 2) (by omega) h (Fin.rev_lt_rev.mpr h) Q P
    exact ⟨v, h2, h1⟩

lemma row_support {m k : ℕ} (i : Fin m) {a b : Fin k} (p : (pathGraph k).Walk a b) :
    ∀ v ∈ (p.boxProdRight (pathGraph m) i).support, v.1 = i := by
  intro v h
  have h1 := Walk.support_map ((pathGraph m).boxProdRight (pathGraph k) i).toHom p
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp ((congrArg (v ∈ ·) h1).mp h)
  rfl

lemma col_support {m k : ℕ} (c : Fin k) {a b : Fin m} (p : (pathGraph m).Walk a b) :
    ∀ v ∈ (p.boxProdLeft (pathGraph k) c).support, v.2 = c := by
  intro v h
  have h1 := Walk.support_map ((pathGraph m).boxProdLeft (pathGraph k) c).toHom p
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp ((congrArg (v ∈ ·) h1).mp h)
  rfl

/-- Fewer than `n / 2` vertices of the grid miss a path for one of the demands. -/
lemma grid_cover {n : ℕ} (S : Finset (Fin n × Fin (n + 2))) (hS : 2 * S.card < n) :
    ∃ (i : Fin n) (P : (Grid n (n + 2)).Walk (gridPairs n (i, false)) (gridPairs n (i, true))),
      P.IsPath ∧ ∀ v ∈ S, v ∉ P.support := by
  classical
  obtain ⟨i, hi⟩ : ∃ i : Fin n, i ∉ S.image Prod.fst ∪ S.image fun v => v.1.rev := by
    by_contra hcon
    push Not at hcon
    have h1 := Finset.card_le_card (fun i _ => hcon i : (Finset.univ : Finset (Fin n)) ⊆ _)
    have h2 := Finset.card_union_le (S.image Prod.fst) (S.image fun v => v.1.rev)
    have h3 := Finset.card_image_le (s := S) (f := Prod.fst)
    have h4 := Finset.card_image_le (s := S) (f := fun v => v.1.rev)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  obtain ⟨c, hc⟩ : ∃ c : Fin (n + 2), c ∉ S.image Prod.snd := by
    by_contra hcon
    push Not at hcon
    have h1 := Finset.card_le_card (fun i _ => hcon i : (Finset.univ : Finset (Fin (n + 2))) ⊆ _)
    have h3 := Finset.card_image_le (s := S) (f := Prod.snd)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  rw [Finset.mem_union, not_or] at hi
  have hn : 0 < n := i.pos
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨p⟩ := (connected_pathGraph_add_one (m + 2)).preconnected (0 : Fin (m + 1 + 2)) c
  obtain ⟨q⟩ := (connected_pathGraph_add_one m).preconnected i i.rev
  obtain ⟨r⟩ := (connected_pathGraph_add_one (m + 2)).preconnected c (Fin.last _ : Fin (m + 1 + 2))
  let W : (Grid (m + 1) (m + 1 + 2)).Walk (gridPairs (m + 1) (i, false))
      (gridPairs (m + 1) (i, true)) :=
    (p.boxProdRight (pathGraph (m + 1)) i).append
      ((q.boxProdLeft (pathGraph (m + 1 + 2)) c).append (r.boxProdRight (pathGraph (m + 1)) i.rev))
  have hW : ∀ v ∈ W.support, v.1 = i ∨ v.1 = i.rev ∨ v.2 = c := by
    intro v hv
    rcases (Walk.mem_support_append_iff _ _).mp hv with h | h
    · exact Or.inl (row_support i p v h)
    rcases (Walk.mem_support_append_iff _ _).mp h with h | h
    · exact Or.inr (Or.inr (col_support c q v h))
    · exact Or.inr (Or.inl (row_support i.rev r v h))
  refine ⟨i, W.bypass, W.bypass_isPath, fun v hv hvW => ?_⟩
  rcases hW v (W.support_bypass_subset_support hvW) with h | h | h
  · exact hi.1 (Finset.mem_image.mpr ⟨v, hv, h⟩)
  · exact hi.2 (Finset.mem_image.mpr ⟨v, hv, by rw [h, Fin.rev_rev]⟩)
  · exact hc (Finset.mem_image.mpr ⟨v, hv, h⟩)

/-- The grid with every edge subdivided once. -/
def SubGrid (n : ℕ) : SimpleGraph (GV (Fin n × Fin (n + 2)) Empty) :=
  gadget (Grid n (n + 2)) (fun _ => false) (fun s => s.1.elim)

/-- The demands of the grid, in the subdivided grid. -/
def subGridPairs (n : ℕ) : Fin n × Bool ↪ GV (Fin n × Fin (n + 2)) Empty :=
  (gridPairs n).trans ⟨.old, fun _ _ h => GV.old.inj h⟩

lemma bitSum_false {V : Type} {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    bitSum (fun _ => false) p = false := by
  unfold bitSum
  induction p.edges with
  | nil => rfl
  | cons e l ih => simpa using ih

/-- **Two uses of a vertex are necessary.**  In the subdivided grid all demands ask for even paths,
the two terminals of a demand are not adjacent, two eligible paths for different demands always have
a common vertex, and every set that meets all eligible paths has at least `n / 2` vertices. -/
theorem subdivided_grid (n : ℕ) :
    (∀ i, ¬ (SubGrid n).Adj (subGridPairs n (i, false)) (subGridPairs n (i, true))) ∧
    (∀ i j, i ≠ j → ∀ (p : (SubGrid n).Walk (subGridPairs n (i, false)) (subGridPairs n (i, true)))
      (q : (SubGrid n).Walk (subGridPairs n (j, false)) (subGridPairs n (j, true))),
      Eligible (SubGrid n) (subGridPairs n) (fun _ => true) i p →
      Eligible (SubGrid n) (subGridPairs n) (fun _ => true) j q →
      ∃ v, v ∈ p.support ∧ v ∈ q.support) ∧
    ∀ S, Covers (SubGrid n) (subGridPairs n) (fun _ => true) S → n ≤ 2 * S.card := by
  classical
  refine ⟨fun i h => ?_, fun i j hij p q hp hq => ?_, fun S hS => ?_⟩
  · rcases gadget_cases h with h | h
    · generalize hx : subGridPairs n (i, false) = x at h
      generalize hy : subGridPairs n (i, true) = y at h
      cases h with
      | keep _ hb => simp at hb
      | half => cases hy
      | arm => cases hy
      | tip => cases hy
    · generalize hx : subGridPairs n (i, false) = x at h
      generalize hy : subGridPairs n (i, true) = y at h
      cases h with
      | keep _ hb => simp at hb
      | half => cases hx
      | arm => cases hx
      | tip => cases hx
  · obtain ⟨p', _, _, hp', _⟩ := project_path _ p le_rfl hp.1
    obtain ⟨q', _, _, hq', _⟩ := project_path _ q le_rfl hq.1
    obtain ⟨v, h1, h2⟩ := grid_pairs_cross hij p' q'
    exact ⟨.old v, (hp' v).mp h1, (hq' v).mp h2⟩
  · by_contra hcon
    let π : GV (Fin n × Fin (n + 2)) Empty → Fin n × Fin (n + 2) := fun x => match x with
      | .old v => v
      | .sub e => e.out.1
      | .inner s => s.1.elim
      | .leaf s => s.1.elim
    obtain ⟨i, P, hP, hPS⟩ := grid_cover (S.image π) (by
      have := Finset.card_image_le (s := S) (f := π)
      omega)
    obtain ⟨Q, q1, q2, q3, q4, q5, q6⟩ := lift_path (bit := fun _ => false)
      (T := fun s : Empty × Bool => s.1.elim) P hP
    have he : Even Q.length ↔ true = true := by
      rw [← Nat.not_odd_iff_even, q2, bitSum_false]; simp
    obtain ⟨x, hx, hxQ⟩ := hS i Q ⟨q1, he⟩
    refine hPS (π x) (Finset.mem_image_of_mem π hx) ?_
    cases x with
    | old v => exact q3 v hxQ
    | sub e =>
      have h1 := q4 e hxQ
      have h2 : e = s(e.out.1, e.out.2) := (Quot.out_eq e).symm
      rw [h2] at h1
      exact P.fst_mem_support_of_mem_edges h1
    | inner s => exact s.1.elim
    | leaf s => exact s.1.elim

/-- There is no analogue of `parity_packing_or_cover` with congestion one, even for two demands and
if all demands ask for even paths between nonadjacent terminals. -/
theorem congestion_one_fails (bound : ℕ) : ∃ (V ι : Type) (_ : Fintype V) (G : SimpleGraph V)
    (d : ι × Bool ↪ V), (∀ i, ¬ G.Adj (d (i, false)) (d (i, true))) ∧
      ¬ Packing G d (fun _ => true) 2 1 ∧
      ∀ S : Finset V, Covers G d (fun _ => true) S → bound < S.card := by
  obtain ⟨h1, h2, h3⟩ := subdivided_grid (2 * bound + 1)
  refine ⟨_, _, inferInstance, SubGrid (2 * bound + 1), subGridPairs (2 * bound + 1), h1, ?_,
    fun S hS => by have := h3 S hS; omega⟩
  rintro ⟨I, P, hP, hc⟩
  obtain ⟨v, hv0, hv1⟩ := h2 (I 0) (I 1) (fun h => by simpa using I.injective h) (P 0) (P 1)
    (hP 0) (hP 1)
  have := hc v
  rw [Set.ncard_le_one (Set.toFinite _)] at this
  exact absurd (this 0 hv0 1 hv1) (by simp)

/-- The same for cycles of odd length through exactly one marker: there are graphs in which two such
cycles for different markers always have a common vertex, but no `bound` vertices meet all of
them. -/
theorem marker_congestion_one_fails (bound : ℕ) : ∃ (V ι : Type) (_ : Fintype V)
    (H : SimpleGraph V) (d : ι × Bool ↪ V), (∀ i, H.Adj (d (i, false)) (d (i, true))) ∧
      (∀ i j, i ≠ j → ∀ (u v : V) (c : H.Walk u u) (c' : H.Walk v v),
        MarkerCycle H d (fun _ => false) i c → MarkerCycle H d (fun _ => false) j c' →
          ∃ x, x ∈ c.support ∧ x ∈ c'.support) ∧
      ∀ S : Finset V, (∀ (i : ι) (u : V) (c : H.Walk u u), MarkerCycle H d (fun _ => false) i c →
        ∃ v ∈ S, v ∈ c.support) → bound < S.card := by
  obtain ⟨h1, h2, h3⟩ := subdivided_grid (2 * bound + 1)
  let d := subGridPairs (2 * bound + 1)
  let H := SubGrid (2 * bound + 1) ⊔ fromEdgeSet (Set.range fun i => s(d (i, false), d (i, true)))
  have hd : ∀ i, H.Adj (d (i, false)) (d (i, true)) := fun i => Or.inr (by
    rw [fromEdgeSet_adj]
    exact ⟨⟨i, rfl⟩, fun h => by simpa using d.injective h⟩)
  have hH : Supply H d = SubGrid (2 * bound + 1) := by
    ext x y
    rw [Supply, deleteEdges_adj]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact h
      · exact absurd ((fromEdgeSet_adj _).mp h).1 h'
    · intro h
      refine ⟨Or.inl h, ?_⟩
      rintro ⟨i, hi⟩
      rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h1 i h
      · exact h1 i h.symm
  refine ⟨_, _, inferInstance, H, d, hd, ?_, ?_⟩
  · intro i j hij u v c c' hc hc'
    obtain ⟨p, hp, hpc⟩ := open_marker hc
    obtain ⟨q, hq, hqc⟩ := open_marker hc'
    revert p q
    rw [hH]
    intro p hp hpc q hq hqc
    obtain ⟨x, hx, hx'⟩ := h2 i j hij p q hp hq
    exact ⟨x, (hpc x).mp hx, (hqc x).mp hx'⟩
  · intro S hS
    have h4 : Covers (Supply H d) d (fun _ => true) S := by
      intro i p hp
      obtain ⟨c, hc, hs⟩ := close_path (even := fun _ => false) hd hp
      obtain ⟨v, hv, hvc⟩ := hS i _ c hc
      exact ⟨v, hv, (hs v).mp hvc⟩
    rw [hH] at h4
    have := h3 S h4
    omega

end ChenPrescribedParityMarker

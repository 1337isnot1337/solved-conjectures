import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Gajser–Mohar polynomial normal-cover question

A normal cover of a finite simple graph `G` on `V` is a pair of families
`C`, `S` of vertex sets such that every member of `C` is a clique, every
member of `S` is a stable (independent) set, `C` covers `V`, `S` covers `V`,
and every member of `C` meets every member of `S`.

* `GajserMoharNormalCover.card_le_sum_pow` : if all cliques have at most `c`
  vertices and all stable sets at most `s`, then `|V| ≤ s + s^2 + ⋯ + s^c`.
* `GajserMoharNormalCover.exists_normalCover_card_eq` : for `1 ≤ c` and
  `s ≥ c + 1`, with `b = ⌊(s-1)/c⌋ + 1`, some finite simple graph with such a
  normal cover has exactly `b + b^2 + ⋯ + b^c` vertices.
-/

namespace GajserMoharNormalCover

open Finset

/-- A normal cover of `G`: cliques `C` and stable sets `S`, each covering all
vertices, such that every clique of `C` meets every stable set of `S`. -/
structure IsNormalCover {V : Type*} (G : SimpleGraph V) (C S : Finset (Finset V)) :
    Prop where
  isClique : ∀ K ∈ C, G.IsClique (K : Set V)
  isIndepSet : ∀ T ∈ S, G.IsIndepSet (T : Set V)
  coverC : ∀ v : V, ∃ K ∈ C, v ∈ K
  coverS : ∀ v : V, ∃ T ∈ S, v ∈ T
  meet : ∀ K ∈ C, ∀ T ∈ S, ∃ v, v ∈ K ∧ v ∈ T

/-! ## Upper bound -/

theorem sum_Icc_succ (s c : ℕ) :
    ∑ i ∈ Icc 1 (c + 1), s ^ i = s + s * ∑ i ∈ Icc 1 c, s ^ i := by
  induction c with
  | zero => simp
  | succ n ih =>
    calc ∑ i ∈ Icc 1 (n + 1 + 1), s ^ i = ∑ i ∈ Icc 1 (n + 1), s ^ i + s ^ (n + 1 + 1) :=
          Finset.sum_Icc_succ_top (by omega) _
      _ = s + s * ∑ i ∈ Icc 1 n, s ^ i + s ^ (n + 1 + 1) := by rw [ih]
      _ = s + s * (∑ i ∈ Icc 1 n, s ^ i + s ^ (n + 1)) := by ring
      _ = s + s * ∑ i ∈ Icc 1 (n + 1), s ^ i := by
          rw [Finset.sum_Icc_succ_top (show 1 ≤ n + 1 by omega)]

/-- Relative version of the upper bound, on a vertex subset `U`, proved by
induction on the clique bound `c`. -/
theorem relative_bound {V : Type*} [DecidableEq V] (G : SimpleGraph V) (s : ℕ) :
    ∀ (c : ℕ) (U : Finset V) (C S : Finset (Finset V)),
      (∀ K ∈ C, K ⊆ U ∧ G.IsClique (K : Set V) ∧ K.card ≤ c) →
      (∀ T ∈ S, G.IsIndepSet (T : Set V) ∧ T.card ≤ s) →
      (∀ u ∈ U, ∃ K ∈ C, u ∈ K) →
      (∀ u ∈ U, ∃ T ∈ S, u ∈ T) →
      (∀ K ∈ C, ∀ T ∈ S, ∃ v, v ∈ K ∧ v ∈ T) →
      U.card ≤ ∑ i ∈ Icc 1 c, s ^ i := by
  intro c
  induction c with
  | zero =>
    intro U C S hC _ covC _ _
    suffices hU : U = ∅ by simp [hU]
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    obtain ⟨K, hK, huK⟩ := covC u hu
    have := (hC K hK).2.2
    have : 0 < K.card := Finset.card_pos.mpr ⟨u, huK⟩
    omega
  | succ c ih =>
    intro U C S hC hS covC covS meet
    rcases U.eq_empty_or_nonempty with hU | ⟨u0, hu0⟩
    · simp [hU]
    obtain ⟨T0, hT0, -⟩ := covS u0 hu0
    -- the pieces `X v`
    let X : V → Finset V := fun v => (C.filter (fun K => v ∈ K)).biUnion (fun K => K.erase v)
    have hXbound : ∀ v ∈ T0, (X v).card ≤ ∑ i ∈ Icc 1 c, s ^ i := by
      intro v _
      refine ih (X v) ((C.filter (fun K => v ∈ K)).image (fun K => K.erase v))
        ((S.filter (fun T => v ∉ T)).image (fun T => T ∩ X v)) ?_ ?_ ?_ ?_ ?_
      · intro K' hK'
        simp only [Finset.mem_image, Finset.mem_filter] at hK'
        obtain ⟨K, ⟨hK, hvK⟩, rfl⟩ := hK'
        obtain ⟨-, hcl, hcard⟩ := hC K hK
        refine ⟨?_, ?_, ?_⟩
        · intro w hw
          simp only [X, Finset.mem_biUnion, Finset.mem_filter]
          exact ⟨K, ⟨hK, hvK⟩, hw⟩
        · exact hcl.subset (by simp)
        · rw [Finset.card_erase_of_mem hvK]; omega
      · intro T' hT'
        simp only [Finset.mem_image, Finset.mem_filter] at hT'
        obtain ⟨T, ⟨hT, -⟩, rfl⟩ := hT'
        obtain ⟨hind, hcard⟩ := hS T hT
        refine ⟨Set.Pairwise.mono (by simp) hind,
          le_trans (Finset.card_le_card Finset.inter_subset_left)
          hcard⟩
      · intro w hw
        simp only [X, Finset.mem_biUnion, Finset.mem_filter] at hw
        obtain ⟨K, ⟨hK, hvK⟩, hwK⟩ := hw
        exact ⟨K.erase v,
          Finset.mem_image.mpr ⟨K, Finset.mem_filter.mpr ⟨hK, hvK⟩, rfl⟩, hwK⟩
      · intro w hw
        have hw' := hw
        simp only [X, Finset.mem_biUnion, Finset.mem_filter] at hw'
        obtain ⟨K, ⟨hK, hvK⟩, hwK⟩ := hw'
        have hwv : w ≠ v := Finset.ne_of_mem_erase hwK
        have hwK' : w ∈ K := Finset.mem_of_mem_erase hwK
        have hadj : G.Adj v w := (hC K hK).2.1 (by simpa using hvK) (by simpa using hwK')
          (Ne.symm hwv)
        obtain ⟨T, hT, hwT⟩ := covS w ((hC K hK).1 hwK')
        have hvT : v ∉ T := by
          intro hvT
          exact (hS T hT).1 (by simpa using hvT) (by simpa using hwT) (Ne.symm hwv) hadj
        exact ⟨T ∩ X v, Finset.mem_image.mpr ⟨T, Finset.mem_filter.mpr ⟨hT, hvT⟩, rfl⟩,
          Finset.mem_inter.mpr ⟨hwT, hw⟩⟩
      · intro K' hK' T' hT'
        simp only [Finset.mem_image, Finset.mem_filter] at hK' hT'
        obtain ⟨K, ⟨hK, hvK⟩, rfl⟩ := hK'
        obtain ⟨T, ⟨hT, hvT⟩, rfl⟩ := hT'
        obtain ⟨w, hwK, hwT⟩ := meet K hK T hT
        have hwv : w ≠ v := fun h => hvT (h ▸ hwT)
        have hwK' : w ∈ K.erase v := Finset.mem_erase.mpr ⟨hwv, hwK⟩
        refine ⟨w, hwK', Finset.mem_inter.mpr ⟨hwT, ?_⟩⟩
        simp only [X, Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨K, ⟨hK, hvK⟩, hwK'⟩
    have hsub : U ⊆ T0 ∪ T0.biUnion X := by
      intro u hu
      obtain ⟨K, hK, huK⟩ := covC u hu
      obtain ⟨v, hvK, hvT0⟩ := meet K hK T0 hT0
      by_cases huv : u = v
      · subst huv; exact Finset.mem_union_left _ hvT0
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hvT0, ?_⟩)
        simp only [X, Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨K, ⟨hK, hvK⟩, Finset.mem_erase.mpr ⟨huv, huK⟩⟩
    calc U.card ≤ (T0 ∪ T0.biUnion X).card := Finset.card_le_card hsub
      _ ≤ T0.card + (T0.biUnion X).card := Finset.card_union_le _ _
      _ ≤ T0.card + ∑ v ∈ T0, (X v).card := by
          gcongr; exact Finset.card_biUnion_le
      _ ≤ T0.card + ∑ v ∈ T0, ∑ i ∈ Icc 1 c, s ^ i := by
          gcongr with v hv; exact hXbound v hv
      _ = T0.card + T0.card * ∑ i ∈ Icc 1 c, s ^ i := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ s + s * ∑ i ∈ Icc 1 c, s ^ i := by
          have := (hS T0 hT0).2
          gcongr
      _ = ∑ i ∈ Icc 1 (c + 1), s ^ i := (sum_Icc_succ s c).symm

/-- **Upper bound.** Every finite simple graph with a normal cover whose cliques
have at most `c` vertices and whose stable sets have at most `s` vertices has at
most `s + s^2 + ⋯ + s^c` vertices. -/
theorem card_le_sum_pow {V : Type*} [Fintype V] (G : SimpleGraph V)
    (C S : Finset (Finset V)) (h : IsNormalCover G C S) (c s : ℕ)
    (hc : ∀ K ∈ C, K.card ≤ c) (hs : ∀ T ∈ S, T.card ≤ s) :
    Fintype.card V ≤ ∑ i ∈ Finset.Icc 1 c, s ^ i := by
  classical
  rw [← Finset.card_univ]
  exact relative_bound G s c Finset.univ C S
    (fun K hK => ⟨Finset.subset_univ _, h.isClique K hK, hc K hK⟩)
    (fun T hT => ⟨h.isIndepSet T hT, hs T hT⟩)
    (fun u _ => h.coverC u) (fun u _ => h.coverS u) h.meet

/-! ## Lower bound: the prefix-tree construction

Vertices are the nonroot nodes of the rooted `b`-ary tree of depth `c`: a node
of depth `k + 1` (for `k : Fin c`) is a word `Fin (k + 1) → Fin b`. -/

/-- Nonroot nodes of the rooted `b`-ary tree of depth `c`. -/
abbrev Node (c b : ℕ) := Σ k : Fin c, (Fin (k.val + 1) → Fin b)

variable {c b : ℕ}

/-- Depth of a node (between `1` and `c`). -/
def depth (u : Node c b) : ℕ := u.1.val + 1

/-- The `t`-th letter of a node, padded with `0`. -/
def lab (u : Node c b) (t : ℕ) : ℕ := if h : t < u.1.val + 1 then (u.2 ⟨t, h⟩ : ℕ) else 0

/-- The `t`-th letter of a full word (leaf), padded with `0`. -/
def ext (l : Fin c → Fin b) (t : ℕ) : ℕ := if h : t < c then (l ⟨t, h⟩ : ℕ) else 0

/-- `u` is an ancestor of (or equal to) `w`. -/
def Anc (u w : Node c b) : Prop := depth u ≤ depth w ∧ ∀ t < depth u, lab u t = lab w t

/-- The comparability graph of the ancestor order. -/
def treeGraph (c b : ℕ) : SimpleGraph (Node c b) := SimpleGraph.fromRel Anc

theorem depth_le (u : Node c b) : depth u ≤ c := u.1.isLt

theorem one_le_depth (u : Node c b) : 1 ≤ depth u := Nat.le_add_left 1 _

theorem node_eq_of (u w : Node c b) (hd : depth u = depth w)
    (hl : ∀ t < depth u, lab u t = lab w t) : u = w := by
  obtain ⟨k, f⟩ := u
  obtain ⟨k', g⟩ := w
  simp only [depth] at hd
  have hk : k = k' := Fin.ext (by omega)
  subst hk
  congr 1
  funext t
  apply Fin.ext
  have ht := t.isLt
  have := hl t.val (by simp only [depth]; omega)
  simpa only [lab, ht, ↓reduceDIte] using this

theorem ext_lt (l : Fin c → Fin b) {t : ℕ} (h : t < c) : ext l t = (l ⟨t, h⟩ : ℕ) := by
  simp [ext, h]

theorem lab_lt (u : Node c b) {t : ℕ} (h : t < u.1.val + 1) :
    lab u t = (u.2 ⟨t, h⟩ : ℕ) := by
  simp [lab, h]

open scoped Classical in
/-- The clique of a root-to-leaf path. -/
noncomputable def pathClique (l : Fin c → Fin b) : Finset (Node c b) :=
  Finset.univ.filter (fun u => ∀ t < depth u, lab u t = ext l t)

open scoped Classical in
/-- The stable set attached to the path to depth `c - 1` prescribed by `l`. -/
noncomputable def pathStable (l : Fin c → Fin b) : Finset (Node c b) :=
  Finset.univ.filter (fun u => (∀ t < depth u - 1, lab u t = ext l t) ∧
    (depth u = c ∨ lab u (depth u - 1) ≠ ext l (depth u - 1)))

theorem mem_pathClique (l : Fin c → Fin b) (u : Node c b) :
    u ∈ pathClique l ↔ ∀ t < depth u, lab u t = ext l t := by
  simp [pathClique]

theorem mem_pathStable (l : Fin c → Fin b) (u : Node c b) :
    u ∈ pathStable l ↔ (∀ t < depth u - 1, lab u t = ext l t) ∧
      (depth u = c ∨ lab u (depth u - 1) ≠ ext l (depth u - 1)) := by
  simp [pathStable]

theorem pathClique_isClique (l : Fin c → Fin b) :
    (treeGraph c b).IsClique (pathClique l : Set (Node c b)) := by
  intro u hu w hw huw
  simp only [Finset.mem_coe, mem_pathClique] at hu hw
  refine ⟨huw, ?_⟩
  rcases le_total (depth u) (depth w) with h | h
  · exact Or.inl ⟨h, fun t ht => (hu t ht).trans (hw t (by omega)).symm⟩
  · exact Or.inr ⟨h, fun t ht => (hw t ht).trans (hu t (by omega)).symm⟩

theorem pathClique_card (l : Fin c → Fin b) : (pathClique l).card ≤ c := by
  have := Finset.card_le_card_of_injOn (fun u : Node c b => u.1)
    (t := (Finset.univ : Finset (Fin c)))
    (s := pathClique l) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
  · simpa using this
  intro u hu w hw h
  simp only [Finset.mem_coe, mem_pathClique] at hu hw
  have hd : depth u = depth w := by simp [depth, h]
  exact node_eq_of u w hd (fun t ht => (hu t ht).trans (hw t (by omega)).symm)

theorem anc_stable_eq (l : Fin c → Fin b) {u w : Node c b} (hu : u ∈ pathStable l)
    (hw : w ∈ pathStable l) (h : Anc u w) : u = w := by
  rw [mem_pathStable] at hu hw
  obtain ⟨hd, hl⟩ := h
  rcases Nat.lt_or_ge (depth u) (depth w) with hlt | hge
  · exfalso
    have h1 := one_le_depth u
    have h2 := depth_le w
    have e1 : lab u (depth u - 1) = lab w (depth u - 1) := hl _ (by omega)
    have e2 : lab w (depth u - 1) = ext l (depth u - 1) := hw.1 _ (by omega)
    rcases hu.2 with h3 | h3
    · omega
    · exact h3 (e1.trans e2)
  · exact node_eq_of u w (by omega) hl

theorem pathStable_isIndepSet (l : Fin c → Fin b) :
    (treeGraph c b).IsIndepSet (pathStable l : Set (Node c b)) := by
  intro u hu w hw huw hadj
  simp only [Finset.mem_coe] at hu hw
  obtain ⟨-, h⟩ := hadj
  rcases h with h | h
  · exact huw (anc_stable_eq l hu hw h)
  · exact huw (anc_stable_eq l hw hu h).symm

theorem sum_fin_ite (c q : ℕ) (hc : 1 ≤ c) :
    ∑ k : Fin c, (q + if k.val + 1 = c then 1 else 0) = c * q + 1 := by
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  congr 1
  have : ∀ k : Fin c, (k.val + 1 = c) ↔ k = ⟨c - 1, by omega⟩ := by
    intro k; rw [Fin.ext_iff]; simp only; omega
  simp_rw [this]
  simp

theorem pathStable_card (l : Fin c → Fin b) (q : ℕ) (hb : b = q + 1) (hc : 1 ≤ c) :
    (pathStable l).card ≤ c * q + 1 := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun u : Node c b => u.1) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  rw [← sum_fin_ite c q hc]
  apply Finset.sum_le_sum
  intro k _
  -- injective into the possible last letters
  let tgt : Finset ℕ :=
    if k.val + 1 = c then Finset.range b else (Finset.range b).erase (ext l k.val)
  have htgt : tgt.card ≤ q + if k.val + 1 = c then 1 else 0 := by
    by_cases h : k.val + 1 = c
    · simp [tgt, h, hb]
    · have hk : k.val < c := k.isLt
      have hmem : ext l k.val ∈ Finset.range b := by
        rw [ext_lt l hk]; simp
      simp [tgt, h, Finset.card_erase_of_mem hmem]; omega
  refine le_trans (Finset.card_le_card_of_injOn (fun u : Node c b => lab u k.val) ?_ ?_) htgt
  · intro u hu
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_pathStable] at hu
    obtain ⟨⟨h1, h2⟩, rfl⟩ := hu
    simp only [Finset.mem_coe, tgt]
    have hl : lab u u.1.val < b := by rw [lab_lt u (by omega)]; exact (u.2 _).isLt
    split_ifs with h
    · simpa using hl
    · simp only [Finset.mem_erase, Finset.mem_range]
      refine ⟨?_, hl⟩
      simp only [depth] at h2
      rcases h2 with h2 | h2
      · exact absurd h2 h
      · simpa using h2
  · intro u hu w hw h
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_pathStable] at hu hw
    obtain ⟨⟨hu1, -⟩, hku⟩ := hu
    obtain ⟨⟨hw1, -⟩, hkw⟩ := hw
    have hd : depth u = depth w := by simp [depth, hku, hkw]
    refine node_eq_of u w hd (fun t ht => ?_)
    rcases Nat.lt_or_ge t (depth u - 1) with h' | h'
    · rw [hu1 t h', hw1 t (by omega)]
    · have ht' : t = k.val := by simp only [depth] at ht h'; rw [← hku]; omega
      subst ht'
      exact h

/-- The prefix of length `k` of a full word. -/
def pre (l : Fin c → Fin b) (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ c) : Node c b :=
  ⟨⟨k - 1, by omega⟩, fun t => l ⟨t.val, by have := t.isLt; simp only at this; omega⟩⟩

theorem depth_pre (l : Fin c → Fin b) (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ c) :
    depth (pre l k h1 h2) = k := by
  simp [depth, pre]; omega

theorem lab_pre (l : Fin c → Fin b) (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ c) {t : ℕ}
    (ht : t < k) :
    lab (pre l k h1 h2) t = ext l t := by
  have : t < (pre l k h1 h2).1.val + 1 := by simp [pre]; omega
  rw [lab_lt _ this, ext_lt l (by omega)]
  rfl

/-- A full word extending a node (padded with `0`). -/
def extendOf (u : Node c b) (hb : 0 < b) : Fin c → Fin b :=
  fun t => if h : t.val < u.1.val + 1 then u.2 ⟨t.val, h⟩ else ⟨0, hb⟩

theorem ext_extendOf (u : Node c b) (hb : 0 < b) {t : ℕ} (ht : t < depth u) :
    ext (extendOf u hb) t = lab u t := by
  have htc : t < c := lt_of_lt_of_le ht (depth_le u)
  have ht' : t < u.1.val + 1 := ht
  rw [ext_lt _ htc, lab_lt u ht']
  simp [extendOf, ht']

theorem cover_clique (u : Node c b) (hb : 0 < b) : u ∈ pathClique (extendOf u hb) := by
  rw [mem_pathClique]
  intro t ht
  exact (ext_extendOf u hb ht).symm

/-- A letter different from `x`, when `b ≥ 2`. -/
def flip (hb : 2 ≤ b) (x : Fin b) : Fin b :=
  if x.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩

theorem flip_ne (hb : 2 ≤ b) (x : Fin b) : (flip hb x : ℕ) ≠ x.val := by
  unfold flip; split_ifs with h <;> simp <;> omega

theorem cover_stable (u : Node c b) (hb : 2 ≤ b) : ∃ l, u ∈ pathStable l := by
  by_cases hc : depth u = c
  · refine ⟨extendOf u (by omega), ?_⟩
    rw [mem_pathStable]
    exact ⟨fun t ht => (ext_extendOf u (by omega) (by omega)).symm, Or.inl hc⟩
  · have hdu := depth_le u
    have h1 := one_le_depth u
    let i : Fin c := ⟨depth u - 1, by omega⟩
    let l := Function.update (extendOf u (by omega)) i (flip hb ((extendOf u (by omega)) i))
    refine ⟨l, ?_⟩
    rw [mem_pathStable]
    refine ⟨fun t ht => ?_, Or.inr ?_⟩
    · have htc : t < c := by omega
      rw [ext_lt l htc]
      have hne : (⟨t, htc⟩ : Fin c) ≠ i := by
        intro h; rw [Fin.ext_iff] at h; simp [i] at h; omega
      simp only [l, Function.update_of_ne hne]
      rw [← ext_lt _ htc, ext_extendOf u _ (by omega)]
    · rw [ext_lt l (show depth u - 1 < c by omega)]
      have : (⟨depth u - 1, by omega⟩ : Fin c) = i := rfl
      rw [this]
      simp only [l, Function.update_self]
      have e : ((extendOf u (by omega)) i : ℕ) = lab u (depth u - 1) := by
        rw [← ext_lt _ (show depth u - 1 < c by omega), ext_extendOf u _ (by omega)]
      rw [← e]
      exact (flip_ne hb _).symm

theorem meet_path (l m : Fin c → Fin b) (hc : 1 ≤ c) :
    ∃ v, v ∈ pathClique l ∧ v ∈ pathStable m := by
  classical
  by_cases h : ∃ t, t + 1 < c ∧ ext l t ≠ ext m t
  · let j := Nat.find h
    have hj : j + 1 < c ∧ ext l j ≠ ext m j := Nat.find_spec h
    have hmin : ∀ t < j, ¬ (t + 1 < c ∧ ext l t ≠ ext m t) := fun t ht => Nat.find_min h ht
    refine ⟨pre l (j + 1) (by omega) (by omega), ?_, ?_⟩
    · rw [mem_pathClique, depth_pre]
      intro t ht; exact lab_pre l _ _ _ ht
    · rw [mem_pathStable, depth_pre]
      refine ⟨fun t ht => ?_, Or.inr ?_⟩
      · rw [lab_pre l _ _ _ (by omega)]
        have := hmin t (by omega)
        push Not at this
        exact this (by omega)
      · simp only [Nat.add_sub_cancel]
        rw [lab_pre l _ _ _ (by omega)]
        exact hj.2
  · push Not at h
    refine ⟨pre l c hc le_rfl, ?_, ?_⟩
    · rw [mem_pathClique, depth_pre]
      intro t ht; exact lab_pre l _ _ _ ht
    · rw [mem_pathStable, depth_pre]
      refine ⟨fun t ht => ?_, Or.inl rfl⟩
      rw [lab_pre l _ _ _ (by omega)]
      exact h t (by omega)

theorem sum_range_eq_sum_Icc (b c : ℕ) :
    ∑ k ∈ Finset.range c, b ^ (k + 1) = ∑ i ∈ Finset.Icc 1 c, b ^ i := by
  induction c with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

theorem card_node (c b : ℕ) : Fintype.card (Node c b) = ∑ i ∈ Finset.Icc 1 c, b ^ i := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k => b ^ (k + 1)) c]
  exact sum_range_eq_sum_Icc b c

/-- **Lower bound construction.** For `1 ≤ c` and `s ≥ c + 1`, put
`b = ⌊(s - 1)/c⌋ + 1`. Then some finite simple graph has a normal cover by
cliques of size at most `c` and stable sets of size at most `s`, and has
exactly `b + b^2 + ⋯ + b^c` vertices. -/
theorem exists_normalCover_card_eq (c s : ℕ) (hc : 1 ≤ c) (hs : c + 1 ≤ s) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (C S : Finset (Finset V)),
      IsNormalCover G C S ∧ (∀ K ∈ C, K.card ≤ c) ∧ (∀ T ∈ S, T.card ≤ s) ∧
      Fintype.card V = ∑ i ∈ Finset.Icc 1 c, ((s - 1) / c + 1) ^ i := by
  classical
  set q := (s - 1) / c with hq
  have hq1 : 1 ≤ q := Nat.div_pos (by omega) (by omega)
  have hcq : c * q ≤ s - 1 := Nat.mul_div_le (s - 1) c
  refine ⟨Node c (q + 1), inferInstance, treeGraph c (q + 1),
    Finset.univ.image pathClique, Finset.univ.image pathStable, ?_, ?_, ?_, card_node _ _⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro K hK
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hK
      exact pathClique_isClique l
    · intro T hT
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hT
      exact pathStable_isIndepSet l
    · intro v
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ _), cover_clique v (by omega)⟩
    · intro v
      obtain ⟨l, hl⟩ := cover_stable v (show 2 ≤ q + 1 by omega)
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ l), hl⟩
    · intro K hK T hT
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hK
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hT
      exact meet_path l m hc
  · intro K hK
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hK
    exact pathClique_card l
  · intro T hT
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hT
    have := pathStable_card l q rfl hc
    omega

#print axioms card_le_sum_pow
#print axioms exists_normalCover_card_eq

end GajserMoharNormalCover

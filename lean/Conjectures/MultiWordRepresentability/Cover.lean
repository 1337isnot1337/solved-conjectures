import Conjectures.MultiWordRepresentability.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Coverings by spanning graphs

`coverNumber P G` is defined with subgraphs that may have fewer vertices than `G`. For the
two properties that we use, isolated vertices can be added and removed, so spanning
coverings `Cov` give the same numbers.
-/

namespace MultiWordRepresentability

open Relation SimpleGraph

universe u v w

/-- `G` is the union of the `k` spanning graphs `H i`, which have the property `P`. -/
def Cov (P : ∀ V : Type u, SimpleGraph V → Prop) (k : ℕ) {V : Type u} (G : SimpleGraph V) :
    Prop :=
  ∃ H : Fin k → SimpleGraph V, (∀ i, P V (H i)) ∧ ∀ x y, G.Adj x y ↔ ∃ i, (H i).Adj x y

/-- The property is preserved by adding isolated vertices and by pulling back, and it holds
for stars. -/
structure Closed (P : ∀ V : Type u, SimpleGraph V → Prop) : Prop where
  comap : ∀ {V W : Type u} {G : SimpleGraph V} (f : W → V), P V G → P W (G.comap f)
  map : ∀ {V W : Type u} {G : SimpleGraph V} (f : V ↪ W), P V G → P W (G.map f)
  comp : ∀ {V : Type u} {G : SimpleGraph V}, IsComparability G → P V G

theorem closed_semi : Closed (fun V : Type u => Semi (V := V)) :=
  ⟨fun f h => h.comap f, fun f h => h.map f, fun h => h.semi⟩

theorem closed_comparability : Closed (fun V : Type u => IsComparability (V := V)) :=
  ⟨fun f h => h.comap f, fun f h => h.map f, fun h => h⟩

/-- The star formed by the edges of `G` at `v`, with isolated vertices. -/
def star {V : Type u} (G : SimpleGraph V) (v : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x = v ∨ y = v)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem isComparability_star {V : Type u} (G : SimpleGraph V) (v : V) :
    IsComparability (star G v) := by
  refine isComparability_iff.2 ⟨fun x y => G.Adj x y ∧ x = v, fun x h => h.1.ne rfl, ?_, ?_⟩
  · rintro x y z ⟨h, rfl⟩ ⟨-, rfl⟩
    exact absurd h (G.loopless.irrefl _)
  · intro x y
    simp only [star, G.adj_comm y x]
    tauto

theorem isComparability_bot {V : Type u} : IsComparability (⊥ : SimpleGraph V) :=
  isComparability_iff.2 ⟨fun _ _ => False, by simp, by simp, by simp⟩

section

variable {P : ∀ V : Type u, SimpleGraph V → Prop} {V : Type u} {G : SimpleGraph V}

theorem Cov.mono (hP : Closed P) {k l : ℕ} (hkl : k ≤ l) (h : Cov P k G) : Cov P l G := by
  obtain ⟨H, h1, h2⟩ := h
  refine ⟨fun i => if hi : i.val < k then H ⟨i, hi⟩ else ⊥, fun i => ?_, fun x y => ?_⟩
  · dsimp only
    split_ifs
    · exact h1 _
    · exact hP.comp isComparability_bot
  · rw [h2]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨⟨i, i.2.trans_le hkl⟩, by simpa using hi⟩
    · rintro ⟨i, hi⟩
      by_cases h : i.val < k
      · exact ⟨⟨i, h⟩, by simpa [h] using hi⟩
      · simp [h] at hi

/-- Coverings indexed by an arbitrary finite type. -/
theorem cov_of_fintype {ι : Type*} [Fintype ι] {k : ℕ} (hk : Fintype.card ι = k)
    (H : ι → SimpleGraph V) (h1 : ∀ i, P V (H i))
    (h2 : ∀ x y, G.Adj x y ↔ ∃ i, (H i).Adj x y) : Cov P k G := by
  let e : Fin k ≃ ι := (finCongr hk.symm).trans (Fintype.equivFin ι).symm
  refine ⟨fun i => H (e i), fun i => h1 _, fun x y => ?_⟩
  rw [h2]
  exact e.symm.exists_congr_left

theorem Cov.comap (hP : Closed P) {W : Type u} {k : ℕ} (h : Cov P k G) (f : W → V) :
    Cov P k (G.comap f) := by
  obtain ⟨H, h1, h2⟩ := h
  exact ⟨fun i => (H i).comap f, fun i => hP.comap f (h1 i), fun x y => h2 _ _⟩

theorem exists_cov [Finite V] (hP : Closed P) (G : SimpleGraph V) : ∃ k, Cov P k G := by
  have := Fintype.ofFinite V
  refine ⟨_, cov_of_fintype (ι := V) rfl (star G) (fun v => hP.comp (isComparability_star G v))
    fun x y => ⟨fun h => ⟨x, h, .inl rfl⟩, fun ⟨_, h⟩ => h.1⟩⟩

theorem cover_iff (hP : Closed P) (G : SimpleGraph V) (k : ℕ) :
    (∃ H : Fin k → G.Subgraph, ⨆ i, H i = ⊤ ∧ ∀ i, P _ (H i).coe) ↔
      (Nonempty V → 0 < k) ∧ Cov P k G := by
  constructor
  · rintro ⟨H, h1, h2⟩
    refine ⟨fun ⟨v⟩ => ?_, fun i => (H i).spanningCoe, fun i => ?_, fun x y => ?_⟩
    · have hv : v ∈ (⨆ i, H i).verts := by rw [h1]; trivial
      rw [Subgraph.verts_iSup, Set.mem_iUnion] at hv
      obtain ⟨i, -⟩ := hv
      exact i.pos
    · have := hP.map (Function.Embedding.subtype _) (h2 i)
      convert this using 1
      ext x y
      simp only [Subgraph.spanningCoe_adj, SimpleGraph.map_adj, Subgraph.coe_adj,
        Function.Embedding.subtype_apply]
      constructor
      · intro h
        exact ⟨⟨x, h.fst_mem⟩, ⟨y, h.snd_mem⟩, h, rfl, rfl⟩
      · rintro ⟨a, b, h, rfl, rfl⟩
        exact h
    · have : G.Adj x y ↔ (⨆ i, H i).Adj x y := by rw [h1]; rfl
      rw [this, Subgraph.iSup_adj]
      rfl
  · rintro ⟨h0, H, h1, h2⟩
    have hle : ∀ i, H i ≤ G := fun i x y h => (h2 x y).2 ⟨i, h⟩
    refine ⟨fun i => toSubgraph (H i) (hle i), ?_, fun i => ?_⟩
    · refine Subgraph.ext ?_ ?_
      · ext v
        rw [Subgraph.verts_iSup, Set.mem_iUnion]
        exact ⟨fun _ => trivial, fun _ => ⟨⟨0, h0 ⟨v⟩⟩, trivial⟩⟩
      · ext x y
        rw [Subgraph.iSup_adj]
        exact (h2 x y).symm
    · exact hP.comap Subtype.val (h1 i)

theorem coverNumber_le_iff [Finite V] (hP : Closed P) (G : SimpleGraph V) (k : ℕ) :
    coverNumber P G ≤ k ↔ (Nonempty V → 0 < k) ∧ Cov P k G := by
  have hne : {k | ∃ H : Fin k → G.Subgraph, ⨆ i, H i = ⊤ ∧ ∀ i, P _ (H i).coe}.Nonempty := by
    obtain ⟨k, hk⟩ := exists_cov hP G
    exact ⟨k + 1, (cover_iff hP G _).2 ⟨fun _ => k.succ_pos, hk.mono hP k.le_succ⟩⟩
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := (cover_iff hP G _).1 (Nat.sInf_mem hne)
    exact ⟨fun hv => (h1 hv).trans_le h, h2.mono hP h⟩
  · intro h
    exact Nat.sInf_le ((cover_iff hP G k).2 h)

end

section

variable {V : Type u} {W : Type u} {G : SimpleGraph V}

theorem mu_eq [Finite V] (G : SimpleGraph V) :
    mu G = coverNumber (fun V : Type u => Semi (V := V)) G := by
  unfold mu coverNumber
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq, isWordRep_iff_semi]

theorem mu_le_iff [Finite V] [Nonempty V] (G : SimpleGraph V) (k : ℕ) :
    mu G ≤ k ↔ 0 < k ∧ Cov (fun V : Type u => Semi (V := V)) k G := by
  rw [mu_eq, coverNumber_le_iff closed_semi]
  simp [*]

theorem cc_le_iff [Finite V] [Nonempty V] (G : SimpleGraph V) (k : ℕ) :
    cc G ≤ k ↔ 0 < k ∧ Cov (fun V : Type u => IsComparability (V := V)) k G := by
  unfold cc
  rw [coverNumber_le_iff closed_comparability]
  simp [*]

theorem mu_pos [Finite V] [Nonempty V] (G : SimpleGraph V) : 0 < mu G :=
  ((mu_le_iff G _).1 le_rfl).1

theorem mu_cov [Finite V] [Nonempty V] (G : SimpleGraph V) :
    Cov (fun V : Type u => Semi (V := V)) (mu G) G := ((mu_le_iff G _).1 le_rfl).2

theorem cc_cov [Finite V] [Nonempty V] (G : SimpleGraph V) :
    Cov (fun V : Type u => IsComparability (V := V)) (cc G) G := ((cc_le_iff G _).1 le_rfl).2

/-- Every comparability graph is word-representable, so `μ ≤ c`. -/
theorem mu_le_cc [Finite V] [Nonempty V] (G : SimpleGraph V) : mu G ≤ cc G := by
  obtain ⟨h0, H, h1, h2⟩ := (cc_le_iff G _).1 le_rfl
  exact (mu_le_iff G _).2 ⟨h0, H, fun i => (h1 i).semi, h2⟩

theorem mu_eq_one_iff [Finite V] [Nonempty V] : mu G = 1 ↔ Semi G := by
  constructor
  · intro h
    obtain ⟨-, H, h1, h2⟩ := (mu_le_iff G _).1 h.le
    have : G = H 0 := by ext x y; rw [h2]; simp
    exact this ▸ h1 0
  · intro h
    exact le_antisymm ((mu_le_iff G _).2 ⟨one_pos, fun _ => G, fun _ => h, by simp⟩) (mu_pos G)

theorem coverNumber_of_isEmpty {P : ∀ V : Type u, SimpleGraph V → Prop} (hP : Closed P)
    [IsEmpty V] (G : SimpleGraph V) : coverNumber P G = 0 := by
  have := (coverNumber_le_iff hP G 0).2
    ⟨fun h => absurd h (by simpa using ‹IsEmpty V›), Fin.elim0, fun i => i.elim0,
      fun x => isEmptyElim x⟩
  omega

/-- Induced subgraphs do not have larger covering numbers. -/
theorem coverNumber_comap_le {P : ∀ V : Type u, SimpleGraph V → Prop} (hP : Closed P)
    [Finite V] [Finite W] (G : SimpleGraph V) (f : W → V) :
    coverNumber P (G.comap f) ≤ coverNumber P G := by
  obtain ⟨h1, h2⟩ := (coverNumber_le_iff hP G _).1 le_rfl
  exact (coverNumber_le_iff hP _ _).2 ⟨fun ⟨w⟩ => h1 ⟨f w⟩, h2.comap hP f⟩

theorem mu_comap_le {W : Type v} [Finite V] [Finite W] [Nonempty W] (G : SimpleGraph V)
    (f : W → V) : mu (G.comap f) ≤ mu G := by
  have : Nonempty V := ⟨f (Classical.arbitrary W)⟩
  obtain ⟨H, h1, h2⟩ := mu_cov G
  exact (mu_le_iff _ _).2 ⟨mu_pos G, fun i => (H i).comap f, fun i => (h1 i).comap f,
    fun x y => h2 _ _⟩

theorem cc_comap_le {W : Type v} [Finite V] [Finite W] [Nonempty W] (G : SimpleGraph V)
    (f : W → V) : cc (G.comap f) ≤ cc G := by
  have : Nonempty V := ⟨f (Classical.arbitrary W)⟩
  obtain ⟨h0, H, h1, h2⟩ := (cc_le_iff G _).1 le_rfl
  exact (cc_le_iff _ _).2 ⟨h0, fun i => (H i).comap f, fun i => (h1 i).comap f, fun x y => h2 _ _⟩

/-- Deleting a vertex lowers a covering number by at most one. -/
theorem Cov.succ {P : ∀ V : Type u, SimpleGraph V → Prop} (hP : Closed P) {k : ℕ} (v : V)
    (h : Cov P k (G.induce {x | x ≠ v})) : Cov P (k + 1) G := by
  obtain ⟨H, h1, h2⟩ := h
  refine cov_of_fintype (ι := Option (Fin k)) (by simp)
    (fun i => i.elim (star G v) fun i => (H i).map (Function.Embedding.subtype _)) ?_ ?_
  · rintro (_ | i)
    · exact hP.comp (isComparability_star G v)
    · exact hP.map _ (h1 i)
  · intro x y
    constructor
    · intro h
      by_cases hx : x = v ∨ y = v
      · exact ⟨none, h, hx⟩
      · push Not at hx
        obtain ⟨i, hi⟩ := (h2 ⟨x, hx.1⟩ ⟨y, hx.2⟩).1 h
        exact ⟨some i, (SimpleGraph.map_adj _ _ _ _).2 ⟨_, _, hi, rfl, rfl⟩⟩
    · rintro ⟨_ | i, h⟩
      · exact h.1
      · obtain ⟨a, b, h', rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).1 h
        exact (h2 a b).2 ⟨i, h'⟩

/-- **(F7)** for both covering numbers. -/
theorem coverNumber_le_succ {P : ∀ V : Type u, SimpleGraph V → Prop} (hP : Closed P) [Finite V]
    (G : SimpleGraph V) (v : V) :
    coverNumber P G ≤ coverNumber P (G.induce {x | x ≠ v}) + 1 :=
  (coverNumber_le_iff hP _ _).2 ⟨fun _ => Nat.succ_pos _,
    ((coverNumber_le_iff hP _ _).1 le_rfl).2.succ hP v⟩

/-- **(F7)** for `μ`. -/
theorem mu_le_succ [Finite V] (G : SimpleGraph V) (v : V) :
    mu G ≤ mu (G.induce {x | x ≠ v}) + 1 := by
  rw [mu_eq, mu_eq]
  exact coverNumber_le_succ closed_semi G v

/-- **(F7)** for `c`. -/
theorem cc_le_succ [Finite V] (G : SimpleGraph V) (v : V) :
    cc G ≤ cc (G.induce {x | x ≠ v}) + 1 := coverNumber_le_succ closed_comparability G v

/-- Every value `b ≥ 1` up to the covering number of `G` is attained by an induced subgraph
in which some vertex can be deleted to lower the number. -/
theorem exists_critical {P : ∀ V : Type u, SimpleGraph V → Prop} (hP : Closed P) [Finite V]
    (G : SimpleGraph V) {b : ℕ} (hb : 1 ≤ b) (h : b ≤ coverNumber P G) :
    ∃ s : Set V, coverNumber P (G.induce s) = b ∧
      ∃ v : s, coverNumber P ((G.induce s).induce {x | x ≠ v}) ≤ b - 1 := by
  obtain ⟨s, hs, hmin⟩ := Set.exists_min_image {s : Set V | b ≤ coverNumber P (G.induce s)}
    Set.ncard (Set.toFinite _) ⟨Set.univ, h.trans (coverNumber_comap_le hP
      (G.induce Set.univ) fun v => ⟨v, trivial⟩)⟩
  have hne : Nonempty s := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have := coverNumber_of_isEmpty hP (G.induce s)
    have : b ≤ coverNumber P (G.induce s) := hs
    omega
  obtain ⟨v⟩ := hne
  have h1 : coverNumber P ((G.induce s).induce {x | x ≠ v}) ≤ b - 1 := by
    have h2 : ¬ b ≤ coverNumber P (G.induce (s \ {v.1})) := fun h =>
      absurd (hmin _ h) (not_le.2 (Set.ncard_sdiff_singleton_lt_of_mem v.2 (Set.toFinite _)))
    have h3 := coverNumber_comap_le hP (G.induce (s \ {v.1}))
      (fun x : {x : s | x ≠ v} => ⟨x.1.1, x.1.2, fun h => x.2 (Subtype.ext h)⟩)
    have h4 : coverNumber P ((G.induce s).induce {x | x ≠ v}) ≤
      coverNumber P (G.induce (s \ {v.1})) := h3
    omega
  refine ⟨s, le_antisymm ?_ hs, v, h1⟩
  have := coverNumber_le_succ hP (G.induce s) v
  omega

/-- A graph covered by `k` bipartite graphs has a proper colouring with `2 ^ k` colours. -/
theorem colorable_two_pow {ι : Type*} [Fintype ι] {V : Type v} {G : SimpleGraph V}
    (H : ι → SimpleGraph V) (h : ∀ i, (H i).Colorable 2)
    (hG : ∀ x y, G.Adj x y → ∃ i, (H i).Adj x y) : G.Colorable (2 ^ Fintype.card ι) := by
  classical
  let C : ∀ i, (H i).Coloring (Fin 2) := fun i => (h i).some
  have : G.Coloring (ι → Fin 2) := Coloring.mk (fun x i => C i x) fun {x y} hxy he => by
    obtain ⟨i, hi⟩ := hG x y hxy
    exact (C i).valid hi (congrFun he i)
  simpa using this.colorable

/-- **(F6)**, first inequality: `χ(G) ≤ 2 ^ c(G)` for triangle-free `G`. -/
theorem colorable_two_pow_cc [Finite V] [Nonempty V] (ht : G.CliqueFree 3) :
    G.Colorable (2 ^ cc G) := by
  obtain ⟨H, h1, h2⟩ := cc_cov G
  simpa using colorable_two_pow H (fun i => (h1 i).colorable
    (ht.anti fun x y h => (h2 x y).2 ⟨i, h⟩)) fun x y => (h2 x y).1

end

end MultiWordRepresentability

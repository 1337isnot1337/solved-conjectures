import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Hitting sets, complements and clique blow-ups

The final existence result assumes a uniform estimate for sets avoiding a maximum independent set.
-/

namespace DensityFolkman

open scoped Classical

open Finset SimpleGraph

noncomputable section

/-- Predicate that a finite simple graph has independence number `s`:
there exists an independent set of cardinality `s`, and every independent set
has cardinality at most `s`. -/
def HasIndepNum {V : Type*} [Fintype V] (G : SimpleGraph V) (s : ℕ) : Prop :=
  (∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ I.card = s) ∧
  (∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ s)

/-- `HittingSet G s T` means `T` meets every independent set of `G` of size `s`. -/
def HittingSet {V : Type*} [DecidableEq V] (G : SimpleGraph V) (s : ℕ) (T : Finset V) : Prop :=
  ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card = s → (I ∩ T).Nonempty

/-- `AvoidsMaxIndep G s W` means `W` contains no independent set of `G` of size `s`. -/
def AvoidsMaxIndep {V : Type*} (G : SimpleGraph V) (s : ℕ) (W : Finset V) : Prop :=
  ∀ I : Finset V, I ⊆ W → G.IsIndepSet (I : Set V) → I.card < s

/-- `HasHittingAtLeast G s h` means every hitting set of `s`-element independent
sets has cardinality at least `h`, equivalently every subset `W` avoiding
`s`-element independent sets has size at most `|V| - h`. -/
def HasHittingAtLeast {V : Type*} [DecidableEq V] (G : SimpleGraph V) (s h : ℕ) : Prop :=
  ∀ T : Finset V, HittingSet G s T → h ≤ T.card

/-- Complement equivalence: `W` avoids `s`-element independent sets iff `Wᶜ`
hits every `s`-element independent set. -/
lemma avoidsMaxIndep_iff_hittingSet_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s : ℕ) (W : Finset V) :
    AvoidsMaxIndep G s W ↔ HittingSet G s Wᶜ := by
  constructor
  · intro hW I hI hcard
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsub : I ⊆ W := by
      intro v hv
      by_contra hvW
      have hvC : v ∈ Wᶜ := Finset.mem_compl.mpr hvW
      have : v ∈ I ∩ Wᶜ := Finset.mem_inter.mpr ⟨hv, hvC⟩
      rw [hempty] at this
      exact Finset.notMem_empty v this
    have hlt := hW I hsub hI
    omega
  · intro hT I hsub hI
    by_contra hge
    push Not at hge
    obtain ⟨I', hI'sub, hI'card⟩ := Finset.exists_subset_card_eq hge
    have hI'ind : G.IsIndepSet (I' : Set V) :=
      hI.mono (Finset.coe_subset.mpr hI'sub)
    obtain ⟨v, hv⟩ := hT I' hI'ind hI'card
    rcases Finset.mem_inter.mp hv with ⟨hvI', hvC⟩
    exact (Finset.mem_compl.mp hvC) (hsub (hI'sub hvI'))

/-- Characterization of `HasHittingAtLeast G s h` in terms of `n - h`: every
set avoiding an `s`-element independent set has cardinality at most `|V| - h`. -/
lemma hasHittingAtLeast_iff_avoids_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s h : ℕ) (hh : h ≤ Fintype.card V) :
    HasHittingAtLeast G s h ↔
      ∀ W : Finset V, AvoidsMaxIndep G s W → W.card ≤ Fintype.card V - h := by
  constructor
  · intro hhit W hW
    have hT := (avoidsMaxIndep_iff_hittingSet_compl G s W).mp hW
    have hle := hhit Wᶜ hT
    have hsum : W.card + Wᶜ.card = Fintype.card V := Finset.card_add_card_compl W
    omega
  · intro havoid T hT
    have hW : AvoidsMaxIndep G s Tᶜ := by
      rw [avoidsMaxIndep_iff_hittingSet_compl, compl_compl]
      exact hT
    have hle := havoid Tᶜ hW
    have hsum : T.card + Tᶜ.card = Fintype.card V := Finset.card_add_card_compl T
    omega

/-- Vertex Folkman property: `H` is `K_{k+1}`-free and every `r`-coloring of
`V` yields a monochromatic `k`-clique. -/
def VertexFolkmanGraph {V : Type*} (H : SimpleGraph V) (r k : ℕ) : Prop :=
  H.CliqueFree (k + 1) ∧
  ∀ c : V → Fin r, ∃ (col : Fin r) (K : Finset V),
    H.IsNClique k K ∧ ∀ v ∈ K, c v = col

/-- Single-graph density Folkman property (Hàn–Rödl–Szabó): `H` is `K_{k+1}`-free
and every vertex subset of size at least `|V| / r` (in the integer form
`r * S.card ≥ Fintype.card V`) contains a `k`-clique. -/
def DensityFolkmanGraph {V : Type*} [Fintype V] (H : SimpleGraph V) (r k : ℕ) : Prop :=
  H.CliqueFree (k + 1) ∧
  ∀ S : Finset V, Fintype.card V ≤ r * S.card →
    ∃ K : Finset V, K ⊆ S ∧ H.IsNClique k K

/-- Erdős–Rogers witness: `H` is `K_{s+1}`-free and every subset `W` containing
no `s`-clique has cardinality at most `m`. -/
def ErdosRogersGraph {V : Type*} (H : SimpleGraph V) (s m : ℕ) : Prop :=
  H.CliqueFree (s + 1) ∧
  ∀ W : Finset V, (∀ K : Finset V, K ⊆ W → ¬ H.IsNClique s K) → W.card ≤ m

/-- Complement duality: independent sets in `G` are cliques in `Gᶜ`. -/
lemma isClique_compl_iff_isIndepSet {V : Type*} (G : SimpleGraph V) (s : Set V) :
    Gᶜ.IsClique s ↔ G.IsIndepSet s := by
  constructor
  · intro h x hx y hy hne hadj
    exact (h hx hy hne).2 hadj
  · intro h x hx y hy hne
    exact ⟨hne, h hx hy hne⟩

/-- Complement duality for `IsNClique`. -/
lemma isNClique_compl_iff {V : Type*} (G : SimpleGraph V) (k : ℕ) (K : Finset V) :
    Gᶜ.IsNClique k K ↔ G.IsIndepSet (K : Set V) ∧ K.card = k := by
  rw [SimpleGraph.isNClique_iff, isClique_compl_iff_isIndepSet]

/-- If `G` has `α(G) ≤ s`, then `Gᶜ` is `K_{s+1}`-free. -/
lemma cliqueFree_compl_of_indep_le {V : Type*} [Fintype V] (G : SimpleGraph V) (s : ℕ)
    (hle : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ s) :
    Gᶜ.CliqueFree (s + 1) := by
  intro K hK
  rw [isNClique_compl_iff] at hK
  have := hle K hK.1
  omega

/-- Complement translation from hitting number to Erdős–Rogers bound. -/
theorem erdosRogers_compl_of_hitting {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s m : ℕ)
    (hα : HasIndepNum G s)
    (hm : ∀ W : Finset V, AvoidsMaxIndep G s W → W.card ≤ m) :
    ErdosRogersGraph Gᶜ s m := by
  refine ⟨cliqueFree_compl_of_indep_le G s hα.2, ?_⟩
  intro W hnoK
  apply hm W
  intro I hsub hI
  by_contra hge
  push Not at hge
  obtain ⟨K, hKsub, hKcard⟩ := Finset.exists_subset_card_eq hge
  have hKind : G.IsIndepSet (K : Set V) := hI.mono (Finset.coe_subset.mpr hKsub)
  exact hnoK K (hKsub.trans hsub) ((isNClique_compl_iff G s K).mpr ⟨hKind, hKcard⟩)

/-- Middle inequality (`density-folkman.md`): every density Folkman witness is
also a vertex Folkman witness, via the largest color class. -/
theorem vertexFolkman_of_densityFolkman {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {r k : ℕ} (hr : 0 < r)
    (hD : DensityFolkmanGraph H r k) :
    VertexFolkmanGraph H r k := by
  refine ⟨hD.1, ?_⟩
  intro c
  let fiber : Fin r → Finset V := fun col => Finset.univ.filter (fun v => c v = col)
  have hsum : ∑ col : Fin r, (fiber col).card = Fintype.card V := by
    simpa [fiber] using
      (Finset.card_eq_sum_card_fiberwise
        (f := c) (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset (Fin r)))
        (fun _ _ => Finset.mem_univ _)).symm
  have hne : (Finset.univ : Finset (Fin r)).Nonempty :=
    ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  obtain ⟨col, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin r))
    (fun col => (fiber col).card) hne
  have hlarge : Fintype.card V ≤ r * (fiber col).card := by
    calc Fintype.card V
        = ∑ col' : Fin r, (fiber col').card := hsum.symm
      _ ≤ ∑ _col' : Fin r, (fiber col).card :=
          Finset.sum_le_sum (fun col' _ => hmax col' (Finset.mem_univ col'))
      _ = r * (fiber col).card := by simp
  obtain ⟨K, hKsub, hKclique⟩ := hD.2 (fiber col) hlarge
  refine ⟨col, K, hKclique, fun v hv => ?_⟩
  exact (Finset.mem_filter.mp (hKsub hv)).2

/-- Lower bound (`density-folkman.md`): no graph on at most `r * (k - 1)`
vertices can satisfy `VertexFolkmanGraph H r k` (for `r ≥ 1`, `k ≥ 1`). -/
theorem vertexFolkman_card_lower {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    (hF : VertexFolkmanGraph H r k) :
    r * (k - 1) + 1 ≤ Fintype.card V := by
  by_contra hlt
  push Not at hlt
  have hle : Fintype.card V ≤ r * (k - 1) := Nat.lt_succ_iff.mp hlt
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let c : V → Fin r := fun v =>
    ⟨(e v).1 % r, Nat.mod_lt _ hr⟩
  obtain ⟨col, K, hKclique, hKcol⟩ := hF.2 c
  have hcardK : K.card = k := hKclique.2
  have hsub : K.image (fun v => (e v).1 / r) ⊆ Finset.range (k - 1) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨v, _, rfl⟩
    rw [Finset.mem_range]
    have hlt_v : (e v).1 < r * (k - 1) := lt_of_lt_of_le (e v).2 hle
    exact Nat.div_lt_iff_lt_mul hr |>.mpr (by rw [Nat.mul_comm]; exact hlt_v)
  have hinj : Set.InjOn (fun v => (e v).1 / r) (K : Set V) := by
    intro u hu v hv heq
    have hmod_u : (e u).1 % r = col.1 := congrArg Fin.val (hKcol u hu)
    have hmod_v : (e v).1 % r = col.1 := congrArg Fin.val (hKcol v hv)
    have hval : (e u).1 = (e v).1 := by
      have hu' := Nat.div_add_mod (e u).1 r
      have hv' := Nat.div_add_mod (e v).1 r
      dsimp only at heq
      rw [heq] at hu'
      omega
    exact e.injective (Fin.ext hval)
  have hcard_le : K.card ≤ k - 1 := by
    calc K.card
        = (K.image (fun v => (e v).1 / r)).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (k - 1)).card := Finset.card_le_card hsub
      _ = k - 1 := Finset.card_range (k - 1)
  omega

/-- Balanced clique blow-up (`lines.md` §6): given a projection `π : Fin n → Fin n₀`
that is surjective with every fiber of size at most `M`, define the blow-up graph
`G` where distinct `x, y` are adjacent iff `π x = π y` or `G₀.Adj (π x) (π y)`. -/
def cliqueBlowup {n n₀ : ℕ} (G₀ : SimpleGraph (Fin n₀)) (π : Fin n → Fin n₀) :
    SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ (π x = π y ∨ G₀.Adj (π x) (π y))
  symm := by
    constructor
    intro x y ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with heq | hadj
    · exact Or.inl heq.symm
    · exact Or.inr hadj.symm
  loopless := ⟨fun x hx => hx.1 rfl⟩

/-- An independent set in `cliqueBlowup G₀ π` injects into `Fin n₀` and maps to
an independent set of `G₀`. -/
lemma isIndepSet_cliqueBlowup {n n₀ : ℕ} (G₀ : SimpleGraph (Fin n₀))
    (π : Fin n → Fin n₀) (I : Finset (Fin n))
    (hI : (cliqueBlowup G₀ π).IsIndepSet (I : Set (Fin n))) :
    Set.InjOn π (I : Set (Fin n)) ∧ G₀.IsIndepSet ((I.image π : Finset (Fin n₀)) : Set (Fin n₀)) := by
  constructor
  · intro x hx y hy hxy
    by_contra hne
    exact hI hx hy hne ⟨hne, Or.inl hxy⟩
  · intro a ha b hb hab hadj
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
    have hne : x ≠ y := fun h => hab (congrArg π h)
    exact hI hx hy hne ⟨hne, Or.inr hadj⟩

/-- Blow-up preserves `HasIndepNum G₀ s` whenever `π` is surjective, and scales
the maximum `s`-independent-set-avoiding subset by at most the max fiber size `M`. -/
theorem cliqueBlowup_properties {n n₀ s m₀ M : ℕ}
    (G₀ : SimpleGraph (Fin n₀)) (π : Fin n → Fin n₀)
    (hsurj : Function.Surjective π)
    (hfiber : ∀ u : Fin n₀, (Finset.univ.filter (fun x => π x = u)).card ≤ M)
    (hα : HasIndepNum G₀ s)
    (havoid : ∀ W₀ : Finset (Fin n₀), AvoidsMaxIndep G₀ s W₀ → W₀.card ≤ m₀) :
    HasIndepNum (cliqueBlowup G₀ π) s ∧
    (∀ W : Finset (Fin n), AvoidsMaxIndep (cliqueBlowup G₀ π) s W → W.card ≤ M * m₀) := by
  constructor
  · constructor
    · obtain ⟨I₀, hI₀, hcard₀⟩ := hα.1
      choose sec hsec using hsurj
      refine ⟨I₀.image sec, ?_, ?_⟩
      · intro x hx y hy hne hadj
        rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
        have hab : a ≠ b := fun h => hne (congrArg sec h)
        rcases hadj.2 with heq | hG₀
        · rw [hsec a, hsec b] at heq; exact hab heq
        · rw [hsec a, hsec b] at hG₀; exact hI₀ ha hb hab hG₀
      · rw [Finset.card_image_of_injective _ (Function.RightInverse.injective hsec), hcard₀]
    · intro I hI
      obtain ⟨hinj, himg⟩ := isIndepSet_cliqueBlowup G₀ π I hI
      rw [← Finset.card_image_of_injOn hinj]
      exact hα.2 (I.image π) himg
  · intro W hW
    have hW₀ : AvoidsMaxIndep G₀ s (W.image π) := by
      intro I₀ hsub hI₀
      have hsec_ex : ∀ u ∈ I₀, ∃ x ∈ W, π x = u := fun u hu =>
        Finset.mem_image.mp (hsub hu)
      classical
      let f : Fin n₀ → Fin n := fun u =>
        if hu : u ∈ I₀ then (hsec_ex u hu).choose else (hsurj u).choose
      have hf_mem : ∀ u ∈ I₀, f u ∈ W := fun u hu => by
        simp only [f, dite_eq_left hu]
        exact (hsec_ex u hu).choose_spec.1
      have hf_eq : ∀ u ∈ I₀, π (f u) = u := fun u hu => by
        simp only [f, dite_eq_left hu]
        exact (hsec_ex u hu).choose_spec.2
      have hf_inj : Set.InjOn f (I₀ : Set (Fin n₀)) := by
        intro u hu v hv huv
        rw [← hf_eq u hu, ← hf_eq v hv, huv]
      have hI_ind : (cliqueBlowup G₀ π).IsIndepSet ((I₀.image f : Finset (Fin n)) : Set (Fin n)) := by
        intro x hx y hy hne hadj
        rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
        have hab : a ≠ b := fun h => hne (congrArg f h)
        rcases hadj.2 with heq | hG₀
        · rw [hf_eq a ha, hf_eq b hb] at heq; exact hab heq
        · rw [hf_eq a ha, hf_eq b hb] at hG₀; exact hI₀ ha hb hab hG₀
      have hI_sub : I₀.image f ⊆ W := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
        exact hf_mem a ha
      have hlt := hW (I₀.image f) hI_sub hI_ind
      rwa [Finset.card_image_of_injOn hf_inj] at hlt
    have hcard₀ : (W.image π).card ≤ m₀ := havoid (W.image π) hW₀
    have hdecomp : W.card = ∑ u ∈ W.image π, (W.filter (fun x => π x = u)).card :=
      Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem π hx)
    calc W.card
        = ∑ u ∈ W.image π, (W.filter (fun x => π x = u)).card := hdecomp
      _ ≤ ∑ u ∈ W.image π, (Finset.univ.filter (fun x => π x = u)).card :=
          Finset.sum_le_sum (fun u _ =>
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ W)))
      _ ≤ ∑ _u ∈ W.image π, M := Finset.sum_le_sum (fun u _ => hfiber u)
      _ = (W.image π).card * M := by simp
      _ ≤ m₀ * M := Nat.mul_le_mul_right M hcard₀
      _ = M * m₀ := Nat.mul_comm _ _

/-- Balanced surjection `Fin n → Fin n₀` with fiber size at most `⌈n / n₀⌉`
for `0 < n₀ ≤ n`, via `x ↦ x % n₀`. -/
def balancedProj {n n₀ : ℕ} (hn₀ : 0 < n₀) : Fin n → Fin n₀ :=
  fun x => ⟨x.1 % n₀, Nat.mod_lt x.1 hn₀⟩

lemma balancedProj_surjective {n n₀ : ℕ} (hn₀ : 0 < n₀) (hle : n₀ ≤ n) :
    Function.Surjective (balancedProj (n := n) hn₀) := by
  intro u
  refine ⟨⟨u.1, lt_of_lt_of_le u.2 hle⟩, ?_⟩
  exact Fin.ext (Nat.mod_eq_of_lt u.2)

lemma balancedProj_fiber_card_le {n n₀ : ℕ} (hn₀ : 0 < n₀) (u : Fin n₀) :
    (Finset.univ.filter (fun x : Fin n => balancedProj hn₀ x = u)).card ≤
      (n + n₀ - 1) / n₀ := by
  let S := Finset.univ.filter (fun x : Fin n => balancedProj hn₀ x = u)
  have hinj : Set.InjOn (fun x : Fin n => x.1 / n₀) (S : Set (Fin n)) := by
    intro x hx y hy hdiv
    have hx' : x.1 % n₀ = u.1 := congrArg Fin.val (Finset.mem_filter.mp hx).2
    have hy' : y.1 % n₀ = u.1 := congrArg Fin.val (Finset.mem_filter.mp hy).2
    apply Fin.ext
    have h₁ := Nat.div_add_mod x.1 n₀
    have h₂ := Nat.div_add_mod y.1 n₀
    dsimp only at hdiv
    rw [hdiv] at h₁
    omega
  have hsub : S.image (fun x : Fin n => x.1 / n₀) ⊆ Finset.range ((n + n₀ - 1) / n₀) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨x, _, rfl⟩
    rw [Finset.mem_range]
    have hlt : x.1 < n := x.2
    have hlt2 : x.1 / n₀ * n₀ ≤ x.1 := Nat.div_mul_le_self x.1 n₀
    have hlt3 : x.1 + 1 ≤ n := hlt
    have hmul : (x.1 / n₀ + 1) * n₀ ≤ n + n₀ - 1 := by
      have : x.1 / n₀ * n₀ ≤ n - 1 := by omega
      calc (x.1 / n₀ + 1) * n₀ = x.1 / n₀ * n₀ + n₀ := by ring
        _ ≤ n - 1 + n₀ := by omega
        _ = n + n₀ - 1 := by omega
    have hle_div : x.1 / n₀ + 1 ≤ (n + n₀ - 1) / n₀ :=
      (Nat.le_div_iff_mul_le hn₀).mpr hmul
    omega
  calc S.card
      = (S.image (fun x : Fin n => x.1 / n₀)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range ((n + n₀ - 1) / n₀)).card := Finset.card_le_card hsub
    _ = (n + n₀ - 1) / n₀ := Finset.card_range _

/-- Reduction from the uniform hitting theorem (`lines.md`) to the Hàn–Rödl–Szabó
density Folkman upper bound (`density-folkman.md`).

If there are constants `C ≥ 1` and `A : ℕ` such that for all `2 ≤ s ≤ n` there is
a graph `G` on `Fin n` with `HasIndepNum G s` and every `s`-avoiding subset `W`
having `(W.card : ℝ) ≤ C * (n : ℝ) ^ (2 / 3 : ℝ) * (s : ℝ) ^ (1 / 3 : ℝ) * (Real.log (2 * s)) ^ A`,
then for all `r, k ≥ 2` there exists a `DensityFolkmanGraph` (and hence
`VertexFolkmanGraph`) on `n` vertices with `n ≤ B * r^3 * k * (Real.log (2 * k))^B`. -/
theorem densityFolkman_of_uniformHitting
    (C : ℝ) (hC : 1 ≤ C) (A : ℕ)
    (hunif : ∀ n s : ℕ, 2 ≤ s → s ≤ n →
      ∃ G : SimpleGraph (Fin n),
        HasIndepNum G s ∧
        ∀ W : Finset (Fin n), AvoidsMaxIndep G s W →
          (W.card : ℝ) ≤ C * (n : ℝ) ^ (2 / 3 : ℝ) * (s : ℝ) ^ (1 / 3 : ℝ) *
            (Real.log (2 * (s : ℝ))) ^ A) :
    ∃ B : ℕ, 0 < B ∧ ∀ r k : ℕ, 2 ≤ r → 2 ≤ k →
      ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
        r * (k - 1) + 1 ≤ n ∧
        (n : ℝ) ≤ (B : ℝ) * (r : ℝ) ^ 3 * (k : ℝ) * (Real.log (2 * (k : ℝ))) ^ B ∧
        DensityFolkmanGraph H r k ∧
        VertexFolkmanGraph H r k := by
  let B₀ : ℕ := max (3 * A) (Nat.ceil (16 * C ^ 3) + 2)
  refine ⟨B₀, by omega, ?_⟩
  intro r k hr hk
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hlog_ge : (1 : ℝ) ≤ Real.log (2 * (k : ℝ)) := by
    have h4 : (4 : ℝ) ≤ 2 * (k : ℝ) := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have he : Real.exp 1 ≤ 4 := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log 4 := Real.log_le_log (Real.exp_pos 1) he
      _ ≤ Real.log (2 * (k : ℝ)) := Real.log_le_log (by norm_num) h4
  have hlog_pos : 0 < Real.log (2 * (k : ℝ)) := lt_of_lt_of_le zero_lt_one hlog_ge
  let M_real : ℝ := (2 * C) ^ 3 * (r : ℝ) ^ 2 * (k : ℝ) * (Real.log (2 * (k : ℝ))) ^ (3 * A)
  have hM_ge_k : (k : ℝ) ≤ M_real := by
    have h1 : (1 : ℝ) ≤ (2 * C) ^ 3 := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
      nlinarith
    have h3 : (1 : ℝ) ≤ (Real.log (2 * (k : ℝ))) ^ (3 * A) := one_le_pow₀ hlog_ge
    calc (k : ℝ) = 1 * 1 * (k : ℝ) * 1 := by ring
      _ ≤ (2 * C) ^ 3 * (r : ℝ) ^ 2 * (k : ℝ) * (Real.log (2 * (k : ℝ))) ^ (3 * A) := by
          gcongr
  let m : ℕ := Nat.ceil M_real
  let n : ℕ := r * m
  have hm_ge_k : k ≤ m := by
    exact_mod_cast le_trans hM_ge_k (Nat.le_ceil M_real)
  have hn_ge_k : k ≤ n := by
    calc k ≤ 1 * m := by simpa using hm_ge_k
      _ ≤ r * m := Nat.mul_le_mul_right m (by omega)
  obtain ⟨G, hα, havoid⟩ := hunif n k hk hn_ge_k
  have hn_ge_real : (2 * C) ^ 3 * (r : ℝ) ^ 3 * (k : ℝ) * (Real.log (2 * (k : ℝ))) ^ (3 * A) ≤ (n : ℝ) := by
    have hm_le : M_real ≤ (m : ℝ) := Nat.le_ceil M_real
    calc (2 * C) ^ 3 * (r : ℝ) ^ 3 * (k : ℝ) * (Real.log (2 * (k : ℝ))) ^ (3 * A)
        = (r : ℝ) * M_real := by simp only [M_real]; ring
      _ ≤ (r : ℝ) * (m : ℝ) := by gcongr
      _ = (n : ℝ) := by simp [n]
  have hDF : DensityFolkmanGraph Gᶜ r k := by
    refine ⟨cliqueFree_compl_of_indep_le G k hα.2, ?_⟩
    intro S hS
    by_contra hno
    push Not at hno
    have hW : AvoidsMaxIndep G k S := by
      intro I hsub hI
      by_contra hge
      push Not at hge
      obtain ⟨K, hKsub, hKcard⟩ := Finset.exists_subset_card_eq hge
      exact hno K (hKsub.trans hsub) ((isNClique_compl_iff G k K).mpr ⟨hI.mono (Finset.coe_subset.mpr hKsub), hKcard⟩)
    have hcard_bound := havoid S hW
    have hn_pos : (0 : ℝ) < n := by
      have : 0 < n := by omega
      exact_mod_cast this
    have hS_lower : (n : ℝ) / (r : ℝ) ≤ (S.card : ℝ) := by
      rw [div_le_iff₀ hr_pos]
      have : (n : ℝ) ≤ (r : ℝ) * (S.card : ℝ) := by
        rw [Fintype.card_fin] at hS
        exact_mod_cast hS
      linarith
    -- Cube both sides of `n / r ≤ C * n^(2/3) * k^(1/3) * log(2k)^A` to derive the contradiction.
    have hcomb : (n : ℝ) / (r : ℝ) ≤
        C * (n : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) * (Real.log (2 * (k : ℝ))) ^ A :=
      le_trans hS_lower hcard_bound
    have hcubed : ((n : ℝ) / (r : ℝ)) ^ 3 ≤
        (C * (n : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) * (Real.log (2 * (k : ℝ))) ^ A) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hcomb 3
    have hn_pow : ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = (n : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
      norm_num
    have hk_pow : ((k : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (k : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hk_pos)]
      norm_num
    have hrhs_eq :
        (C * (n : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) * (Real.log (2 * (k : ℝ))) ^ A) ^ 3 =
        C ^ 3 * (n : ℝ) ^ 2 * (k : ℝ) * (Real.log (2 * (k : ℝ))) ^ (3 * A) := by
      calc (C * (n : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) * (Real.log (2 * (k : ℝ))) ^ A) ^ 3
          = C ^ 3 * ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 3 * ((k : ℝ) ^ (1 / 3 : ℝ)) ^ 3 *
              ((Real.log (2 * (k : ℝ))) ^ A) ^ 3 := by ring
        _ = C ^ 3 * (n : ℝ) ^ 2 * (k : ℝ) * (Real.log (2 * (k : ℝ))) ^ (3 * A) := by
            rw [hn_pow, hk_pow, ← pow_mul, mul_comm A 3]
    rw [hrhs_eq, div_pow] at hcubed
    have hmul : (n : ℝ) ^ 3 ≤
        C ^ 3 * (r : ℝ) ^ 3 * (n : ℝ) ^ 2 * (k : ℝ) * (Real.log (2 * (k : ℝ))) ^ (3 * A) := by
      have hr3 : (0 : ℝ) < (r : ℝ) ^ 3 := by positivity
      have := (div_le_iff₀ hr3).mp hcubed
      linarith
    have hn_le_C3 : (n : ℝ) ≤
        C ^ 3 * (r : ℝ) ^ 3 * (k : ℝ) * (Real.log (2 * (k : ℝ))) ^ (3 * A) := by
      have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      nlinarith
    have hstrict : C ^ 3 * (r : ℝ) ^ 3 * (k : ℝ) * (Real.log (2 * (k : ℝ))) ^ (3 * A) <
        (2 * C) ^ 3 * (r : ℝ) ^ 3 * (k : ℝ) * (Real.log (2 * (k : ℝ))) ^ (3 * A) := by
      have hpos : 0 < C ^ 3 * (r : ℝ) ^ 3 * (k : ℝ) * (Real.log (2 * (k : ℝ))) ^ (3 * A) := by
        positivity
      nlinarith
    linarith
  have hVF : VertexFolkmanGraph Gᶜ r k := vertexFolkman_of_densityFolkman (by omega) hDF
  have hlower : r * (k - 1) + 1 ≤ n := by
    have := vertexFolkman_card_lower (by omega) (by omega) hVF
    simpa using this
  have hupper : (n : ℝ) ≤ (B₀ : ℝ) * (r : ℝ) ^ 3 * (k : ℝ) * (Real.log (2 * (k : ℝ))) ^ B₀ := by
    have hm_lt : (m : ℝ) < M_real + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1_le_M : (1 : ℝ) ≤ M_real := le_trans (by exact_mod_cast (show 1 ≤ k by omega)) hM_ge_k
    have hm_le_2M : (m : ℝ) ≤ 2 * M_real := by linarith
    have h16C3 : 16 * C ^ 3 ≤ (B₀ : ℝ) := by
      have hceil : 16 * C ^ 3 ≤ (Nat.ceil (16 * C ^ 3) : ℝ) := Nat.le_ceil _
      have hleB : Nat.ceil (16 * C ^ 3) ≤ B₀ := by omega
      exact le_trans hceil (by exact_mod_cast hleB)
    have h3A_le : 3 * A ≤ B₀ := le_max_left _ _
    have hlog_pow : (Real.log (2 * (k : ℝ))) ^ (3 * A) ≤ (Real.log (2 * (k : ℝ))) ^ B₀ :=
      pow_le_pow_right₀ hlog_ge h3A_le
    calc (n : ℝ) = (r : ℝ) * (m : ℝ) := by simp [n]
      _ ≤ (r : ℝ) * (2 * M_real) := by gcongr
      _ = (16 * C ^ 3) * (r : ℝ) ^ 3 * (k : ℝ) * (Real.log (2 * (k : ℝ))) ^ (3 * A) := by
          simp only [M_real]; ring
      _ ≤ (B₀ : ℝ) * (r : ℝ) ^ 3 * (k : ℝ) * (Real.log (2 * (k : ℝ))) ^ B₀ := by
          gcongr
  exact ⟨n, Gᶜ, hlower, hupper, hDF, hVF⟩

end

end DensityFolkman

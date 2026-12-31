import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Rotate
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.ByContra

/-!
# Spanning paths in vertex-critical graphs without an induced `P₃ + 3P₁`

This formalizes the cut criterion of `results/cameron-clow-path-perfect-cut` for graphs with an
independent set of size at least five.
-/

namespace PathPerfectThreeIsolates

open Finset

variable {V : Type*}

/-- No induced copy of a three-vertex path together with three isolated vertices. -/
def Free (G : SimpleGraph V) : Prop :=
  ∀ a b c x y z : V, [a, b, c, x, y, z].Nodup → G.Adj a b → G.Adj b c → ¬G.Adj a c →
    ¬G.Adj x y → ¬G.Adj x z → ¬G.Adj y z →
    (∀ p ∈ [a, b, c], ∀ q ∈ [x, y, z], ¬G.Adj p q) → False

/-! ## Paths as lists -/

/-- A simple path, recorded as its list of vertices. -/
def IsPath (G : SimpleGraph V) (l : List V) : Prop := l.Nodup ∧ l.IsChain G.Adj

lemma IsPath.reverse {G : SimpleGraph V} {l : List V} (h : IsPath G l) : IsPath G l.reverse :=
  ⟨List.nodup_reverse.mpr h.1, List.isChain_reverse.mpr (h.2.imp fun _ _ h => h.symm)⟩

/-- Reachability inside `A` gives a simple path inside `A`. -/
lemma exists_path {G : SimpleGraph V} {A : Set V} {a b : V} (ha : a ∈ A)
    (h : Relation.ReflTransGen (fun x y => G.Adj x y ∧ y ∈ A) a b) :
    ∃ l : List V, IsPath G l ∧ l.head? = some a ∧ l.getLast? = some b ∧ ∀ v ∈ l, v ∈ A := by
  induction h with
  | refl => exact ⟨[a], by simp [IsPath], rfl, rfl, by simpa⟩
  | @tail c d _ hcd ih =>
    obtain ⟨l, ⟨hnd, hch⟩, hhd, hlast, hA⟩ := ih
    by_cases hd : d ∈ l
    · obtain ⟨s, t, rfl⟩ := List.append_of_mem hd
      refine ⟨s ++ [d], ⟨?_, ?_⟩, ?_, by simp, fun v hv => hA v ?_⟩
      · exact hnd.sublist (by
          rw [show s ++ d :: t = (s ++ [d]) ++ t by simp]; exact List.sublist_append_left _ _)
      · rw [show s ++ d :: t = (s ++ [d]) ++ t by simp] at hch
        exact hch.left_of_append
      · rw [← hhd]; cases s <;> simp
      · rw [show s ++ d :: t = (s ++ [d]) ++ t by simp]
        exact List.mem_append_left _ hv
    · refine ⟨l ++ [d], ⟨?_, ?_⟩, ?_, by simp, ?_⟩
      · exact List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, fun x hx y hy => by
          rw [List.mem_singleton] at hy; subst hy; exact fun e => hd (e ▸ hx)⟩
      · refine List.isChain_append.mpr ⟨hch, List.isChain_singleton _, fun x hx y hy => ?_⟩
        rw [hlast] at hx
        simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
        subst hx hy
        exact hcd.1
      · rw [List.head?_append, hhd]; rfl
      · intro v hv
        rcases List.mem_append.mp hv with h | h
        · exact hA v h
        · rw [List.mem_singleton] at h; exact h ▸ hcd.2

/-! ## Vertex criticality -/

/-- `G` is not `K`-colorable, but every vertex deletion is. -/
structure Critical (G : SimpleGraph V) (K : ℕ) : Prop where
  not_col : ¬∃ col : V → Fin K, ∀ a b, G.Adj a b → col a ≠ col b
  del : ∀ v, ∃ col : V → Fin K, ∀ a b, a ≠ v → b ≠ v → G.Adj a b → col a ≠ col b

/-- Two colorings of a clique can be matched by a permutation of the colors. -/
lemma exists_perm_eqOn {K : ℕ} (Q : Finset V) (f g : V → Fin K)
    (hf : Set.InjOn f Q) (hg : Set.InjOn g Q) :
    ∃ σ : Equiv.Perm (Fin K), ∀ q ∈ Q, σ (f q) = g q := by
  classical
  let F : Fin K → Fin K := fun c => if h : ∃ q ∈ Q, f q = c then g h.choose else c
  have val : ∀ q ∈ Q, F (f q) = g q := by
    intro q hq
    have h : ∃ q' ∈ Q, f q' = f q := ⟨q, hq, rfl⟩
    simp only [F, dite_eq_left h]
    exact congrArg g (hf h.choose_spec.1 hq h.choose_spec.2)
  have inj : Set.InjOn F (Q.image f) := by
    intro c hc d hd e
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (mem_coe.mp hc)
    obtain ⟨y, hy, rfl⟩ := mem_image.mp (mem_coe.mp hd)
    rw [val x hx, val y hy] at e
    rw [hg hx hy e]
  obtain ⟨σ, hσ⟩ := exists_equiv_extend_of_card_eq (α := Fin K) (t := univ)
    (by rw [card_univ]) (s := Q.image f) (f := F) (subset_univ _) inj
  refine ⟨σ.trans (Equiv.subtypeUnivEquiv mem_univ), fun q hq => ?_⟩
  exact (hσ _ (mem_image_of_mem _ hq)).trans (val q hq)

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {K : ℕ}

/-- A vertex-critical graph has no separating clique. -/
lemma Critical.no_clique_cut (hG : Critical G K) (Q : Finset V)
    (hQ : (Q : Set V).Pairwise G.Adj) (A : V → Prop) {a b : V} (haQ : a ∉ Q) (hbQ : b ∉ Q)
    (haA : A a) (hbA : ¬A b) (hsep : ∀ x y, x ∉ Q → y ∉ Q → A x → ¬A y → ¬G.Adj x y) :
    False := by
  classical
  obtain ⟨f, hf⟩ := hG.del b
  obtain ⟨g, hg⟩ := hG.del a
  have inj : ∀ (h : V → Fin K) (v : V), v ∉ Q →
      (∀ x y, x ≠ v → y ≠ v → G.Adj x y → h x ≠ h y) → Set.InjOn h Q := by
    intro h v hv hh x hx y hy e
    by_contra hne
    exact hh x y (fun c => hv (c ▸ hx)) (fun c => hv (c ▸ hy)) (hQ hx hy hne) e
  obtain ⟨σ, hσ⟩ := exists_perm_eqOn Q g f (inj g a haQ hg) (inj f b hbQ hf)
  refine hG.not_col ⟨fun v => if v ∈ Q ∨ A v then f v else σ (g v), fun x y hxy => ?_⟩
  have left : ∀ v, v ∈ Q ∨ A v → v ≠ b := by
    rintro v (h | h) rfl
    exacts [hbQ h, hbA h]
  have right : ∀ v, ¬(v ∈ Q ∨ A v) → v ≠ a := by
    rintro v h rfl
    exact h (Or.inr haA)
  have eq : ∀ v ∈ Q, f v = σ (g v) := fun v hv => (hσ v hv).symm
  by_cases hx : x ∈ Q ∨ A x <;> by_cases hy : y ∈ Q ∨ A y <;> simp only [hx, hy, ↓reduceIte]
  · exact hf x y (left x hx) (left y hy) hxy
  · have yQ : y ∉ Q := fun h => hy (Or.inl h)
    have xQ : x ∈ Q := by
      by_contra h
      exact hsep x y h yQ (hx.resolve_left h) (fun c => hy (Or.inr c)) hxy
    rw [eq x xQ]
    exact fun e => hg x y (fun c => haQ (c ▸ xQ)) (right y hy) hxy (σ.injective e)
  · have xQ : x ∉ Q := fun h => hx (Or.inl h)
    have yQ : y ∈ Q := by
      by_contra h
      exact hsep y x h xQ (hy.resolve_left h) (fun c => hx (Or.inr c)) hxy.symm
    rw [eq y yQ]
    exact fun e => hg x y (right x hx) (fun c => haQ (c ▸ yQ)) hxy (σ.injective e)
  · exact fun e => hg x y (right x hx) (right y hy) hxy (σ.injective e)

/-- Every vertex of a vertex-critical graph has degree at least `K`. -/
lemma Critical.le_degree (hG : Critical G K) (v : V) : K ≤ G.degree v := by
  by_contra h
  push Not at h
  obtain ⟨f, hf⟩ := hG.del v
  have : ((G.neighborFinset v).image f).card < (univ : Finset (Fin K)).card := by
    rw [card_univ, Fintype.card_fin]
    exact card_image_le.trans_lt h
  obtain ⟨c, -, hc⟩ := exists_mem_notMem_of_card_lt_card this
  refine hG.not_col ⟨Function.update f v c, fun a b hab => ?_⟩
  by_cases ha : a = v
  · subst ha
    have hb : b ≠ a := hab.ne'
    rw [Function.update_self, Function.update_of_ne hb]
    exact fun e => hc (mem_image.mpr ⟨b, (G.mem_neighborFinset _ _).mpr hab, e.symm⟩)
  by_cases hb : b = v
  · subst hb
    rw [Function.update_self, Function.update_of_ne ha]
    exact fun e => hc (mem_image.mpr ⟨a, (G.mem_neighborFinset _ _).mpr hab.symm, e⟩)
  rw [Function.update_of_ne ha, Function.update_of_ne hb]
  exact hf a b ha hb hab

/-- A clique missing some vertex has at most `K` vertices. -/
lemma Critical.card_clique_le (hG : Critical G K) (Q : Finset V)
    (hQ : (Q : Set V).Pairwise G.Adj) {v : V} (hv : v ∉ Q) : Q.card ≤ K := by
  obtain ⟨f, hf⟩ := hG.del v
  have inj : Set.InjOn f Q := by
    intro x hx y hy e
    by_contra hne
    exact hf x y (fun c => hv (c ▸ hx)) (fun c => hv (c ▸ hy)) (hQ hx hy hne) e
  rw [← card_image_of_injOn inj]
  exact (card_le_univ _).trans_eq (Fintype.card_fin K)

/-! ## The branch decomposition -/

/-- An independent set which every other vertex touches. -/
structure MaxIndep (G : SimpleGraph V) (I : Finset V) : Prop where
  indep : ∀ x ∈ I, ∀ y ∈ I, ¬G.Adj x y
  dom : ∀ v ∉ I, ∃ i ∈ I, G.Adj v i

/-- The vertices with at least two neighbors in `I`. -/
def conn (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) : Finset V :=
  univ.filter fun v => v ∉ I ∧ 2 ≤ (I.filter (G.Adj v)).card

/-- The branch of `i`: `i` together with its private neighbors. -/
def branch (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) (i : V) : Finset V :=
  univ.filter fun v => v ∉ conn G I ∧ (v = i ∨ G.Adj v i)

variable {I : Finset V}

lemma mem_branch {i v : V} : v ∈ branch G I i ↔ v ∉ conn G I ∧ (v = i ∨ G.Adj v i) := by
  simp [branch]

/-- The only neighbor of a branch vertex in `I` is its representative. -/
lemma eq_of_adj (hI : MaxIndep G I) {i j v : V} (hi : i ∈ I) (hj : j ∈ I)
    (hv : v ∈ branch G I i) (hvj : G.Adj v j) : j = i := by
  obtain ⟨hc, rfl | hvi⟩ := mem_branch.mp hv
  · exact absurd hvj (hI.indep _ hi _ hj)
  by_contra hne
  refine hc (mem_filter.mpr ⟨mem_univ _, fun h => hI.indep _ h _ hi hvi, ?_⟩)
  have : {i, j} ⊆ I.filter (G.Adj v) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_filter.mpr ⟨hi, hvi⟩
    · rw [mem_singleton] at hx; subst hx; exact mem_filter.mpr ⟨hj, hvj⟩
  exact (card_pair (Ne.symm hne)).symm.le.trans (card_le_card this)

lemma exists_branch (hI : MaxIndep G I) {v : V} (hv : v ∉ conn G I) :
    ∃ i ∈ I, v ∈ branch G I i := by
  by_cases h : v ∈ I
  · exact ⟨v, h, mem_branch.mpr ⟨hv, Or.inl rfl⟩⟩
  obtain ⟨i, hi, hvi⟩ := hI.dom v h
  exact ⟨i, hi, mem_branch.mpr ⟨hv, Or.inr hvi⟩⟩

lemma notMem_conn {i : V} (hi : i ∈ I) : i ∉ conn G I := fun h =>
  (mem_filter.mp h).2.1 hi

lemma self_mem_branch {i : V} (hi : i ∈ I) : i ∈ branch G I i :=
  mem_branch.mpr ⟨notMem_conn hi, Or.inl rfl⟩

lemma not_adj_of_mem (hI : MaxIndep G I) {i j v : V} (hi : i ∈ I) (hj : j ∈ I)
    (hv : v ∈ branch G I i) (hij : j ≠ i) : ¬G.Adj v j := fun h =>
  hij (eq_of_adj hI hi hj hv h)

lemma ne_of_mem_branch (hI : MaxIndep G I) {i j v : V} (hi : i ∈ I) (hj : j ∈ I)
    (hv : v ∈ branch G I i) (hij : j ≠ i) : v ≠ j := by
  rintro rfl
  obtain ⟨-, rfl | h⟩ := mem_branch.mp hv
  exacts [hij rfl, hI.indep _ hj _ hi h]

/-- Three members of `I` avoiding two given ones. -/
lemma three_others (h5 : 5 ≤ I.card) (i j : V) :
    ∃ x y z, x ∈ I ∧ y ∈ I ∧ z ∈ I ∧ [x, y, z].Nodup ∧
      (x ≠ i ∧ x ≠ j) ∧ (y ≠ i ∧ y ≠ j) ∧ (z ≠ i ∧ z ≠ j) := by
  have : 2 < ((I.erase i).erase j).card := by
    have h1 := pred_card_le_card_erase (s := I) (a := i)
    have h2 := pred_card_le_card_erase (s := I.erase i) (a := j)
    lia
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.mp this
  simp only [mem_erase] at hx hy hz
  exact ⟨x, y, z, hx.2.2, hy.2.2, hz.2.2, by simp [hxy, hxz, hyz],
    ⟨hx.2.1, hx.1⟩, ⟨hy.2.1, hy.1⟩, ⟨hz.2.1, hz.1⟩⟩

/-- Branches are cliques. -/
lemma branch_clique (hF : Free G) (hI : MaxIndep G I) (h5 : 5 ≤ I.card) {i : V} (hi : i ∈ I) :
    (branch G I i : Set V).Pairwise G.Adj := by
  intro u hu v hv huv
  by_contra hnadj
  have hu' := mem_branch.mp hu
  have hv' := mem_branch.mp hv
  have ui : u ≠ i := by
    rintro rfl
    exact hnadj (hv'.2.resolve_left huv.symm).symm
  have vi : v ≠ i := by
    rintro rfl
    exact hnadj (hu'.2.resolve_left huv)
  have aui := hu'.2.resolve_left ui
  have avi := hv'.2.resolve_left vi
  obtain ⟨x, y, z, hx, hy, hz, hnd, ⟨hxi, -⟩, ⟨hyi, -⟩, ⟨hzi, -⟩⟩ := three_others h5 i i
  have ne : ∀ w ∈ branch G I i, ∀ t ∈ I, t ≠ i → w ≠ t := fun w hw t ht h =>
    ne_of_mem_branch hI hi ht hw h
  have na : ∀ w ∈ branch G I i, ∀ t ∈ I, t ≠ i → ¬G.Adj w t := fun w hw t ht h =>
    not_adj_of_mem hI hi ht hw h
  have ib := self_mem_branch (G := G) hi
  refine hF u i v x y z ?_ aui avi.symm hnadj (hI.indep _ hx _ hy) (hI.indep _ hx _ hz)
    (hI.indep _ hy _ hz) ?_
  · have := ne u hu x hx hxi; have := ne u hu y hy hyi; have := ne u hu z hz hzi
    have := ne v hv x hx hxi; have := ne v hv y hy hyi; have := ne v hv z hz hzi
    have := Ne.symm hxi; have := Ne.symm hyi; have := Ne.symm hzi
    have := Ne.symm vi
    simp_all [List.nodup_cons]
  · intro p hp q hq
    have hp' : p ∈ branch G I i := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      exacts [hu, ib, hv]
    have hq' : q ∈ I ∧ q ≠ i := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [⟨hx, hxi⟩, ⟨hy, hyi⟩, ⟨hz, hzi⟩]
    exact na p hp' q hq'.1 hq'.2

/-- Different branches have no edges between them. -/
lemma branch_anticomplete (hF : Free G) (hI : MaxIndep G I) (h5 : 5 ≤ I.card) {i j u v : V}
    (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j) (hu : u ∈ branch G I i) (hv : v ∈ branch G I j) :
    u ≠ v ∧ ¬G.Adj u v := by
  have dis : ∀ w ∈ branch G I i, w ∉ branch G I j := by
    intro w hw hw'
    obtain ⟨-, rfl | h⟩ := mem_branch.mp hw
    · exact ne_of_mem_branch hI hj hi hw' hij rfl
    · exact hij (eq_of_adj hI hj hi hw' h)
  have une : u ≠ v := fun e => dis u hu (e ▸ hv)
  refine ⟨une, fun huv => ?_⟩
  obtain ⟨x, y, z, hx, hy, hz, hnd, ⟨hxi, hxj⟩, ⟨hyi, hyj⟩, ⟨hzi, hzj⟩⟩ := three_others h5 i j
  -- a path `p - q - r` inside the two branches which starts at a representative
  have key : ∀ p q r : V, [p, q, r].Nodup → G.Adj p q → G.Adj q r → ¬G.Adj p r →
      (∀ w ∈ [p, q, r], w ∈ branch G I i ∨ w ∈ branch G I j) → False := by
    intro p q r hpqr h1 h2 h3 hw
    have far : ∀ w ∈ [p, q, r], ∀ t ∈ [x, y, z], w ≠ t ∧ ¬G.Adj w t := by
      intro w hw' t ht
      have ht' : t ∈ I ∧ t ≠ i ∧ t ≠ j := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl
        exacts [⟨hx, hxi, hxj⟩, ⟨hy, hyi, hyj⟩, ⟨hz, hzi, hzj⟩]
      rcases hw w hw' with h | h
      · exact ⟨ne_of_mem_branch hI hi ht'.1 h ht'.2.1, not_adj_of_mem hI hi ht'.1 h ht'.2.1⟩
      · exact ⟨ne_of_mem_branch hI hj ht'.1 h ht'.2.2, not_adj_of_mem hI hj ht'.1 h ht'.2.2⟩
    refine hF p q r x y z ?_ h1 h2 h3 (hI.indep _ hx _ hy) (hI.indep _ hx _ hz)
      (hI.indep _ hy _ hz) (fun a ha b hb => (far a ha b hb).2)
    exact List.nodup_append.mpr ⟨hpqr, hnd, fun a ha b hb => (far a ha b hb).1⟩
  -- the representative of one end is a third vertex of such a path
  have ib := self_mem_branch (G := G) hi
  have jb := self_mem_branch (G := G) hj
  by_cases ui : u = i
  · subst ui
    have vj : v ≠ j := fun e => hI.indep _ hi _ hj (e ▸ huv)
    have hvj := (mem_branch.mp hv).2.resolve_left vj
    refine key u v j ?_ huv hvj (hI.indep _ hi _ hj) ?_
    · have := une; have := vj; have := hij
      simp_all [List.nodup_cons]
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro w (rfl | rfl | rfl)
      exacts [Or.inl ib, Or.inr hv, Or.inr jb]
  · have hui := (mem_branch.mp hu).2.resolve_left ui
    have vi : v ≠ i := fun e => dis i ib (e ▸ hv)
    have ivn : ¬G.Adj i v := fun h => not_adj_of_mem hI hj hi hv hij h.symm
    refine key i u v ?_ hui.symm huv ivn ?_
    · have := Ne.symm ui; have := Ne.symm vi; have := une
      simp_all [List.nodup_cons]
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro w (rfl | rfl | rfl)
      exacts [Or.inl ib, Or.inl hu, Or.inr hv]

/-- A vertex with two neighbors in `I` misses vertices of at most two branches. -/
lemma not_three_exceptions (hF : Free G) (hI : MaxIndep G I) (h5 : 5 ≤ I.card) {s : V}
    (hs : s ∈ conn G I) (A : Finset V) (hA : A ⊆ I) (hA3 : 2 < A.card)
    (hex : ∀ i ∈ A, ∃ v ∈ branch G I i, ¬G.Adj s v) : False := by
  classical
  have h2 := (mem_filter.mp hs).2.2
  -- enlarge `A` to all the incomplete branches
  obtain ⟨B, hBdef⟩ : ∃ B, B = I.filter fun i => ∃ v ∈ branch G I i, ¬G.Adj s v := ⟨_, rfl⟩
  have hAB : A ⊆ B := fun i hi => hBdef ▸ mem_filter.mpr ⟨hA hi, hex i hi⟩
  replace hA : B ⊆ I := by
    rw [hBdef]
    exact filter_subset _ _
  replace hex : ∀ i ∈ B, ∃ v ∈ branch G I i, ¬G.Adj s v := by
    intro i hi
    rw [hBdef] at hi
    exact (mem_filter.mp hi).2
  replace hA3 : 2 < B.card := hA3.trans_le (card_le_card hAB)
  -- two neighbors of `s` in different branches, and three incomplete branches elsewhere
  have pick : ∃ p q x y z : V, ∃ i j : V, i ∈ I ∧ j ∈ I ∧ i ≠ j ∧ p ∈ branch G I i ∧
      q ∈ branch G I j ∧ G.Adj s p ∧ G.Adj s q ∧ (x ∈ B ∧ y ∈ B ∧ z ∈ B) ∧ [x, y, z].Nodup ∧
      (x ≠ i ∧ x ≠ j) ∧ (y ≠ i ∧ y ≠ j) ∧ (z ≠ i ∧ z ≠ j) := by
    set N := I.filter (G.Adj s) with hN
    have touch : ∀ i ∈ N, ∃ p ∈ branch G I i, G.Adj s p := fun i hi =>
      ⟨i, self_mem_branch (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩
    have complete : I \ B ⊆ N := by
      intro i hi
      obtain ⟨hiI, hiB⟩ := mem_sdiff.mp hi
      refine mem_filter.mpr ⟨hiI, by_contra fun h => hiB ?_⟩
      rw [hBdef]
      exact mem_filter.mpr ⟨hiI, i, self_mem_branch hiI, h⟩
    have count : (I \ B).card + B.card = I.card := card_sdiff_add_card_eq_card hA
    have choose2 : ∃ i ∈ N, ∃ j ∈ N, i ≠ j ∧ 2 < (B \ {i, j}).card := by
      rcases lt_or_ge 1 (I \ B).card with h | h
      · obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp h
        refine ⟨i, complete hi, j, complete hj, hij, ?_⟩
        have : B \ {i, j} = B := by
          refine sdiff_eq_self_of_disjoint (disjoint_left.mpr fun x hx hx' => ?_)
          rcases mem_insert.mp hx' with rfl | hx'
          · exact (mem_sdiff.mp hi).2 hx
          · rw [mem_singleton] at hx'; exact (mem_sdiff.mp hj).2 (hx' ▸ hx)
        rwa [this]
      obtain ⟨i, hi, hic⟩ : ∃ i ∈ N, I \ B ⊆ {i} := by
        rcases (I \ B).eq_empty_or_nonempty with he | ⟨i, hi⟩
        · obtain ⟨i, hi⟩ : N.Nonempty := card_pos.mp (by lia)
          exact ⟨i, hi, he ▸ empty_subset _⟩
        · exact ⟨i, complete hi, fun x hx => mem_singleton.mpr (card_le_one.mp h x hx i hi)⟩
      obtain ⟨j, hj, hji⟩ := exists_mem_ne (s := N) (by lia) i
      refine ⟨i, hi, j, hj, hji.symm, ?_⟩
      have h1 := pred_card_le_card_erase (s := B) (a := j)
      have h3 := pred_card_le_card_erase (s := B.erase j) (a := i)
      have e : B \ {i, j} = (B.erase j).erase i := by
        ext x; simp [and_assoc, and_comm]
      rw [e]
      by_cases hiB : i ∈ B
      · have : (I \ B).card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro x hx
          rw [mem_singleton.mp (hic hx)] at hx
          exact (mem_sdiff.mp hx).2 hiB
        lia
      · rw [erase_eq_self.mpr fun h => hiB (mem_of_mem_erase h)]
        have : (I \ B).card ≤ 1 := h
        lia
    obtain ⟨i, hi, j, hj, hij, h3⟩ := choose2
    obtain ⟨p, hp, hsp⟩ := touch i hi
    obtain ⟨q, hq, hsq⟩ := touch j hj
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.mp h3
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hx hy hz
    exact ⟨p, q, x, y, z, i, j, (mem_filter.mp hi).1, (mem_filter.mp hj).1, hij, hp, hq, hsp,
      hsq, ⟨hx.1, hy.1, hz.1⟩, by simp [hxy, hxz, hyz], hx.2, hy.2, hz.2⟩
  obtain ⟨p, q, x, y, z, i, j, hi, hj, hij, hp, hq, hsp, hsq, ⟨hxA, hyA, hzA⟩, hnd, hx, hy, hz⟩ :=
    pick
  obtain ⟨x', hx', nx⟩ := hex x hxA
  obtain ⟨y', hy', ny⟩ := hex y hyA
  obtain ⟨z', hz', nz⟩ := hex z hzA
  have hxI := hA hxA
  have hyI := hA hyA
  have hzI := hA hzA
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨hxy, hxz⟩, hyz⟩ := hnd
  have pq := branch_anticomplete hF hI h5 hi hj hij hp hq
  have xy := branch_anticomplete hF hI h5 hxI hyI hxy hx' hy'
  have xz := branch_anticomplete hF hI h5 hxI hzI hxz hx' hz'
  have yz := branch_anticomplete hF hI h5 hyI hzI hyz hy' hz'
  have sbr : ∀ t ∈ I, ∀ w ∈ branch G I t, s ≠ w := fun t _ w hw e =>
    (mem_branch.mp hw).1 (e ▸ hs)
  have pt : ∀ t ∈ I, t ≠ i → ∀ t' ∈ branch G I t, p ≠ t' ∧ ¬G.Adj p t' := fun t ht h t' ht' =>
    branch_anticomplete hF hI h5 hi ht (Ne.symm h) hp ht'
  have qt : ∀ t ∈ I, t ≠ j → ∀ t' ∈ branch G I t, q ≠ t' ∧ ¬G.Adj q t' := fun t ht h t' ht' =>
    branch_anticomplete hF hI h5 hj ht (Ne.symm h) hq ht'
  have h1 := pt x hxI hx.1 x' hx'
  have h2 := pt y hyI hy.1 y' hy'
  have h3 := pt z hzI hz.1 z' hz'
  have h4 := qt x hxI hx.2 x' hx'
  have h6 := qt y hyI hy.2 y' hy'
  have h7 := qt z hzI hz.2 z' hz'
  refine hF p s q x' y' z' ?_ hsp.symm hsq pq.2 xy.2 xz.2 yz.2 ?_
  · have := (sbr i hi p hp).symm
    have := sbr j hj q hq
    have := sbr x hxI x' hx'
    have := sbr y hyI y' hy'
    have := sbr z hzI z' hz'
    have := pq.1; have := xy.1; have := xz.1; have := yz.1
    have := h1.1; have := h2.1; have := h3.1; have := h4.1; have := h6.1; have := h7.1
    simp_all [List.nodup_cons]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl)
    exacts [h1.2, h2.2, h3.2, nx, ny, nz, h4.2, h6.2, h7.2]

/-! ## Segments, paths through chosen vertices, and cycles -/

/-- A walk recorded as a list, from `a` to `b`. -/
structure Seg {W : Type*} (H : SimpleGraph W) (l : List W) (a b : W) : Prop where
  chain : l.IsChain H.Adj
  head : l.head? = some a
  last : l.getLast? = some b

namespace Seg

variable {W : Type*} {H : SimpleGraph W} {l m : List W} {a b c d : W}

lemma single (a : W) : Seg H [a] a a := ⟨List.isChain_singleton _, rfl, rfl⟩

lemma ne_nil (h : Seg H l a b) : l ≠ [] := by
  rintro rfl
  simpa using h.head

lemma head_mem (h : Seg H l a b) : a ∈ l := List.mem_of_head? h.head

lemma last_mem (h : Seg H l a b) : b ∈ l := List.mem_of_getLast? h.last

lemma append (h : Seg H l a b) (e : H.Adj b c) (k : Seg H m c d) : Seg H (l ++ m) a d := by
  refine ⟨List.isChain_append.mpr ⟨h.chain, k.chain, fun x hx y hy => ?_⟩, ?_, ?_⟩
  · rw [h.last] at hx
    rw [k.head] at hy
    obtain rfl := Option.some.inj hx
    obtain rfl := Option.some.inj hy
    exact e
  · rw [List.head?_append, h.head]; rfl
  · rw [List.getLast?_append, k.last]; rfl

lemma reverse (h : Seg H l a b) : Seg H l.reverse b a :=
  ⟨List.isChain_reverse.mpr (h.chain.imp fun _ _ h => h.symm),
    by rw [List.head?_reverse, h.last], by rw [List.getLast?_reverse, h.head]⟩

end Seg

/-- A cycle: a duplicate-free walk whose ends are adjacent. -/
def Closed {W : Type*} (H : SimpleGraph W) (l : List W) : Prop :=
  l.Nodup ∧ ∃ a b, Seg H l a b ∧ H.Adj b a

/-- A cycle can be started at any of its vertices. -/
lemma Closed.rotate {W : Type*} {H : SimpleGraph W} {l : List W} (h : Closed H l) {z : W}
    (hz : z ∈ l) : ∃ t b, (z :: t).Perm l ∧ (z :: t).Nodup ∧ Seg H (z :: t) z b ∧ H.Adj b z := by
  obtain ⟨hnd, a, b, hs, e⟩ := h
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hz
  have perm : (z :: (t ++ s)).Perm (s ++ z :: t) := by
    rw [← List.cons_append]; exact List.perm_append_comm
  rcases s with - | ⟨x, s⟩
  · simp only [List.nil_append, List.append_nil] at *
    have : a = z := by simpa using hs.head.symm
    subst this
    exact ⟨t, b, List.Perm.refl _, hnd, hs, e⟩
  have xa : x = a := by simpa using hs.head
  subst xa
  have ch := hs.chain
  rw [List.isChain_append] at ch
  obtain ⟨c1, c2, c3⟩ := ch
  have zlast : (z :: t).getLast? = some b := by
    have := hs.last
    rwa [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at this
  set w := (x :: s).getLast (List.cons_ne_nil _ _) with hw
  have wlast : (x :: s).getLast? = some w := List.getLast?_eq_some_getLast _
  have s1 : Seg H (z :: t) z b := ⟨c2, rfl, zlast⟩
  have s2 : Seg H (x :: s) x w := ⟨c1, rfl, wlast⟩
  refine ⟨t ++ x :: s, w, perm, perm.nodup_iff.mpr hnd, ?_, c3 w wlast z rfl⟩
  exact s1.append e s2

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {K : ℕ}

/-- Connectivity of the graph after deleting `v`. -/
def ConnAvoid (G : SimpleGraph V) (v : V) : Prop :=
  ∀ a b, a ≠ v → b ≠ v → Relation.ReflTransGen (fun x y => G.Adj x y ∧ y ≠ v) a b

lemma Critical.connAvoid (hG : Critical G K) (v : V) : ConnAvoid G v := by
  intro a b ha hb
  by_contra h
  refine hG.no_clique_cut {v} (by simp)
    (fun x => Relation.ReflTransGen (fun x y => G.Adj x y ∧ y ≠ v) a x) (a := a) (b := b)
    (by simpa) (by simpa) Relation.ReflTransGen.refl h (fun x y _ hy hx hny hxy => hny ?_)
  rw [mem_singleton] at hy
  exact hx.tail ⟨hxy, hy⟩

/-- A path from `b` to a set, meeting the set only at its end, and avoiding `w`. -/
lemma exists_path_to {w b c : V} (h : Relation.ReflTransGen (fun x y => G.Adj x y ∧ y ≠ w) b c)
    (hb : b ≠ w) (X : List V) (hbX : b ∉ X) (hcX : c ∈ X) :
    ∃ q z y, z ∈ X ∧ z ≠ w ∧ Seg G q b y ∧ G.Adj y z ∧ q.Nodup ∧ ∀ v ∈ q, v ∉ X ∧ v ≠ w := by
  obtain ⟨l, ⟨hnd, hch⟩, hhd, hlast, hA⟩ := exists_path (A := {v | v ≠ w}) hb h
  classical
  have hex : ∃ v ∈ l, decide (v ∈ X) = true :=
    ⟨c, List.mem_of_getLast? hlast, by simpa⟩
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  obtain ⟨hzX, q, t, rfl, hq⟩ := List.find?_eq_some_iff_append.mp hz
  replace hzX : z ∈ X := by simpa using hzX
  replace hq : ∀ v ∈ q, v ∉ X := fun v hv => by simpa using hq v hv
  have qne : q ≠ [] := by
    rintro rfl
    simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hhd
    exact hbX (hhd ▸ hzX)
  rw [List.isChain_append] at hch
  obtain ⟨c1, -, c3⟩ := hch
  refine ⟨q, z, q.getLast qne, hzX, hA z (by simp), ⟨c1, ?_, List.getLast?_eq_some_getLast _⟩,
    c3 _ (List.getLast?_eq_some_getLast _) z rfl, (List.nodup_append.mp hnd).1,
    fun v hv => ⟨hq v hv, hA v (List.mem_append_left _ hv)⟩⟩
  rw [List.head?_append_of_ne_nil _ qne] at hhd
  exact hhd

/-- In a graph with no cut vertex any two vertices lie on a common cycle. -/
lemma exists_closed_two (h2 : ∀ v, ConnAvoid G v) (hdeg : ∀ v : V, ∀ w, ∃ u, G.Adj v u ∧ u ≠ w)
    {a b : V} (hab : Relation.ReflTransGen (fun x y => G.Adj x y ∧ True) a b) (hne : a ≠ b) :
    ∃ C, Closed G C ∧ a ∈ C ∧ b ∈ C := by
  have edge : ∀ a b : V, G.Adj a b → ∃ C, Closed G C ∧ a ∈ C ∧ b ∈ C := by
    intro a b e
    obtain ⟨c, hbc, hca⟩ := hdeg b a
    obtain ⟨l, ⟨hnd, hch⟩, hhd, hlast, hA⟩ :=
      exists_path (A := {v | v ≠ b}) hbc.ne' (h2 b c a hbc.ne' e.ne)
    have s : Seg G l c a := ⟨hch, hhd, hlast⟩
    have bl : b ∉ l := fun h => hA b h rfl
    exact ⟨[b] ++ l, ⟨List.nodup_cons.mpr ⟨bl, hnd⟩, b, a, (Seg.single b).append hbc s, e⟩,
      List.mem_append_right _ s.last_mem, by simp⟩
  have main : ∀ b, Relation.ReflTransGen (fun x y => G.Adj x y ∧ True) a b →
      a = b ∨ ∃ C, Closed G C ∧ a ∈ C ∧ b ∈ C := by
    intro b h
    induction h with
    | refl => exact Or.inl rfl
    | @tail w b _ hwb ih =>
      by_cases hab : a = b
      · exact Or.inl hab
      refine Or.inr ?_
      rcases ih with rfl | ⟨C, hC, haC, hwC⟩
      · exact edge a b hwb.1
      by_cases hbC : b ∈ C
      · exact ⟨C, hC, haC, hbC⟩
      have hbw : b ≠ w := hwb.1.ne'
      obtain ⟨c, hcC, hcw⟩ : ∃ c ∈ C, c ≠ w := by
        obtain ⟨t, l, perm, -, hs, e⟩ := hC.rotate hwC
        exact ⟨l, perm.mem_iff.mp hs.last_mem, e.ne⟩
      obtain ⟨q, z, y, hzC, hzw, sq, hyz, hqn, hq⟩ :=
        exists_path_to (h2 w b c hbw hcw) hbw C hbC hcC
      obtain ⟨t, l, perm, hnd, hs, e⟩ := hC.rotate hzC
      have wt : w ∈ t := (List.mem_cons.mp (perm.mem_iff.mpr hwC)).resolve_left hzw.symm
      obtain ⟨A, B, rfl⟩ := List.append_of_mem wt
      have ch := hs.chain
      rw [show z :: (A ++ w :: B) = (z :: A) ++ (w :: B) by simp, List.isChain_append] at ch
      obtain ⟨c1, c2, c3⟩ := ch
      have blast : (w :: B).getLast? = some l := by
        have := hs.last
        rwa [show z :: (A ++ w :: B) = (z :: A) ++ (w :: B) by simp,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at this
      have alast := List.getLast?_eq_some_getLast (List.cons_ne_nil z A)
      have sA : Seg G (z :: A) z ((z :: A).getLast (List.cons_ne_nil _ _)) := ⟨c1, rfl, alast⟩
      have sB : Seg G (w :: B) w l := ⟨c2, rfl, blast⟩
      have eAw := c3 _ alast w rfl
      have qC : ∀ v ∈ q, v ∉ z :: (A ++ w :: B) := fun v hv h => (hq v hv).1 (perm.mem_iff.mp h)
      have bq : b ∈ q := sq.head_mem
      have split : ((z :: A) ++ (w :: B)).Nodup := by simpa using hnd
      rw [List.nodup_append] at split
      obtain ⟨n1, n2, n3⟩ := split
      have aC : a ∈ z :: (A ++ w :: B) := perm.mem_iff.mpr haC
      by_cases haA : a ∈ z :: A ∨ a = w
      · refine ⟨(z :: A) ++ ([w] ++ q), ⟨?_, z, y, sA.append eAw ((Seg.single w).append hwb.1 sq),
          hyz⟩, ?_, by simp [bq]⟩
        · refine List.nodup_append.mpr ⟨n1, List.nodup_cons.mpr ⟨fun h => (hq w h).2 rfl, hqn⟩,
            fun v hv v' hv' => ?_⟩
          rcases List.mem_cons.mp (show v' ∈ w :: q by simpa using hv') with rfl | hv'
          · exact n3 v hv v' (by simp)
          · rintro rfl
            exact qC v hv' (by
              rw [show z :: (A ++ w :: B) = (z :: A) ++ (w :: B) by simp]
              exact List.mem_append_left _ hv)
        · rcases haA with h | rfl
          exacts [List.mem_append_left _ h, by simp]
      · push Not at haA
        have aB : a ∈ B := by
          rw [show z :: (A ++ w :: B) = (z :: A) ++ (w :: B) by simp] at aC
          rcases List.mem_append.mp aC with h | h
          · exact absurd h haA.1
          · exact (List.mem_cons.mp h).resolve_left haA.2
        refine ⟨(w :: B) ++ ([z] ++ q.reverse), ⟨?_, w, b,
          sB.append e ((Seg.single z).append hyz.symm sq.reverse), hwb.1.symm⟩,
          List.mem_append_left _ (List.mem_cons_of_mem _ aB), by simp [bq]⟩
        refine List.nodup_append.mpr ⟨n2, List.nodup_cons.mpr
          ⟨fun h => (hq z (List.mem_reverse.mp h)).1 hzC, List.nodup_reverse.mpr hqn⟩,
          fun v hv v' hv' => ?_⟩
        rcases List.mem_cons.mp (show v' ∈ z :: q.reverse by simpa using hv') with rfl | hv'
        · rintro rfl
          exact n3 v (by simp) v hv rfl
        · rintro rfl
          exact qC v (List.mem_reverse.mp hv') (by
            rw [show z :: (A ++ w :: B) = (z :: A) ++ (w :: B) by simp]
            exact List.mem_append_right _ hv)
  exact (main b hab).resolve_left hne

/-- A path through three prescribed vertices. -/
lemma exists_path_three (h2 : ∀ v, ConnAvoid G v) (hdeg : ∀ v : V, ∀ w, ∃ u, G.Adj v u ∧ u ≠ w)
    (hconn : ∀ a b : V, Relation.ReflTransGen (fun x y => G.Adj x y ∧ True) a b)
    {a b c : V} (hab : a ≠ b) :
    ∃ l, IsPath G l ∧ a ∈ l ∧ b ∈ l ∧ c ∈ l := by
  obtain ⟨C, hC, haC, hbC⟩ := exists_closed_two h2 hdeg (hconn a b) hab
  by_cases hcC : c ∈ C
  · obtain ⟨hnd, x, y, hs, -⟩ := hC
    exact ⟨C, ⟨hnd, hs.chain⟩, haC, hbC, hcC⟩
  obtain ⟨d, hcd, -⟩ := hdeg c c
  have far : Relation.ReflTransGen (fun x y => G.Adj x y ∧ y ≠ d) c a ∨
      Relation.ReflTransGen (fun x y => G.Adj x y ∧ y ≠ d) c b := by
    have cd : c ≠ d := hcd.ne
    by_cases had : a = d
    · exact Or.inr (h2 d c b cd (had ▸ hab.symm))
    · exact Or.inl (h2 d c a cd had)
  obtain ⟨e, heC, he⟩ : ∃ e ∈ C, Relation.ReflTransGen (fun x y => G.Adj x y ∧ y ≠ d) c e := by
    rcases far with h | h
    exacts [⟨a, haC, h⟩, ⟨b, hbC, h⟩]
  obtain ⟨q, z, y, hzC, -, sq, hyz, hqn, hq⟩ := exists_path_to he hcd.ne C hcC heC
  obtain ⟨t, l, perm, hnd, hs, -⟩ := hC.rotate hzC
  have path : Seg G (q ++ z :: t) c l := sq.append hyz hs
  have mem : ∀ v ∈ C, v ∈ q ++ z :: t := fun v hv =>
    List.mem_append_right _ (perm.mem_iff.mpr hv)
  refine ⟨q ++ z :: t, ⟨List.nodup_append.mpr ⟨hqn, hnd, fun v hv v' hv' => ?_⟩, path.chain⟩,
    mem a haC, mem b hbC, path.head_mem⟩
  rintro rfl
  exact (hq v hv).1 (perm.mem_iff.mp hv')

/-- A critical graph which is not two-colorable and whose deletions are has a spanning cycle. -/
lemma spanning_path_of_two (hG : Critical G 2) : ∃ l, IsPath G l ∧ ∀ v, v ∈ l := by
  classical
  have odd : ∃ n, ∃ v, ∃ w : G.Walk v v, ¬Even w.length ∧ w.length = n := by
    by_contra h
    push Not at h
    have col : G.Colorable 2 := by
      rw [SimpleGraph.two_colorable_iff_forall_loop_even]
      intro v w
      by_contra hw
      exact h _ v w hw rfl
    obtain ⟨col⟩ := col
    exact hG.not_col ⟨col, fun a b h => col.valid h⟩
  obtain ⟨v, w, hodd, hlen⟩ := Nat.find_spec odd
  have min : ∀ x (w' : G.Walk x x), ¬Even w'.length → w.length ≤ w'.length := by
    intro x w' h
    rw [hlen]
    exact Nat.find_min' odd ⟨x, w', h, rfl⟩
  have nd : w.support.tail.Nodup := by
    by_contra h
    obtain ⟨x, hx⟩ := List.exists_duplicate_iff_not_nodup.mpr h
    have xs : x ∈ w.support := List.mem_of_mem_tail hx.mem
    set w' := w.rotate x xs with hw'
    have len' : w'.length = w.length := SimpleGraph.Walk.length_rotate w x xs
    have dup : 2 ≤ w'.support.tail.count x := by
      have perm := (SimpleGraph.Walk.support_rotate w x xs).perm
      rw [perm.count_eq]
      exact List.duplicate_iff_two_le_count.mp hx
    obtain ⟨y, e, p, hp⟩ : ∃ y, ∃ e : G.Adj x y, ∃ p : G.Walk y x, w' = .cons e p := by
      cases hc : w' with
      | nil => simp [hc] at dup
      | cons e p => exact ⟨_, e, p, rfl⟩
    rw [hp, SimpleGraph.Walk.support_cons, List.tail_cons] at dup
    have xp : x ∈ p.support := p.end_mem_support
    -- the closed walk splits at an inner visit to `x`
    have split := p.take_spec xp
    have inner : (p.takeUntil x xp).length < p.length := by
      have h1 : p.support.count x = (p.takeUntil x xp).support.count x +
          (p.dropUntil x xp).support.tail.count x := by
        conv_lhs => rw [← split]
        rw [SimpleGraph.Walk.support_append, List.count_append]
      rw [SimpleGraph.Walk.count_support_takeUntil_eq_one] at h1
      have h2 : (p.dropUntil x xp).length ≠ 0 := by
        intro h0
        have : (p.dropUntil x xp).support.tail = [] := by
          apply List.length_eq_zero_iff.mp
          simp [SimpleGraph.Walk.length_support, h0]
        rw [this, List.count_nil] at h1
        lia
      have h3 := congrArg SimpleGraph.Walk.length split
      rw [SimpleGraph.Walk.length_append] at h3
      lia
    have total : (p.takeUntil x xp).length + (p.dropUntil x xp).length = p.length := by
      rw [← SimpleGraph.Walk.length_append, split]
    have len : p.length + 1 = w.length := by rw [← len', hp, SimpleGraph.Walk.length_cons]
    set A : G.Walk x x := .cons e (p.takeUntil x xp) with hA
    set B : G.Walk x x := p.dropUntil x xp with hB
    have Alen : A.length = (p.takeUntil x xp).length + 1 := SimpleGraph.Walk.length_cons _ _
    have Blen : B.length = (p.dropUntil x xp).length := rfl
    have sum : A.length + B.length = w.length := by lia
    have B0 : 0 < B.length := by lia
    have A0 : 0 < A.length := by lia
    rcases Nat.even_or_odd A.length with hA' | hA'
    · have : ¬Even B.length := fun hB' => hodd (sum ▸ hA'.add hB')
      have := min x B this
      lia
    · have := min x A (Nat.not_even_iff_odd.mpr hA')
      lia
  have ne : w.support.tail ≠ [] := by
    intro h
    have : w.length = 0 := by
      have := congrArg List.length h
      simpa [SimpleGraph.Walk.length_support] using this
    exact hodd (this ▸ Even.zero)
  refine ⟨w.support.tail, ⟨nd, w.isChain_adj_support.tail⟩, fun u => ?_⟩
  by_contra hu
  -- otherwise the odd walk survives in the graph without `u`
  have us : u ∉ w.support := by
    intro h
    rw [← SimpleGraph.Walk.cons_tail_support] at h
    rcases List.mem_cons.mp h with rfl | h
    · apply hu
      have key : ∀ (L T : List V) (hL : L ≠ []), L = u :: T → L.getLast hL = u → T ≠ [] →
          u ∈ T := by
        rintro L T hL rfl h hT
        rw [List.getLast_cons hT] at h
        exact List.mem_of_getLast? ((List.getLast?_eq_some_getLast hT).trans (congrArg some h))
      exact key _ _ w.support_ne_nil w.cons_tail_support.symm w.getLast_support ne
    · exact hu h
  obtain ⟨col, hcol⟩ := hG.del u
  have alt : ∀ {a b : V} (q : G.Walk a b), u ∉ q.support → (Even q.length ↔ col a = col b) := by
    intro a b q
    induction q with
    | nil => simp
    | @cons a c b e q ih =>
      intro h
      rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at h
      have cu : c ≠ u := fun hc => h.2 (hc ▸ q.start_mem_support)
      have ac := hcol a c (Ne.symm h.1) cu e
      rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, ih h.2]
      have key : ∀ x y z : Fin 2, x ≠ y → (¬y = z ↔ x = z) := by decide
      exact key _ _ _ ac
  exact hodd ((alt w us).mpr rfl)

/-! ## Cliques with exactly two outside neighbors -/

/-- The outside neighbors of `D`. -/
def outer (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) : Finset V :=
  univ.filter fun v => v ∉ D ∧ ∃ d ∈ D, G.Adj v d

/-- A nonempty clique with exactly two outside neighbors. -/
structure Elig (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) : Prop where
  ne : D.Nonempty
  clique : (D : Set V).Pairwise G.Adj
  two : (outer G D).card = 2

/-! ## The final cut -/

/-- A connector is adjacent to all but at most two members of `I`. -/
lemma le_card_adj (hF : Free G) {I : Finset V} (hI : MaxIndep G I) (h5 : 5 ≤ I.card) {s : V}
    (hs : s ∈ conn G I) : I.card ≤ (I.filter (G.Adj s)).card + 2 := by
  classical
  by_contra h
  have e := card_filter_add_card_filter_not (s := I) (fun i => G.Adj s i)
  exact not_three_exceptions hF hI h5 hs (I.filter fun i => ¬G.Adj s i) (filter_subset _ _)
    (by lia) fun i hi => ⟨i, self_mem_branch (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩

/-- A clique of a critical graph with an independent set of size five has at most `K` vertices. -/
lemma card_le_of_clique (hG : Critical G K) {I : Finset V}
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬G.Adj x y) (h5 : 5 ≤ I.card) (Q : Finset V)
    (hQ : (Q : Set V).Pairwise G.Adj) : Q.card ≤ K := by
  obtain ⟨v, hv⟩ : (I \ Q).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    have sub : I ⊆ Q := sdiff_eq_empty_iff_subset.mp h
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < I.card by lia)
    exact hI x hx y hy (hQ (sub hx) (sub hy) hxy)
  exact hG.card_clique_le Q hQ (mem_sdiff.mp hv).2

/-- A cut leaving two more cliques than its size limits the connectors of a maximum
independent set. -/
lemma conn_le_of_cut (hF : Free G) (hG : Critical G K) {I J : Finset V}
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬G.Adj x y)
    (hmax : ∀ A : Finset V, (∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y) → A.card ≤ I.card)
    (h5 : 5 ≤ I.card) (hJ : MaxIndep G J) (hJ5 : 5 ≤ J.card)
    (hcut : (conn G J).card + 2 ≤ J.card) : (conn G I).card + 2 ≤ I.card := by
  classical
  obtain ⟨S, hS⟩ : ∃ S, S = conn G J := ⟨_, rfl⟩
  have rep : ∀ y, ∃ j, y ∉ S → j ∈ J ∧ y ∈ branch G J j := by
    intro y
    by_cases hy : y ∈ S
    · exact ⟨y, fun h => absurd hy h⟩
    obtain ⟨j, hj, h⟩ := exists_branch hJ (hS ▸ hy)
    exact ⟨j, fun _ => ⟨hj, h⟩⟩
  choose r hr using rep
  -- an independent set has at most one vertex in each branch
  have inj : ∀ A : Finset V, (∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y) → Set.InjOn r (A \ S) := by
    intro A hA x hx y hy e
    obtain ⟨hxA, hxS⟩ : x ∈ A ∧ x ∉ S := by simpa using hx
    obtain ⟨hyA, hyS⟩ : y ∈ A ∧ y ∉ S := by simpa using hy
    by_contra hne
    have hyb := (hr y hyS).2
    rw [← e] at hyb
    exact hA x hxA y hyA (branch_clique hF hJ hJ5 (hr x hxS).1 (hr x hxS).2 hyb hne)
  have le1 : ∀ A : Finset V, (∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y) → (A \ S).card ≤ J.card := by
    intro A hA
    refine card_le_card_of_injOn r (fun x hx => ?_) (by exact_mod_cast inj A hA)
    exact (hr x (mem_sdiff.mp hx).2).1
  -- and, if it meets `S`, lies in two branches outside `S`
  have le2 : ∀ A : Finset V, (∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y) → ∀ x ∈ A, x ∈ S →
      (A \ S).card ≤ 2 := by
    intro A hA x hxA hxS
    set N := J.filter fun j => ∃ v ∈ branch G J j, ¬G.Adj x v with hN
    have N2 : N.card ≤ 2 := by
      by_contra h
      exact not_three_exceptions hF hJ hJ5 (hS ▸ hxS) N (filter_subset _ _) (by lia)
        fun j hj => (mem_filter.mp hj).2
    refine (card_le_card_of_injOn r (fun y hy => ?_) (by exact_mod_cast inj A hA)).trans N2
    obtain ⟨hyA, hyS⟩ := mem_sdiff.mp hy
    exact mem_filter.mpr ⟨(hr y hyS).1, y, (hr y hyS).2, hA x hxA y hyA⟩
  have total : ∀ A : Finset V, (A \ S).card + (A ∩ S).card = A.card := fun A =>
    card_sdiff_add_card_inter _ _
  have Scut : S.card + 2 ≤ J.card := hS ▸ hcut
  have bound : ∀ A : Finset V, (∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y) → A.card ≤ J.card := by
    intro A hA
    have t := total A
    rcases (A ∩ S).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · rw [h, card_empty] at t
      have := le1 A hA
      lia
    · obtain ⟨hxA, hxS⟩ := mem_inter.mp hx
      have := le2 A hA x hxA hxS
      have := card_le_card (inter_subset_right (s₁ := A) (s₂ := S))
      lia
  have eq : I.card = J.card := le_antisymm (bound I hI) (hmax J hJ.indep)
  have disj : I ∩ S = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hxI, hxS⟩ := mem_inter.mp hx
    have h2 := le2 I hI x hxI hxS
    have t := total I
    have sub := card_le_card (inter_subset_right (s₁ := I) (s₂ := S))
    have full : I ∩ S = S := eq_of_subset_of_card_le inter_subset_right (by lia)
    obtain ⟨y, hy⟩ : (I \ S).Nonempty := card_pos.mp (by lia)
    obtain ⟨hyI, hyS⟩ := mem_sdiff.mp hy
    have nb : G.neighborFinset y ⊆ (branch G J (r y)).erase y := by
      intro z hz
      have hyz := (G.mem_neighborFinset _ _).mp hz
      have zS : z ∉ S := fun h => by
        rw [← full] at h
        exact hI y hyI z (mem_inter.mp h).1 hyz
      refine mem_erase.mpr ⟨hyz.ne', ?_⟩
      by_cases e : r z = r y
      · exact e ▸ (hr z zS).2
      · exact absurd hyz (branch_anticomplete hF hJ hJ5 (hr y hyS).1 (hr z zS).1 (Ne.symm e)
          (hr y hyS).2 (hr z zS).2).2
    have h1 := hG.le_degree y
    rw [← G.card_neighborFinset_eq_degree] at h1
    have h3 := card_le_card nb
    rw [card_erase_of_mem (hr y hyS).2] at h3
    have h4 := card_le_of_clique hG hI h5 _ (branch_clique hF hJ hJ5 (hr y hyS).1)
    have h6 : 0 < (branch G J (r y)).card := card_pos.mpr ⟨y, (hr y hyS).2⟩
    lia
  have sub : conn G I ⊆ S := by
    intro y hy
    by_contra hyS
    have two := (mem_filter.mp hy).2.2
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp two
    have key : ∀ z ∈ I.filter (G.Adj y), z ∈ I \ S ∧ r z = r y := by
      intro z hz
      obtain ⟨hzI, hyz⟩ := mem_filter.mp hz
      have zS : z ∉ S := fun h => by
        have : z ∈ I ∩ S := mem_inter.mpr ⟨hzI, h⟩
        rw [disj] at this
        exact notMem_empty _ this
      refine ⟨mem_sdiff.mpr ⟨hzI, zS⟩, by_contra fun e => ?_⟩
      exact (branch_anticomplete hF hJ hJ5 (hr y hyS).1 (hr z zS).1 (Ne.symm e)
        (hr y hyS).2 (hr z zS).2).2 hyz
    exact hab (inj I hI (by exact_mod_cast (key a ha).1) (by exact_mod_cast (key b hb).1)
      ((key a ha).2.trans (key b hb).2.symm))
  have := card_le_card sub
  lia

/-! ## Cliques with two outside neighbors -/

/-- At most three vertices meet every clique with exactly two outside neighbors. -/
lemma exists_hitting (hF : Free G) (hG : Critical G K) (hK : 3 ≤ K) {I : Finset V}
    (hI : MaxIndep G I) (h5 : 5 ≤ I.card) (hR : I.card ≤ (conn G I).card + 1) :
    ∃ T : Finset V, T.card ≤ 3 ∧ ∀ D, Elig G D → (T ∩ D).Nonempty := by
  classical
  have clq : ∀ Q : Finset V, (Q : Set V).Pairwise G.Adj → Q.card ≤ K := fun Q h =>
    card_le_of_clique hG hI.indep h5 Q h
  have deg : ∀ v, K ≤ (G.neighborFinset v).card := fun v => by
    rw [G.card_neighborFinset_eq_degree]; exact hG.le_degree v
  have facts : ∀ D, Elig G D → K ≤ D.card + 1 ∧ ∃ i ∈ I, D ⊆ branch G I i := by
    intro D hD
    have nb : ∀ d ∈ D, G.neighborFinset d ⊆ D.erase d ∪ outer G D := by
      intro d hd z hz
      have hdz := (G.mem_neighborFinset _ _).mp hz
      by_cases h : z ∈ D
      · exact mem_union_left _ (mem_erase.mpr ⟨hdz.ne', h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h, d, hd, hdz.symm⟩)
    have big : K ≤ D.card + 1 := by
      obtain ⟨d, hd⟩ := hD.ne
      have h1 := (deg d).trans ((card_le_card (nb d hd)).trans (card_union_le _ _))
      rw [card_erase_of_mem hd, hD.two] at h1
      have : 0 < D.card := card_pos.mpr hD.ne
      lia
    have few : (I ∩ (D ∪ outer G D)).card ≤ 2 := by
      rcases (I ∩ D).eq_empty_or_nonempty with h | ⟨x, hx⟩
      · refine le_trans (card_le_card fun z hz => ?_) hD.two.le
        obtain ⟨hzI, hz⟩ := mem_inter.mp hz
        refine (mem_union.mp hz).resolve_left fun hzD => ?_
        have : z ∈ I ∩ D := mem_inter.mpr ⟨hzI, hzD⟩
        rw [h] at this
        exact notMem_empty _ this
      obtain ⟨hxI, hxD⟩ := mem_inter.mp hx
      obtain ⟨w, hw, hwI⟩ : ∃ w ∈ outer G D, w ∉ I.erase x := by
        have : ∃ w ∈ outer G D, G.Adj x w := by
          have h1 : ¬G.neighborFinset x ⊆ D.erase x := fun h => by
            have h2 := (deg x).trans (card_le_card h)
            rw [card_erase_of_mem hxD] at h2
            have := clq D hD.clique
            have : 0 < D.card := card_pos.mpr hD.ne
            lia
          obtain ⟨w, hw, hwn⟩ := not_subset.mp h1
          have hxw := (G.mem_neighborFinset _ _).mp hw
          rcases mem_union.mp (nb x hxD hw) with h | h
          exacts [absurd h hwn, ⟨w, h, hxw⟩]
        obtain ⟨w, hw, hxw⟩ := this
        exact ⟨w, hw, fun h => hI.indep x hxI w (mem_of_mem_erase h) hxw⟩
      have sub : I ∩ (D ∪ outer G D) ⊆ insert x ((outer G D).erase w) := by
        intro z hz
        obtain ⟨hzI, hz⟩ := mem_inter.mp hz
        by_cases e : z = x
        · exact mem_insert.mpr (Or.inl e)
        refine mem_insert_of_mem (mem_erase.mpr ⟨fun h => hwI (h ▸ mem_erase.mpr ⟨e, hzI⟩), ?_⟩)
        refine (mem_union.mp hz).resolve_left fun hzD => ?_
        exact hI.indep z hzI x hxI (hD.clique hzD hxD e)
      refine (card_le_card sub).trans ((card_insert_le _ _).trans ?_)
      rw [card_erase_of_mem hw, hD.two]
    have noconn : ∀ d ∈ D, d ∉ conn G I := by
      intro d hd h
      have h1 := le_card_adj hF hI h5 h
      have : I.filter (G.Adj d) ⊆ I ∩ (D ∪ outer G D) := by
        intro z hz
        obtain ⟨hzI, hdz⟩ := mem_filter.mp hz
        refine mem_inter.mpr ⟨hzI, ?_⟩
        rcases mem_union.mp (nb d hd ((G.mem_neighborFinset _ _).mpr hdz)) with h | h
        exacts [mem_union_left _ (mem_of_mem_erase h), mem_union_right _ h]
      have := card_le_card this
      lia
    refine ⟨big, ?_⟩
    obtain ⟨d, hd⟩ := hD.ne
    obtain ⟨i, hi, hdi⟩ := exists_branch hI (noconn d hd)
    refine ⟨i, hi, fun e he => ?_⟩
    obtain ⟨j, hj, hej⟩ := exists_branch hI (noconn e he)
    by_cases hij : i = j
    · exact hij ▸ hej
    have := branch_anticomplete hF hI h5 hi hj hij hdi hej
    exact absurd (hD.clique hd he this.1) this.2
  -- one vertex serves all such cliques of one branch
  have common : ∀ i ∈ I, (∃ D, Elig G D ∧ D ⊆ branch G I i) →
      ∃ v, ∀ D, Elig G D → D ⊆ branch G I i → v ∈ D := by
    intro i hi ⟨D0, h0, sub0⟩
    set B := branch G I i with hB
    have Bc : (B : Set V).Pairwise G.Adj := branch_clique hF hI h5 hi
    have BK := clq B Bc
    by_contra none
    push Not at none
    have shape : ∀ D, Elig G D → D ⊆ B → ∀ v ∈ B, v ∉ D → D = B.erase v ∧ B.card = K := by
      intro D hD sub v hv hvD
      have h1 := (facts D hD).1
      have sub' : D ⊆ B.erase v := fun z hz => mem_erase.mpr ⟨fun e => hvD (e ▸ hz), sub hz⟩
      have h2 := card_le_card sub'
      rw [card_erase_of_mem hv] at h2
      have : 0 < B.card := card_pos.mpr ⟨v, hv⟩
      refine ⟨eq_of_subset_of_card_le sub' ?_, by lia⟩
      rw [card_erase_of_mem hv]; lia
    obtain ⟨v0, hv0⟩ := h0.ne
    obtain ⟨D1, h1, s1, n1⟩ := none v0
    obtain ⟨e1, BeqK⟩ := shape D1 h1 s1 v0 (sub0 hv0) n1
    obtain ⟨w, hw⟩ := h1.ne
    obtain ⟨D2, h2, s2, n2⟩ := none w
    obtain ⟨e2, -⟩ := shape D2 h2 s2 w (s1 hw) n2
    have vw : v0 ≠ w := fun e => n1 (e ▸ hw)
    -- the outside neighbor of `B.erase x`, other than `x`
    have other : ∀ x ∈ B, Elig G (B.erase x) → ∃ u, u ∉ B ∧ outer G (B.erase x) = {x, u} ∧
        ∀ d ∈ B.erase x, G.Adj d u := by
      intro x hx hD
      obtain ⟨d0, hd0⟩ := hD.ne
      have xo : x ∈ outer G (B.erase x) := mem_filter.mpr
        ⟨mem_univ _, notMem_erase _ _, d0, hd0,
          Bc hx (mem_of_mem_erase hd0) (ne_of_mem_erase hd0).symm⟩
      obtain ⟨u, hu⟩ := card_eq_one.mp (show ((outer G (B.erase x)).erase x).card = 1 by
        rw [card_erase_of_mem xo, hD.two])
      have uo : u ∈ (outer G (B.erase x)).erase x := hu ▸ mem_singleton_self _
      obtain ⟨ux, uo⟩ := mem_erase.mp uo
      have uB : u ∉ B := fun h => (mem_filter.mp uo).2.1 (mem_erase.mpr ⟨ux, h⟩)
      refine ⟨u, uB, by rw [← insert_erase xo, hu], fun d hd => ?_⟩
      have dB := mem_of_mem_erase hd
      obtain ⟨z, hz, hzB⟩ : ∃ z ∈ G.neighborFinset d, z ∉ B := by
        refine not_subset.mp fun h => ?_
        have : G.neighborFinset d ⊆ B.erase d := fun z hz => mem_erase.mpr
          ⟨((G.mem_neighborFinset _ _).mp hz).ne', h hz⟩
        have h3 := (deg d).trans (card_le_card this)
        rw [card_erase_of_mem dB] at h3
        have : 0 < B.card := card_pos.mpr ⟨d, dB⟩
        lia
      have hdz := (G.mem_neighborFinset _ _).mp hz
      have zo : z ∈ (outer G (B.erase x)).erase x := mem_erase.mpr
        ⟨fun e => hzB (e ▸ hx), mem_filter.mpr
          ⟨mem_univ _, fun h => hzB (mem_of_mem_erase h), d, hd, hdz.symm⟩⟩
      rw [hu, mem_singleton] at zo
      exact zo ▸ hdz
    obtain ⟨u1, u1B, o1, a1⟩ := other v0 (sub0 hv0) (e1 ▸ h1)
    obtain ⟨u2, u2B, o2, a2⟩ := other w (s1 hw) (e2 ▸ h2)
    obtain ⟨d, hd⟩ : ((B.erase v0).erase w).Nonempty := by
      refine card_pos.mp ?_
      rw [card_erase_of_mem (e1 ▸ hw), card_erase_of_mem (sub0 hv0)]
      lia
    obtain ⟨dw, hd⟩ := mem_erase.mp hd
    have dB := mem_of_mem_erase hd
    have u12 : u1 = u2 := by
      have : u1 ∈ outer G (B.erase w) := mem_filter.mpr
        ⟨mem_univ _, fun h => u1B (mem_of_mem_erase h), d, mem_erase.mpr ⟨dw, dB⟩,
          (a1 d hd).symm⟩
      rw [o2] at this
      rcases mem_insert.mp this with h | h
      · exact absurd (h ▸ s1 hw) u1B
      · exact mem_singleton.mp h
    have full : ∀ z ∈ B, G.Adj u1 z := by
      intro z hz
      by_cases e : z = v0
      · subst e
        exact u12 ▸ (a2 z (mem_erase.mpr ⟨vw, sub0 hv0⟩)).symm
      · exact (a1 z (mem_erase.mpr ⟨e, hz⟩)).symm
    have : (insert u1 B : Set V).Pairwise G.Adj :=
      Bc.insert fun z hz _ => ⟨full z hz, (full z hz).symm⟩
    have h3 := clq (insert u1 B) (by rwa [coe_insert])
    rw [card_insert_of_notMem u1B] at h3
    lia
  set E := I.filter fun i => ∃ D, Elig G D ∧ D ⊆ branch G I i with hE
  have E3 : E.card ≤ 3 := by
    by_contra h4
    obtain ⟨F, hFE, F4⟩ := exists_subset_card_eq (show 4 ≤ E.card by lia)
    have FI : ∀ i ∈ F, i ∈ I := fun i hi => (mem_filter.mp (hFE hi)).1
    have pick : ∀ i, ∃ D, i ∈ F → Elig G D ∧ D ⊆ branch G I i := by
      intro i
      by_cases hi : i ∈ F
      · obtain ⟨D, h⟩ := (mem_filter.mp (hFE hi)).2
        exact ⟨D, fun _ => h⟩
      · exact ⟨∅, fun h => absurd h hi⟩
    choose D hD using pick
    set R := conn G I with hRdef
    set exc := fun i => R.filter fun s => ∃ v ∈ branch G I i, ¬G.Adj s v with hexc
    have excl : ∀ i ∈ F, R \ outer G (D i) ⊆ exc i := by
      intro i hi s hs
      obtain ⟨sR, so⟩ := mem_sdiff.mp hs
      obtain ⟨d, hd⟩ := (hD i hi).1.ne
      refine mem_filter.mpr ⟨sR, d, (hD i hi).2 hd, fun hsd => so (mem_filter.mpr
        ⟨mem_univ _, fun h => ?_, d, hd, hsd⟩)⟩
      exact (mem_branch.mp ((hD i hi).2 h)).1 sR
    have low : ∀ i ∈ F, R.card - 2 ≤ (R \ outer G (D i)).card := by
      intro i hi
      have h1 := le_card_sdiff (outer G (D i)) R
      rwa [(hD i hi).1.two] at h1
    have most : ∀ s ∈ R, (F.filter fun i => s ∈ exc i).card ≤ 2 := by
      intro s hs
      by_contra h
      exact not_three_exceptions hF hI h5 hs (F.filter fun i => s ∈ exc i)
        (fun i hi => FI i (mem_filter.mp hi).1) (by lia)
        fun i hi => (mem_filter.mp (mem_filter.mp hi).2).2
    have double : ∑ i ∈ F, (exc i).card = ∑ s ∈ R, (F.filter fun i => s ∈ exc i).card := by
      have : ∀ i, exc i = R.filter fun s => s ∈ exc i := by
        intro i
        ext s
        simp [hexc]
      rw [sum_congr rfl fun i _ => congrArg card (this i)]
      exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun i s => s ∈ exc i)
    have up : ∑ i ∈ F, (exc i).card ≤ R.card * 2 := by
      rw [double]
      exact (sum_le_sum most).trans_eq (by rw [sum_const, smul_eq_mul])
    have down : ∀ i ∈ F, R.card - 2 ≤ (exc i).card := fun i hi =>
      (low i hi).trans (card_le_card (excl i hi))
    have down' : F.card * (R.card - 2) ≤ ∑ i ∈ F, (exc i).card := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_le_sum down
    rw [F4] at down'
    have R4 : R.card = 4 := by lia
    have I5 : I.card = 5 := by lia
    have two : ∀ i ∈ F, (exc i).card = 2 := by
      intro i hi
      have h1 := down i hi
      rw [R4] at h1
      have h2 := sum_le_sum (s := F.erase i) (f := fun _ => 2) (g := fun j => (exc j).card)
        fun j hj => by
          have := down j (mem_of_mem_erase hj)
          rwa [R4] at this
      rw [sum_const, card_erase_of_mem hi, F4, smul_eq_mul] at h2
      have h3 := sum_erase_add F (fun j => (exc j).card) hi
      lia
    have each : ∀ s ∈ R, (F.filter fun i => s ∈ exc i).card = 2 := by
      intro s hs
      refine le_antisymm (most s hs) (not_lt.mp fun h => ?_)
      have h1 := sum_lt_sum most ⟨s, hs, h⟩
      rw [← double, sum_congr rfl two, sum_const, sum_const, F4, R4] at h1
      simp at h1
    have shape : ∀ i ∈ F, outer G (D i) ⊆ R ∧ D i = branch G I i ∧ (D i).card + 1 = K ∧
        (∀ p ∈ outer G (D i), ∀ z ∈ branch G I i, G.Adj p z) ∧
        (∀ s ∈ R, s ∈ exc i ↔ s ∉ outer G (D i)) := by
      intro i hi
      obtain ⟨hDi, subi⟩ := hD i hi
      have eqx : R \ outer G (D i) = exc i := eq_of_subset_of_card_le (excl i hi) (by
        have := low i hi
        rw [two i hi]; lia)
      have oR : outer G (D i) ⊆ R := by
        have h1 := card_sdiff_add_card_inter R (outer G (D i))
        rw [eqx, two i hi, R4] at h1
        have : R ∩ outer G (D i) = outer G (D i) :=
          eq_of_subset_of_card_le inter_subset_right (by rw [hDi.two]; lia)
        exact this ▸ inter_subset_left
      have comp : ∀ p ∈ outer G (D i), ∀ z ∈ branch G I i, G.Adj p z := by
        intro p hp z hz
        by_contra h
        have : p ∈ exc i := mem_filter.mpr ⟨oR hp, z, hz, h⟩
        rw [← eqx] at this
        exact (mem_sdiff.mp this).2 hp
      have eqB : D i = branch G I i := by
        refine Finset.Subset.antisymm subi fun z hz => by_contra fun h => ?_
        obtain ⟨d, hd⟩ := hDi.ne
        have : z ∈ outer G (D i) := mem_filter.mpr ⟨mem_univ _, h, d, hd,
          branch_clique hF hI h5 (FI i hi) hz (subi hd) fun e => h (e ▸ hd)⟩
        exact (mem_branch.mp hz).1 (oR this)
      have small : (D i).card + 1 ≤ K := by
        obtain ⟨p, hp⟩ : (outer G (D i)).Nonempty := card_pos.mp (by rw [hDi.two]; lia)
        have pD : p ∉ D i := (mem_filter.mp hp).2.1
        have : (insert p (D i) : Set V).Pairwise G.Adj := hDi.clique.insert fun z hz _ =>
          ⟨comp p hp z (subi hz), (comp p hp z (subi hz)).symm⟩
        have h1 := clq (insert p (D i)) (by rwa [coe_insert])
        rwa [card_insert_of_notMem pD] at h1
      have := (facts _ hDi).1
      refine ⟨oR, eqB, by lia, comp, fun s hs => ?_⟩
      rw [← eqx, mem_sdiff]
      exact and_iff_right hs
    have deg2 : ∀ s ∈ R, (F.filter fun i => s ∈ outer G (D i)).card = 2 := by
      intro s hs
      have h1 := card_filter_add_card_filter_not (s := F) (fun i => s ∈ exc i)
      rw [each s hs, F4] at h1
      have : (F.filter fun i => s ∉ exc i) = F.filter fun i => s ∈ outer G (D i) := by
        refine filter_congr fun i hi => ?_
        rw [(shape i hi).2.2.2.2 s hs, not_not]
      rw [this] at h1
      lia
    obtain ⟨i0, hi0⟩ : F.Nonempty := card_pos.mp (by lia)
    obtain ⟨p0, q0, pq0, o0⟩ := card_eq_two.mp (hD i0 hi0).1.two
    obtain ⟨b0, hb0⟩ := (hD i0 hi0).1.ne
    obtain ⟨f, hf⟩ := hG.del b0
    have b0B := (hD i0 hi0).2 hb0
    have far : ∀ i ∈ F, i ≠ i0 → ∀ z ∈ branch G I i, z ≠ b0 := by
      intro i hi hne z hz e
      exact (branch_anticomplete hF hI h5 (FI i hi) (FI i0 hi0) hne hz b0B).1 e
    have eqcol : ∀ i ∈ F, i ≠ i0 → ∀ p ∈ outer G (D i), ∀ q ∈ outer G (D i), f p = f q := by
      intro i hi hne p hp q hq
      obtain ⟨oR, eqB, size, comp, -⟩ := shape i hi
      have pb : ∀ p ∈ outer G (D i), p ≠ b0 := fun p hp e =>
        (mem_branch.mp b0B).1 (e ▸ oR hp)
      have zb : ∀ z ∈ D i, z ≠ b0 := fun z hz => far i hi hne z (eqB ▸ hz)
      have inj : Set.InjOn f (D i) := by
        intro x hx y hy e
        by_contra h
        exact hf x y (zb x hx) (zb y hy) ((hD i hi).1.clique hx hy h) e
      have miss : ∀ p ∈ outer G (D i), f p ∈ univ \ (D i).image f := by
        intro p hp
        refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
        obtain ⟨z, hz, e⟩ := mem_image.mp h
        exact hf z p (zb z hz) (pb p hp) (comp p hp z (eqB ▸ hz)).symm e
      have one : (univ \ (D i).image f).card ≤ 1 := by
        rw [card_sdiff_of_subset (subset_univ _), card_image_of_injOn inj, card_univ,
          Fintype.card_fin]
        lia
      exact card_le_one.mp one _ (miss p hp) _ (miss q hq)
    set step : V → V → Prop := fun x y => ∃ i ∈ F.erase i0, x ∈ outer G (D i) ∧ y ∈ outer G (D i)
      with hstep
    set A := R.filter fun x => Relation.ReflTransGen step p0 x with hA
    have p0o : p0 ∈ outer G (D i0) := by rw [o0]; simp
    have q0o : q0 ∈ outer G (D i0) := by rw [o0]; simp
    have p0A : p0 ∈ A := mem_filter.mpr ⟨(shape i0 hi0).1 p0o, Relation.ReflTransGen.refl⟩
    have q0A : q0 ∈ A := by
      by_contra hq
      have even : Even (∑ x ∈ A, ((F.erase i0).filter fun i => x ∈ outer G (D i)).card) := by
        have sw := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (s := A) (t := F.erase i0) (fun x i => x ∈ outer G (D i))
        change Even (∑ x ∈ A, (bipartiteAbove (fun x i => x ∈ outer G (D i)) (F.erase i0) x).card)
        rw [sw]
        refine sum_induction _ Even (fun _ _ => Even.add) Even.zero fun i hi => ?_
        have hiF := mem_of_mem_erase hi
        rcases (bipartiteBelow (fun x i => x ∈ outer G (D i)) A i).eq_empty_or_nonempty
          with h | ⟨x, hx⟩
        · rw [h]; simp
        obtain ⟨hxA, hxo⟩ := mem_filter.mp hx
        have : bipartiteBelow (fun x i => x ∈ outer G (D i)) A i = outer G (D i) := by
          ext y
          refine ⟨fun h => (mem_filter.mp h).2, fun hy => mem_filter.mpr ⟨mem_filter.mpr
            ⟨(shape i hiF).1 hy, (mem_filter.mp hxA).2.tail ⟨i, hi, hxo, hy⟩⟩, hy⟩⟩
        rw [this, (hD i hiF).1.two]
        decide
      have val : ∀ x ∈ A, ((F.erase i0).filter fun i => x ∈ outer G (D i)).card +
          (if x = p0 then 1 else 0) = 2 := by
        intro x hx
        have xR := (mem_filter.mp hx).1
        have h1 := deg2 x xR
        have hx0 : x ∈ outer G (D i0) ↔ x = p0 := by
          rw [o0, mem_insert, mem_singleton]
          exact ⟨fun h => h.resolve_right fun e => hq (e ▸ hx), Or.inl⟩
        rw [filter_erase]
        by_cases h : x = p0
        · have : i0 ∈ F.filter fun i => x ∈ outer G (D i) :=
            mem_filter.mpr ⟨hi0, hx0.mpr h⟩
          rw [card_erase_of_mem this, h1, ite_eq_left h]
        · have : i0 ∉ F.filter fun i => x ∈ outer G (D i) := fun hm =>
            h (hx0.mp (mem_filter.mp hm).2)
          rw [erase_eq_self.mpr this, h1, ite_eq_right h]
      have tot := sum_congr rfl val
      rw [sum_add_distrib, sum_ite_eq' A p0, ite_eq_left p0A, sum_const, smul_eq_mul] at tot
      obtain ⟨m, hm⟩ := even
      lia
    have f00 : f p0 = f q0 := by
      have : ∀ x, Relation.ReflTransGen step p0 x → f p0 = f x := by
        intro x h
        induction h with
        | refl => rfl
        | tail _ hxy ih =>
          obtain ⟨i, hi, hx, hy⟩ := hxy
          exact ih.trans (eqcol i (mem_of_mem_erase hi) (ne_of_mem_erase hi) _ hx _ hy)
      exact this q0 (mem_filter.mp q0A).2
    obtain ⟨oR, eqB, size, comp, -⟩ := shape i0 hi0
    obtain ⟨g, hg⟩ : ∃ g : V → Fin K, Set.InjOn g (D i0) ∧ ∀ z ∈ D i0, g z ≠ f p0 := by
      have card : (D i0).card = (univ.erase (f p0)).card := by
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; lia
      let e := Finset.equivOfCardEq card
      refine ⟨fun z => if h : z ∈ D i0 then (e ⟨z, h⟩).1 else f p0, fun x hx y hy h => ?_,
        fun z hz => ?_⟩
      · simp only [dite_eq_left (mem_coe.mp hx), dite_eq_left (mem_coe.mp hy)] at h
        exact Subtype.ext_iff.mp (e.injective (Subtype.ext h))
      · simp only [dite_eq_left hz]
        exact ne_of_mem_erase (e ⟨z, hz⟩).2
    refine hG.not_col ⟨fun v => if v ∈ D i0 then g v else f v, fun x y hxy => ?_⟩
    have out : ∀ x ∈ D i0, ∀ y ∉ D i0, G.Adj x y → g x ≠ f y := by
      intro x hx y hy h e
      have yo : y ∈ outer G (D i0) := mem_filter.mpr ⟨mem_univ _, hy, x, hx, h.symm⟩
      have : f y = f p0 := by
        rw [o0, mem_insert, mem_singleton] at yo
        rcases yo with rfl | rfl
        exacts [rfl, f00.symm]
      exact hg.2 x hx (e.trans this)
    by_cases hx : x ∈ D i0 <;> by_cases hy : y ∈ D i0 <;> simp only [hx, hy, ↓reduceIte]
    · exact fun e => hxy.ne (hg.1 hx hy e)
    · exact out x hx y hy hxy
    · exact (out y hy x hx hxy.symm).symm
    · exact hf x y (fun e => hx (e ▸ hb0)) (fun e => hy (e ▸ hb0)) hxy
  have pick : ∀ i, ∃ v, i ∈ E → ∀ D, Elig G D → D ⊆ branch G I i → v ∈ D := by
    intro i
    by_cases hi : i ∈ E
    · obtain ⟨h1, h2⟩ := mem_filter.mp hi
      obtain ⟨v, hv⟩ := common i h1 h2
      exact ⟨v, fun _ => hv⟩
    · exact ⟨i, fun h => absurd h hi⟩
  choose v hv using pick
  refine ⟨E.image v, card_image_le.trans E3, fun D hD => ?_⟩
  obtain ⟨i, hi, sub⟩ := (facts D hD).2
  have iE : i ∈ E := mem_filter.mpr ⟨hi, D, hD, sub⟩
  exact ⟨v i, mem_inter.mpr ⟨mem_image_of_mem _ iE, hv i iE D hD sub⟩⟩

end PathPerfectThreeIsolates

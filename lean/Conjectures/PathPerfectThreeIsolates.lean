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
import Mathlib.Tactic.TFAE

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

omit [Fintype V] [DecidableRel G.Adj] in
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

omit [Fintype V] [DecidableRel G.Adj] in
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

omit [Fintype V] in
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


/-- Connectivity of the graph after deleting `v`. -/
def ConnAvoid (G : SimpleGraph V) (v : V) : Prop :=
  ∀ a b, a ≠ v → b ≠ v → Relation.ReflTransGen (fun x y => G.Adj x y ∧ y ≠ v) a b

omit [Fintype V] [DecidableRel G.Adj] in
lemma Critical.connAvoid (hG : Critical G K) (v : V) : ConnAvoid G v := by
  intro a b ha hb
  by_contra h
  refine hG.no_clique_cut {v} (by simp)
    (fun x => Relation.ReflTransGen (fun x y => G.Adj x y ∧ y ≠ v) a x) (a := a) (b := b)
    (by simpa) (by simpa) Relation.ReflTransGen.refl h (fun x y _ hy hx hny hxy => hny ?_)
  rw [mem_singleton] at hy
  exact hx.tail ⟨hxy, hy⟩

omit [Fintype V] [DecidableRel G.Adj] in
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

omit [Fintype V] [DecidableRel G.Adj] in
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

omit [Fintype V] [DecidableRel G.Adj] in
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

omit [DecidableRel G.Adj] in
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

omit [Fintype V] [DecidableRel G.Adj] in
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

/-! ## The longest cycle -/

/-- `G` with one more vertex, adjacent to everything. -/
def cone (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj a b := match a, b with
    | some x, some y => G.Adj x y
    | none, none => False
    | _, _ => True
  symm := ⟨fun a b h => by
    rcases a with - | x <;> rcases b with - | y
    exacts [h, trivial, trivial, h.symm]⟩
  loopless := ⟨fun a h => by
    rcases a with - | x
    exacts [h, G.irrefl h]⟩

instance : DecidableRel (cone G).Adj := fun a b => by
  rcases a with - | x <;> rcases b with - | y <;> unfold cone <;> infer_instance

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
@[simp] lemma cone_some {x y : V} : (cone G).Adj (some x) (some y) ↔ G.Adj x y := Iff.rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma cone_none {a : Option V} (h : a ≠ none) : (cone G).Adj none a := by
  rcases a with - | x
  exacts [absurd rfl h, trivial]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma free_cone (hF : Free G) : Free (cone G) := by
  intro a b c x y z hnd hab hbc hac hxy hxz hyz hfar
  have far : ∀ p ∈ [a, b, c], ∀ q ∈ [x, y, z], p ≠ none ∧ q ≠ none := by
    intro p hp q hq
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact hfar p hp q hq (h ▸ cone_none fun e => by
        have := (List.nodup_append.mp (show ([a, b, c] ++ [x, y, z]).Nodup from hnd)).2.2 p hp q hq
        exact this (h.trans e.symm))
    · exact hfar p hp q hq (h ▸ (cone_none fun e => by
        have := (List.nodup_append.mp (show ([a, b, c] ++ [x, y, z]).Nodup from hnd)).2.2 p hp q hq
        exact this (e.trans h.symm)).symm)
  have h1 := far a (by simp) x (by simp)
  have h2 := far b (by simp) y (by simp)
  have h3 := far c (by simp) z (by simp)
  obtain ⟨a', rfl⟩ := Option.ne_none_iff_exists'.mp h1.1
  obtain ⟨b', rfl⟩ := Option.ne_none_iff_exists'.mp h2.1
  obtain ⟨c', rfl⟩ := Option.ne_none_iff_exists'.mp h3.1
  obtain ⟨x', rfl⟩ := Option.ne_none_iff_exists'.mp h1.2
  obtain ⟨y', rfl⟩ := Option.ne_none_iff_exists'.mp h2.2
  obtain ⟨z', rfl⟩ := Option.ne_none_iff_exists'.mp h3.2
  refine hF a' b' c' x' y' z' (List.Nodup.of_map some (by simpa using hnd)) hab hbc hac hxy hxz
    hyz fun p hp q hq => ?_
  exact hfar (some p) (by simpa using hp) (some q) (by simpa using hq)

/-- Consecutive entries of a cyclic sequence. -/
def arc {W : Type*} (c : ℕ → W) (i k : ℕ) : List W := (List.range k).map fun t => c (i + t)

section Arc

variable {W : Type*} (c : ℕ → W)

lemma arc_add (i k m : ℕ) : arc c i (k + m) = arc c i k ++ arc c (i + k) m := by
  simp [arc, List.range_add, Function.comp_def, Nat.add_assoc]

lemma mem_arc {i k : ℕ} {x : W} : x ∈ arc c i k ↔ ∃ t < k, c (i + t) = x := by
  simp [arc]

lemma seg_arc {H : SimpleGraph W} (h : ∀ t, H.Adj (c t) (c (t + 1))) (i k : ℕ) :
    Seg H (arc c i (k + 1)) (c i) (c (i + k)) := by
  induction k with
  | zero => simpa [arc] using Seg.single (H := H) (c i)
  | succ k ih =>
    rw [arc_add c i (k + 1) 1]
    have : arc c (i + (k + 1)) 1 = [c (i + (k + 1))] := by simp [arc]
    rw [this]
    exact ih.append (h (i + k)) (Seg.single _)

end Arc

set_option maxHeartbeats 2000000 in
-- The longest-cycle argument is one long proof with a large context.
/-- A vertex-critical `P₃ + 3P₁`-free graph with a maximum independent set `I` of size ≥ 5 has
a spanning path if at least `|I| - 1` vertices outside `I` have two or more neighbors in `I`. -/
theorem exists_spanning_path (hF : Free G) (hG : Critical G K) {I : Finset V}
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬G.Adj x y)
    (hmax : ∀ A : Finset V, (∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y) → A.card ≤ I.card)
    (h5 : 5 ≤ I.card) (hR : I.card ≤ (conn G I).card + 1) :
    ∃ l, IsPath G l ∧ ∀ v, v ∈ l := by
  classical
  have MI : MaxIndep G I := by
    refine ⟨hI, fun v hv => by_contra fun h => ?_⟩
    push Not at h
    have := hmax (insert v I) fun x hx y hy => by
      rcases mem_insert.mp hx with h1 | h1 <;> rcases mem_insert.mp hy with h2 | h2
      · rw [h1, h2]; exact G.irrefl
      · rw [h1]; exact h y h2
      · rw [h2]; exact fun e => h x h1 e.symm
      · exact hI x h1 y h2
    rw [card_insert_of_notMem hv] at this
    lia
  have V5 : 5 ≤ Fintype.card V := h5.trans (card_le_univ _)
  have third : ∀ a b : V, ∃ c, c ≠ a ∧ c ≠ b := by
    intro a b
    have : (univ \ {a, b} : Finset V).Nonempty := by
      refine card_pos.mp ?_
      have h1 := le_card_sdiff ({a, b} : Finset V) univ
      have h2 := card_le_two (a := a) (b := b)
      rw [card_univ] at h1
      lia
    obtain ⟨c, hc⟩ := this
    have := (mem_sdiff.mp hc).2
    rw [mem_insert, mem_singleton, not_or] at this
    exact ⟨c, this⟩
  obtain ⟨v1, -⟩ : I.Nonempty := card_pos.mp (by lia)
  -- the chromatic number is at least four
  have K3 : 2 ≤ K := by
    by_contra h
    obtain ⟨c, hc, -⟩ := third v1 v1
    obtain ⟨f, hf⟩ := hG.del c
    have : K = 0 ∨ K = 1 := by lia
    rcases this with rfl | rfl
    · exact (f v1).elim0
    · refine hG.not_col ⟨fun _ => 0, fun a b hab _ => ?_⟩
      obtain ⟨d, hda, hdb⟩ := third a b
      obtain ⟨g, hg⟩ := hG.del d
      exact hg a b hda.symm hdb.symm hab (Subsingleton.elim _ _)
  rcases eq_or_lt_of_le K3 with h2 | K3
  · subst h2
    exact spanning_path_of_two hG
  replace K3 : 3 ≤ K := K3
  have hconn : ∀ a b : V, Relation.ReflTransGen (fun x y => G.Adj x y ∧ True) a b := by
    intro a b
    obtain ⟨c, hca, hcb⟩ := third a b
    exact Relation.ReflTransGen.mono (fun _ _ h => ⟨h.1, trivial⟩) _ _
      (hG.connAvoid c a b hca.symm hcb.symm)
  have hdeg : ∀ v w : V, ∃ u, G.Adj v u ∧ u ≠ w := by
    intro v w
    have : 1 < (G.neighborFinset v).card := by
      rw [G.card_neighborFinset_eq_degree]
      exact lt_of_lt_of_le (by lia) (hG.le_degree v)
    obtain ⟨u, hu, huw⟩ := exists_mem_ne this w
    exact ⟨u, (G.mem_neighborFinset _ _).mp hu, huw⟩
  obtain ⟨T0, T03, hit⟩ := exists_hitting hF hG K3 MI h5 hR
  obtain ⟨T, T0T, -, T3⟩ := exists_subsuperset_card_eq (subset_univ T0) T03
    (show 3 ≤ (univ : Finset V).card by rw [card_univ]; lia)
  replace hit : ∀ D, Elig G D → (T ∩ D).Nonempty := fun D hD =>
    (hit D hD).mono (inter_subset_inter_right T0T)
  obtain ⟨t1, t2, t3, t12, t13, t23, Teq⟩ := card_eq_three.mp T3
  obtain ⟨P, hP, m1, m2, m3⟩ := exists_path_three (fun v => hG.connAvoid v) hdeg hconn
    (c := t3) t12
  have TP : ∀ t ∈ T, t ∈ P := by
    intro t ht
    rw [Teq, mem_insert, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    exacts [m1, m2, m3]
  -- a longest cycle of the cone through the new vertex and `T`
  set H := cone G with hH
  set Good := fun C : List (Option V) => Closed H C ∧ none ∈ C ∧ ∀ t ∈ T, some t ∈ C with hGood
  have start : Good (none :: P.map some) := by
    have Pne : P ≠ [] := List.ne_nil_of_mem m1
    have seg : Seg H (P.map some) (some (P.head Pne)) (some (P.getLast Pne)) := by
      refine ⟨(List.isChain_map some).mpr (hP.2.imp fun _ _ h => h), ?_, ?_⟩
      · rw [List.head?_map, List.head?_eq_some_head Pne]; rfl
      · rw [List.getLast?_map, List.getLast?_eq_some_getLast Pne]; rfl
    refine ⟨⟨List.nodup_cons.mpr ⟨by simp, hP.1.map (Option.some_injective _)⟩, none,
      some (P.getLast Pne), (Seg.single none).append (cone_none (by simp)) seg,
      (cone_none (G := G) (by simp)).symm⟩, List.mem_cons_self, fun t ht => ?_⟩
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem (TP t ht))
  obtain ⟨C, hC, longest⟩ : ∃ C, Good C ∧ ∀ C', Good C' → C'.length ≤ C.length := by
    set Q := fun n => ∃ C, Good C ∧ C.length = n with hQ
    have bd : ∀ C, Good C → C.length ≤ Fintype.card (Option V) := fun C h =>
      h.1.1.length_le_card
    have q0 : Q _ := ⟨_, start, rfl⟩
    obtain ⟨C, hC, hlen⟩ := Nat.findGreatest_spec (bd _ start) q0
    exact ⟨C, hC, fun C' h => hlen ▸ Nat.le_findGreatest (bd _ h) ⟨C', h, rfl⟩⟩
  obtain ⟨hcl, noneC, TC⟩ := hC
  by_cases all : ∀ v, some v ∈ C
  · obtain ⟨t, b, perm, hnd, hs, -⟩ := hcl.rotate noneC
    have nt : none ∉ t := (List.nodup_cons.mp hnd).1
    obtain ⟨l, rfl⟩ : ∃ l : List V, t = l.map some := by
      refine ⟨t.filterMap id, ?_⟩
      clear hs hnd perm
      induction t with
      | nil => rfl
      | cons a t ih =>
        rcases a with - | a
        · exact absurd List.mem_cons_self nt
        · exact congrArg (some a :: ·) (ih fun h => nt (List.mem_cons_of_mem _ h))
    refine ⟨l, ⟨(List.nodup_cons.mp hnd).2.of_map some, ?_⟩, fun v => ?_⟩
    · exact ((List.isChain_map some).mp hs.chain.tail).imp fun _ _ h => h
    · have := perm.mem_iff.mpr (all v)
      simpa using this
  exfalso
  push Not at all
  obtain ⟨v, hv⟩ := all
  set n := C.length with hn
  have n0 : 0 < n := List.length_pos_of_mem noneC
  set c : ℕ → Option V := fun i => C[i % n]'(Nat.mod_lt _ n0) with hc
  have cper : ∀ i, c (i + n) = c i := fun i => by simp only [hc, Nat.add_mod_right]
  have cinj : ∀ i j, c i = c j ↔ i % n = j % n := fun i j =>
    hcl.1.getElem_inj_iff
  have cC : ∀ i, c i ∈ C := fun i => List.getElem_mem _
  have Cc : ∀ x ∈ C, ∃ i < n, c i = x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ⟨i, hi, by simp only [hc, Nat.mod_eq_of_lt (show i < n by exact hi)]⟩
  have rot : ∀ i, arc c i n = C.rotate i := by
    intro i
    refine List.ext_getElem (by simp [arc, hn]) fun t h1 h2 => ?_
    rw [List.getElem_rotate]
    simp only [arc, List.getElem_map, List.getElem_range, hc, Nat.add_comm i t]
    rfl
  have arcp : ∀ i, (arc c i n).Perm C := fun i => rot i ▸ List.rotate_perm C i
  have step : ∀ t, H.Adj (c t) (c (t + 1)) := by
    intro t
    obtain ⟨hnd, a, b, hs, e⟩ := hcl
    have m : t % n < n := Nat.mod_lt _ n0
    have next : (t + 1) % n = (t % n + 1) % n := (Nat.mod_add_mod _ _ _).symm
    by_cases h : t % n + 1 < n
    · have := hs.chain.getElem (t % n) h
      simp only [hc, next, Nat.mod_eq_of_lt h]
      exact this
    · have e1 : t % n = n - 1 := by lia
      have e2 : (t + 1) % n = 0 := by
        rw [next, show t % n + 1 = n by lia, Nat.mod_self]
      have hb : C[n - 1]'(by lia) = b := by
        have := hs.last
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by lia)] at this
        exact Option.some.inj this
      have ha : C[0]'n0 = a := by
        have := hs.head
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem n0] at this
        exact Option.some.inj this
      simp only [hc, e1, e2, hb, ha]
      exact e
  have sarc : ∀ i k, 0 < k → Seg H (arc c i k) (c i) (c (i + k - 1)) := by
    intro i k hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hk
    simpa using seg_arc c step i k
  -- the component of `v` outside the cycle
  set D := univ.filter fun w : Option V =>
    Relation.ReflTransGen (fun x y => H.Adj x y ∧ y ∉ C) (some v) w with hD
  have vD : some v ∈ D := mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.refl⟩
  have DC : ∀ d ∈ D, d ∉ C := by
    intro d hd
    have := (mem_filter.mp hd).2
    induction this with
    | refl => exact hv
    | tail _ h _ => exact h.2
  have Dcl : ∀ x ∈ D, ∀ y, H.Adj x y → y ∉ C → y ∈ D := fun x hx y h1 h2 =>
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.tail ⟨h1, h2⟩⟩
  have Dsome : ∀ d ∈ D, d ≠ none := fun d hd e => DC d hd (e ▸ noneC)
  have Dpath : ∀ d ∈ D, ∀ d' ∈ D, ∃ Q, Seg H Q d d' ∧ Q.Nodup ∧ ∀ q ∈ Q, q ∈ D := by
    have from_v : ∀ d ∈ D, Relation.ReflTransGen (fun x y => H.Adj x y ∧ y ∈ D) (some v) d := by
      intro d hd
      have := (mem_filter.mp hd).2
      clear hd
      induction this with
      | refl => exact Relation.ReflTransGen.refl
      | @tail x y hx h ih =>
        refine ih.tail ⟨h.1, mem_filter.mpr ⟨mem_univ _, hx.tail h⟩⟩
    have to_v : ∀ d ∈ D, Relation.ReflTransGen (fun x y => H.Adj x y ∧ y ∈ D) d (some v) := by
      intro d hd
      have := from_v d hd
      clear hd
      induction this with
      | refl => exact Relation.ReflTransGen.refl
      | @tail x y hx h ih =>
        have xD : x ∈ D := by
          rcases Relation.ReflTransGen.cases_tail hx with rfl | ⟨_, _, h'⟩
          exacts [vD, h'.2]
        exact Relation.ReflTransGen.head ⟨h.1.symm, xD⟩ ih
    intro d hd d' hd'
    obtain ⟨Q, ⟨qn, qc⟩, qh, ql, qD⟩ := exists_path (A := (D : Set (Option V))) hd
      ((to_v d hd).trans (from_v d' hd'))
    exact ⟨Q, ⟨qc, qh, ql⟩, qn, qD⟩
  have longer : ∀ (l Q : List (Option V)) (a b : Option V) (k : ℕ), Seg H l a b → H.Adj b a →
      l.Perm (arc c k n ++ Q) → Q.Nodup → (∀ q ∈ Q, q ∉ C) → Q ≠ [] → False := by
    intro l Q a b k hs e perm qn qC qne
    have perm' : l.Perm (C ++ Q) := perm.trans ((arcp k).append_right Q)
    have nd : l.Nodup := perm'.nodup_iff.mpr (List.nodup_append.mpr
      ⟨hcl.1, qn, fun x hx y hy e => qC y hy (e ▸ hx)⟩)
    have mem : ∀ x ∈ C, x ∈ l := fun x hx => perm'.mem_iff.mpr (List.mem_append_left _ hx)
    have := longest l ⟨⟨nd, a, b, hs, e⟩, mem _ noneC, fun t ht => mem _ (TC t ht)⟩
    rw [perm'.length_eq, List.length_append] at this
    have := List.length_pos_of_ne_nil qne
    lia
  set contact := fun i => ∃ d ∈ D, H.Adj (c i) d with hcontact
  have cont_congr : ∀ i j, c i = c j → contact i → contact j := fun i j e h => by
    simpa only [hcontact, e] using h
  have link : ∀ i j, contact i → contact j → ∃ Q d d', Seg H Q d d' ∧ H.Adj (c i) d ∧
      H.Adj d' (c j) ∧ Q.Nodup ∧ (∀ q ∈ Q, q ∈ D) ∧ Q ≠ [] := by
    intro i j ⟨d, hd, e1⟩ ⟨d', hd', e2⟩
    obtain ⟨Q, hs, qn, qD⟩ := Dpath d hd d' hd'
    exact ⟨Q, d, d', hs, e1, e2.symm, qn, qD, hs.ne_nil⟩
  have modne : ∀ i t, 0 < t → t < n → c (i + t) ≠ c i := by
    intro i t h0 ht e
    rw [cinj] at e
    have h1 : n ∣ (i + t) - i := (Nat.modEq_iff_dvd' (by lia)).mp e.symm
    rw [Nat.add_sub_cancel_left] at h1
    exact absurd (Nat.le_of_dvd h0 h1) (by lia)
  have full : ∀ i m, m < n → arc c i n = arc c i m ++ arc c (i + m) (n - m) := by
    intro i m hm
    rw [← arc_add, show m + (n - m) = n by lia]
  have wrap : ∀ i m, m < n → c (i + m + (n - m) - 1) = c (i + n - 1) := by
    intro i m hm
    rw [show i + m + (n - m) - 1 = i + n - 1 by lia]
  have pred_next : ∀ i, c (i + n - 1 + 1) = c i := by
    intro i
    rw [show i + n - 1 + 1 = i + n by lia, cper]
  have adj_pred : ∀ i, H.Adj (c (i + n - 1)) (c i) := fun i => by
    have := step (i + n - 1)
    rwa [pred_next] at this
  -- no two consecutive contacts
  have F1 : ∀ i, contact i → ¬contact (i + 1) := by
    intro i h1 h2
    obtain ⟨Q, d, d', hs, e1, e2, qn, qD, qne⟩ := link i (i + 1) h1 h2
    have s1 : Seg H (arc c (i + 1) n) (c (i + 1)) (c i) := by
      have := sarc (i + 1) n n0
      rwa [show i + 1 + n - 1 = i + n by lia, cper] at this
    exact longer _ Q _ _ (i + 1) (s1.append e1 hs) e2 (List.Perm.refl _) qn
      (fun q hq => DC q (qD q hq)) qne
  -- two contacts at positions `i` and `i + m`: the successors are not joined
  have F2 : ∀ i m, 0 < m → m < n → contact i → contact (i + m) → ∀ (w : List (Option V)) (a b),
      Seg H w a b → H.Adj (c (i + 1)) a → H.Adj b (c (i + m + 1)) → w.Nodup →
      (∀ q ∈ w, q ∉ C ∧ q ∉ D) → False := by
    intro i m m0 mn h1 h2 w a b hw e3 e4 wn wC
    obtain ⟨Q, d, d', hs, e1, e2, qn, qD, qne⟩ := link i (i + m) h1 h2
    have sA : Seg H (arc c (i + 1) m) (c (i + 1)) (c (i + m)) := by
      have := sarc (i + 1) m m0
      rwa [show i + 1 + m - 1 = i + m by lia] at this
    have sB : Seg H (arc c (i + m + 1) (n - m)) (c (i + m + 1)) (c i) := by
      have := sarc (i + m + 1) (n - m) (by lia)
      rwa [show i + m + 1 + (n - m) - 1 = i + n by lia, cper] at this
    have s := (((sB.append e1 hs).append e2 sA.reverse).append e3 hw)
    refine longer _ (Q ++ w) _ _ (i + 1) s e4 ?_ ?_ ?_ (by simp [qne])
    · rw [full (i + 1) m mn, show i + 1 + m = i + m + 1 by lia]
      rw [List.perm_iff_count]
      intro x
      simp only [List.count_append, List.count_reverse]
      lia
    · exact List.nodup_append.mpr ⟨qn, wn, fun x hx y hy e => (wC y hy).2 (e ▸ qD x hx)⟩
    · intro q hq
      rcases List.mem_append.mp hq with h | h
      exacts [DC q (qD q h), (wC q h).1]
  -- the predecessors of two contacts are not joined
  have F4 : ∀ i m, 0 < m → m < n → contact i → contact (i + m) →
      ¬H.Adj (c (i + n - 1)) (c (i + m + n - 1)) := by
    intro i m m0 mn h1 h2 e3
    obtain ⟨Q, d, d', hs, e1, e2, qn, qD, qne⟩ := link i (i + m) h1 h2
    have sA : Seg H (arc c i m) (c i) (c (i + m - 1)) := sarc i m m0
    have sB : Seg H (arc c (i + m) (n - m)) (c (i + m)) (c (i + n - 1)) := by
      have := sarc (i + m) (n - m) (by lia)
      rwa [wrap i m mn] at this
    have e' : c (i + m + n - 1) = c (i + m - 1) := by
      rw [show i + m + n - 1 = i + m - 1 + n by lia, cper]
    have s := ((sA.reverse.append e1 hs).append e2 sB)
    refine longer _ Q _ _ i s (e' ▸ e3) ?_ qn (fun q hq => DC q (qD q hq)) qne
    rw [full i m mn]
    rw [List.perm_iff_count]
    intro x
    simp only [List.count_append, List.count_reverse]
    lia
  -- the crossing detour
  have F5 : ∀ b p q, p < q → q + 1 < n → contact (b + p) → contact (b + q) →
      H.Adj (c (b + n - 1)) (c (b + p + 1)) → H.Adj (c b) (c (b + q + 1)) → False := by
    intro b p q pq qn' h1 h2 e3 e4
    obtain ⟨Q, d, d', hs, e1, e2, qn, qD, qne⟩ := link (b + p) (b + q) h1 h2
    have sE : Seg H (arc c b (p + 1)) (c b) (c (b + p)) := by
      have := sarc b (p + 1) (by lia)
      rwa [show b + (p + 1) - 1 = b + p by lia] at this
    have sF : Seg H (arc c (b + p + 1) (q - p)) (c (b + p + 1)) (c (b + q)) := by
      have := sarc (b + p + 1) (q - p) (by lia)
      rwa [show b + p + 1 + (q - p) - 1 = b + q by lia] at this
    have sG : Seg H (arc c (b + q + 1) (n - q - 1)) (c (b + q + 1)) (c (b + n - 1)) := by
      have := sarc (b + q + 1) (n - q - 1) (by lia)
      rwa [show b + q + 1 + (n - q - 1) - 1 = b + n - 1 by lia] at this
    have s := (((sE.append e1 hs).append e2 sF.reverse).append e3.symm sG.reverse)
    refine longer _ Q _ _ b s e4.symm ?_ qn (fun q hq => DC q (qD q hq)) qne
    have split : arc c b n = arc c b (p + 1) ++ arc c (b + p + 1) (q - p) ++
        arc c (b + q + 1) (n - q - 1) := by
      rw [show b + p + 1 = b + (p + 1) by lia, ← arc_add,
        show b + q + 1 = b + (p + 1 + (q - p)) by lia, ← arc_add,
        show p + 1 + (q - p) + (n - q - 1) = n by lia]
    rw [split, List.perm_iff_count]
    intro x
    simp only [List.count_append, List.count_reverse]
    lia
  -- positions of contacts
  set Kt := (range n).filter contact with hKt
  have shift : ∀ b i, ∃ t < n, ∀ s, c (b + t + s) = c (i + s) := by
    intro b i
    refine ⟨(i + (n - b % n)) % n, Nat.mod_lt _ n0, fun s => ?_⟩
    rw [cinj]
    have h1 := Nat.mod_lt b n0
    have h2 := Nat.mod_add_div b n
    have e : b + (i + (n - b % n)) + s = i + s + n * (b / n + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; lia
    exact (((Nat.mod_modEq (i + (n - b % n)) n).add_left b).add_right s).trans
      (show (b + (i + (n - b % n)) + s) % n = (i + s) % n by rw [e, Nat.add_mul_mod_self_left])
  have KtD : ∀ i, contact i → ∃ j ∈ Kt, c j = c i ∧ c (j + 1) = c (i + 1) := by
    intro i hi
    obtain ⟨t, tn, h⟩ := shift 0 i
    have h0 := h 0
    have h1 := h 1
    simp only [Nat.zero_add, Nat.add_zero] at h0 h1
    exact ⟨t, mem_filter.mpr ⟨mem_range.mpr tn, cont_congr i t h0.symm hi⟩, h0, h1⟩
  have KtI : ∀ i ∈ Kt, ∀ j ∈ Kt, c (i + 1) = c (j + 1) → i = j := by
    intro i hi j hj e
    have hi' := mem_range.mp (mem_filter.mp hi).1
    have hj' := mem_range.mp (mem_filter.mp hj).1
    rw [cinj] at e
    have := Nat.ModEq.add_right_cancel' 1 e
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at this
  have Ktm : ∀ i ∈ Kt, ∀ j ∈ Kt, i < j → ∃ m, 0 < m ∧ m < n ∧ j = i + m := by
    intro i hi j hj h
    have hj' := mem_range.mp (mem_filter.mp hj).1
    exact ⟨j - i, by lia, by lia, by lia⟩
  set X := Kt.image fun i => c (i + 1) with hX
  have Xcard : X.card = Kt.card := card_image_of_injOn fun i hi j hj e => KtI i hi j hj e
  have Xnc : ∀ x ∈ X, ∀ d ∈ D, ¬H.Adj x d := by
    intro x hx d hd e
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact F1 i (mem_filter.mp hi).2 ⟨d, hd, e⟩
  have XC : ∀ x ∈ X, x ∈ C := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    exact cC _
  have Xind : ∀ x ∈ X, ∀ y ∈ X, ¬H.Adj x y := by
    have key : ∀ i ∈ Kt, ∀ j ∈ Kt, i < j → ¬H.Adj (c (i + 1)) (c (j + 1)) := by
      intro i hi j hj h e
      obtain ⟨m, m0, mn, rfl⟩ := Ktm i hi j hj h
      obtain ⟨Q, d, d', hs, e1, e2, qn, qD, qne⟩ := link i (i + m) (mem_filter.mp hi).2
        (mem_filter.mp hj).2
      have sA : Seg H (arc c (i + 1) m) (c (i + 1)) (c (i + m)) := by
        have := sarc (i + 1) m m0
        rwa [show i + 1 + m - 1 = i + m by lia] at this
      have sB : Seg H (arc c (i + m + 1) (n - m)) (c (i + m + 1)) (c i) := by
        have := sarc (i + m + 1) (n - m) (by lia)
        rwa [show i + m + 1 + (n - m) - 1 = i + n by lia, cper] at this
      have s := ((sB.append e1 hs).append e2 sA.reverse)
      refine longer _ Q _ _ (i + 1) s e ?_ qn (fun q hq => DC q (qD q hq)) qne
      rw [full (i + 1) m mn, show i + 1 + m = i + m + 1 by lia, List.perm_iff_count]
      intro x
      simp only [List.count_append, List.count_reverse]
      lia
    intro x hx y hy e
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    rcases lt_trichotomy i j with h | rfl | h
    exacts [key i hi j hj h e, H.irrefl e, key j hj i hi h e.symm]
  -- at least three contacts
  set DV := univ.filter fun x : V => some x ∈ D with hDV
  have vDV : v ∈ DV := mem_filter.mpr ⟨mem_univ _, vD⟩
  have TD : ∀ t ∈ T, t ∉ DV := fun t ht h => DC _ (mem_filter.mp h).2 (TC t ht)
  set N := outer G DV with hN
  have NC : ∀ y ∈ N, some y ∈ C := by
    intro y hy
    obtain ⟨-, yD, d, hd, e⟩ := mem_filter.mp hy
    refine by_contra fun h => yD (mem_filter.mpr ⟨mem_univ _, ?_⟩)
    exact Dcl _ (mem_filter.mp hd).2 _ (cone_some.mpr e.symm) h
  have N2 : ∀ z, z ∉ DV → ∃ y ∈ N, y ≠ z := by
    intro z hz
    obtain ⟨t, ht, tz⟩ := exists_mem_ne (s := T) (by lia) z
    have walk := hG.connAvoid z v t (fun e => hz (e ▸ vDV)) tz
    have : ∀ a b, Relation.ReflTransGen (fun x y => G.Adj x y ∧ y ≠ z) a b → a ∈ DV → b ∉ DV →
        ∃ y ∈ N, y ≠ z := by
      intro a b h
      induction h with
      | refl => exact fun h1 h2 => absurd h1 h2
      | @tail x y _ hxy ih =>
        intro ha hy
        by_cases hx : x ∈ DV
        · exact ⟨y, mem_filter.mpr ⟨mem_univ _, hy, x, hx, hxy.1.symm⟩, hxy.2⟩
        · exact ih ha hx
    exact this v t walk vDV (TD t ht)
  have Ncard : 2 ≤ N.card := by
    obtain ⟨t, ht⟩ : T.Nonempty := card_pos.mp (by lia)
    obtain ⟨y, hy, -⟩ := N2 t (TD t ht)
    have yD : y ∉ DV := (mem_filter.mp hy).2.1
    obtain ⟨y', hy', ne⟩ := N2 y yD
    exact one_lt_card.mpr ⟨y', hy', y, hy, ne⟩
  have pos : ∀ x ∈ C, (∃ d ∈ D, H.Adj x d) → ∃ i ∈ Kt, c i = x := by
    intro x hx h
    obtain ⟨i, hi, e⟩ := Cc x hx
    exact ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, by simpa only [hcontact, e] using h⟩, e⟩
  obtain ⟨iu, iuK, iue⟩ := pos none noneC ⟨some v, vD, cone_none (by simp)⟩
  have Kt3 : N.card + 1 ≤ Kt.card := by
    have sub : insert none (N.image some) ⊆ Kt.image c := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_image.mpr ⟨iu, iuK, iue⟩
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨-, -, d, hd, e⟩ := mem_filter.mp hy
      obtain ⟨i, hi, h⟩ := pos (some y) (NC y hy) ⟨some d, (mem_filter.mp hd).2, cone_some.mpr e⟩
      exact mem_image.mpr ⟨i, hi, h⟩
    have := (card_le_card sub).trans card_image_le
    rwa [card_insert_of_notMem (by simp), card_image_of_injective _ (Option.some_injective _)]
      at this
  have FH : Free H := free_cone hF
  have h4 : 4 ≤ Kt.card := by
    by_contra h
    have N2' : N.card = 2 := by lia
    have X3 : X.card = 3 := by lia
    -- then the component is a clique with two outside neighbors
    have clique : (DV : Set V).Pairwise G.Adj := by
      intro a ha e he ne
      by_contra nadj
      have ha' : a ∈ DV := ha
      have he' : e ∈ DV := he
      obtain ⟨p, q, r, hp, hq, hr, pq, qr, pr, prne⟩ : ∃ p q r, p ∈ DV ∧ q ∈ DV ∧ r ∈ DV ∧
          G.Adj p q ∧ G.Adj q r ∧ ¬G.Adj p r ∧ p ≠ r := by
        obtain ⟨Q, hs, -, qD⟩ := Dpath _ (mem_filter.mp ha').2 _ (mem_filter.mp he').2
        have : ∀ a0 b0, Relation.ReflTransGen (fun x y => G.Adj x y ∧ y ∈ DV) a0 b0 → a0 = a →
            (b0 = a ∨ G.Adj a b0) ∨ ∃ p q r, p ∈ DV ∧ q ∈ DV ∧ r ∈ DV ∧
              G.Adj p q ∧ G.Adj q r ∧ ¬G.Adj p r ∧ p ≠ r := by
          intro a0 b0 h
          induction h with
          | refl => exact fun h => Or.inl (Or.inl h)
          | @tail x y hx hxy ih =>
            intro h0
            rcases ih h0 with (h | h) | h
            · exact Or.inl (Or.inr (h ▸ hxy.1))
            · by_cases h1 : y = a ∨ G.Adj a y
              · exact Or.inl h1
              push Not at h1
              have xD : x ∈ DV := by
                rcases Relation.ReflTransGen.cases_tail hx with h2 | ⟨_, _, h2⟩
                exacts [(h2.trans h0) ▸ ha', h2.2]
              exact Or.inr ⟨a, x, y, ha', xD, hxy.2, h, hxy.1, h1.2, h1.1.symm⟩
            · exact Or.inr h
        have walk : Relation.ReflTransGen (fun x y => G.Adj x y ∧ y ∈ DV) a e := by
          have lift : ∀ x y, Relation.ReflTransGen (fun x y => H.Adj x y ∧ y ∈ D) x y →
              ∀ x' y', x = some x' → y = some y' → x ∈ D →
              Relation.ReflTransGen (fun x y => G.Adj x y ∧ y ∈ DV) x' y' := by
            intro x y h
            induction h with
            | refl =>
              intro x' y' h1 h2 _
              rw [h1] at h2
              rw [Option.some.inj h2]
            | @tail m y hm hmy ih =>
              intro x' y' h1 h2 xD
              have mD : m ∈ D := by
                rcases Relation.ReflTransGen.cases_tail hm with h3 | ⟨_, _, h3⟩
                exacts [h3 ▸ xD, h3.2]
              obtain ⟨m', hm'⟩ := Option.ne_none_iff_exists'.mp (Dsome m mD)
              refine (ih x' m' h1 hm' xD).tail ⟨?_, mem_filter.mpr ⟨mem_univ _, h2 ▸ hmy.2⟩⟩
              have := hmy.1
              rw [hm', h2] at this
              exact this
          refine lift (some a) (some e) ?_ a e rfl rfl (mem_filter.mp ha').2
          have chain : ∀ (Q : List (Option V)) x y, Seg H Q x y → (∀ q ∈ Q, q ∈ D) →
              Relation.ReflTransGen (fun x y => H.Adj x y ∧ y ∈ D) x y := by
            intro Q
            induction Q with
            | nil => exact fun x y h => absurd rfl h.ne_nil
            | cons z Q ih =>
              intro x y h hQ
              have zx : z = x := by simpa using h.head
              subst zx
              rcases Q with - | ⟨w, Q⟩
              · have : z = y := by simpa using h.last
                rw [this]
              have ch := List.isChain_cons_cons.mp h.chain
              refine Relation.ReflTransGen.head ⟨ch.1, hQ w (by simp)⟩
                (ih w y ⟨ch.2, rfl, ?_⟩ fun q hq => hQ q (List.mem_cons_of_mem _ hq))
              have := h.last
              rwa [List.getLast?_cons_cons] at this
          exact chain Q _ _ hs qD
        rcases this a e walk rfl with (h | h) | h
        exacts [absurd h ne.symm, absurd h nadj, h]
      obtain ⟨x, y, z, xy, xz, yz, Xeq⟩ := card_eq_three.mp X3
      have far : ∀ w ∈ X, ∀ u ∈ DV, some u ≠ w ∧ ¬H.Adj (some u) w := by
        intro w hw u hu
        have uD := (mem_filter.mp hu).2
        exact ⟨fun e => DC _ uD (e ▸ XC w hw), fun e => Xnc w hw _ uD e.symm⟩
      have xX : x ∈ X := by rw [Xeq]; simp
      have yX : y ∈ X := by rw [Xeq]; simp
      have zX : z ∈ X := by rw [Xeq]; simp
      refine FH (some p) (some q) (some r) x y z ?_ pq qr pr (Xind x xX y yX) (Xind x xX z zX)
        (Xind y yX z zX) ?_
      · change ([some p, some q, some r] ++ [x, y, z]).Nodup
        rw [List.nodup_append]
        refine ⟨by simp [pq.ne, qr.ne, prne], by simp [xy, xz, yz], fun s hs t ht => ?_⟩
        have tX : t ∈ X := by
          rw [Xeq]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          simp only [mem_insert, mem_singleton]
          exact ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl
        exacts [(far t tX p hp).1, (far t tX q hq).1, (far t tX r hr).1]
      · intro s hs t ht
        have tX : t ∈ X := by rw [Xeq]; simpa using ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl
        exacts [(far t tX p hp).2, (far t tX q hq).2, (far t tX r hr).2]
    obtain ⟨t, ht⟩ := hit DV ⟨⟨v, vDV⟩, clique, N2'⟩
    obtain ⟨h1, h2⟩ := mem_inter.mp ht
    exact TD t h1 h2
  -- a maximal independent set containing the successors and a vertex of the component
  set J0 := insert (some v) X with hJ0
  have vX : some v ∉ X := fun h => hv (XC _ h)
  have J0ind : ∀ x ∈ J0, ∀ y ∈ J0, ¬H.Adj x y := by
    intro x hx y hy
    rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
    exacts [H.irrefl, fun e => Xnc y hy _ vD e.symm, Xnc x hx _ vD, Xind x hx y hy]
  obtain ⟨J, J0J, Jind, Jdom⟩ : ∃ J, J0 ⊆ J ∧ (∀ x ∈ J, ∀ y ∈ J, ¬H.Adj x y) ∧
      ∀ w ∉ J, ∃ i ∈ J, H.Adj w i := by
    set F := univ.filter fun J : Finset (Option V) => J0 ⊆ J ∧ ∀ x ∈ J, ∀ y ∈ J, ¬H.Adj x y
      with hFs
    have J0F : J0 ∈ F := mem_filter.mpr ⟨mem_univ _, Finset.Subset.rfl, J0ind⟩
    obtain ⟨J, hJ, big⟩ := exists_max_image F card ⟨J0, J0F⟩
    obtain ⟨-, sub, ind⟩ := mem_filter.mp hJ
    refine ⟨J, sub, ind, fun w hw => by_contra fun h => ?_⟩
    push Not at h
    have : insert w J ∈ F := by
      refine mem_filter.mpr ⟨mem_univ _, sub.trans (subset_insert _ _), fun x hx y hy => ?_⟩
      rcases mem_insert.mp hx with h1 | h1 <;> rcases mem_insert.mp hy with h2 | h2
      · rw [h1, h2]; exact H.irrefl
      · rw [h1]; exact h y h2
      · rw [h2]; exact fun e => h x h1 e.symm
      · exact ind x h1 y h2
    have := big _ this
    rw [card_insert_of_notMem hw] at this
    lia
  have MJ : MaxIndep H J := ⟨Jind, Jdom⟩
  have vJ : some v ∈ J := J0J (mem_insert_self _ _)
  have XJ : X ⊆ J := (subset_insert _ _).trans J0J
  have J5 : 5 ≤ J.card := by
    have := card_le_card J0J
    rw [card_insert_of_notMem vX] at this
    lia
  have noneJ : none ∉ J := fun h =>
    Jind none h _ vJ (cone_none (by simp))
  set R := conn H J with hRdef
  have Kc : ∀ i ∈ Kt, c i ∈ R := by
    intro i hi
    have hi' := (mem_filter.mp hi).2
    obtain ⟨d, hd, e⟩ := hi'
    have xX : c (i + 1) ∈ X := mem_image_of_mem _ hi
    have cJ : c i ∉ J := fun h => Jind _ h _ (XJ xX) (step i)
    refine mem_filter.mpr ⟨mem_univ _, cJ, ?_⟩
    have two : 2 ≤ (X.filter (H.Adj (c i))).card := by
      rcases Option.eq_none_or_eq_some (c i) with h0 | ⟨u, h0⟩
      · have : X.filter (H.Adj (c i)) = X := by
          refine filter_true_of_mem fun x hx => h0 ▸ cone_none fun e => ?_
          exact noneJ (e ▸ XJ hx)
        rw [this]; lia
      set bad := (X.erase (c (i + 1))).filter fun x => ¬H.Adj (c i) x with hbad
      have bad2 : bad.card ≤ 2 := by
        by_contra h
        obtain ⟨x, hx, y, hy, z, hz, xy, xz, yz⟩ := two_lt_card.mp (show 2 < bad.card by lia)
        have prop : ∀ w ∈ bad, w ∈ X ∧ w ≠ c (i + 1) ∧ ¬H.Adj (c i) w := by
          intro w hw
          obtain ⟨h1, h2⟩ := mem_filter.mp hw
          exact ⟨mem_of_mem_erase h1, ne_of_mem_erase h1, h2⟩
        obtain ⟨xX', xn, xa⟩ := prop x hx
        obtain ⟨yX', yn, ya⟩ := prop y hy
        obtain ⟨zX', zn, za⟩ := prop z hz
        have far : ∀ w ∈ X, w ≠ c (i + 1) → ¬H.Adj (c i) w →
            ∀ s ∈ [d, c i, c (i + 1)], s ≠ w ∧ ¬H.Adj s w := by
          intro w hw wn wa s hs
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl
          · exact ⟨fun e => DC _ hd (e ▸ XC w hw), fun e => Xnc w hw _ hd e.symm⟩
          · exact ⟨fun h => cJ (h ▸ XJ hw), wa⟩
          · exact ⟨wn.symm, Xind _ xX w hw⟩
        have dne : d ≠ c (i + 1) := fun h => DC _ hd (h ▸ cC _)
        have dc : d ≠ c i := e.ne'
        refine FH d (c i) (c (i + 1)) x y z ?_ e.symm (step i)
          (fun h => Xnc _ xX _ hd h.symm) (Xind x xX' y yX') (Xind x xX' z zX')
          (Xind y yX' z zX') ?_
        · change ([d, c i, c (i + 1)] ++ [x, y, z]).Nodup
          rw [List.nodup_append]
          refine ⟨by simp [dc, dne, (step i).ne], by simp [xy, xz, yz], fun s hs t ht => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl
          exacts [(far t xX' xn xa s hs).1, (far t yX' yn ya s hs).1, (far t zX' zn za s hs).1]
        · intro s hs t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl
          exacts [(far t xX' xn xa s hs).2, (far t yX' yn ya s hs).2, (far t zX' zn za s hs).2]
      have split := card_filter_add_card_filter_not (s := X.erase (c (i + 1)))
        (fun x => H.Adj (c i) x)
      rw [← hbad, card_erase_of_mem xX] at split
      have sub : insert (c (i + 1)) ((X.erase (c (i + 1))).filter (H.Adj (c i))) ⊆
          X.filter (H.Adj (c i)) := by
        intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · exact mem_filter.mpr ⟨xX, step i⟩
        · obtain ⟨h1, h2⟩ := mem_filter.mp hw
          exact mem_filter.mpr ⟨mem_of_mem_erase h1, h2⟩
      have := card_le_card sub
      rw [card_insert_of_notMem (fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl)] at this
      lia
    exact two.trans (card_le_card (filter_subset_filter _ XJ))
  -- every other connector on the cycle sees all successors but one
  have most : ∀ w ∈ R, (∀ d ∈ D, ¬H.Adj w d) → X.card ≤ (X.filter (H.Adj w)).card + 1 := by
    intro w hw hwd
    have h1 := card_filter_add_card_filter_not (s := J) (fun i => H.Adj w i)
    have h2 := le_card_adj FH MJ J5 hw
    have h3 := card_filter_add_card_filter_not (s := X) (fun i => H.Adj w i)
    have h4 : (X.filter fun i => ¬H.Adj w i).card + 1 ≤ (J.filter fun i => ¬H.Adj w i).card := by
      have : insert (some v) (X.filter fun i => ¬H.Adj w i) ⊆ J.filter fun i => ¬H.Adj w i := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_filter.mpr ⟨vJ, hwd _ vD⟩
        · obtain ⟨a, b⟩ := mem_filter.mp hz
          exact mem_filter.mpr ⟨XJ a, b⟩
      have := card_le_card this
      rwa [card_insert_of_notMem (fun h => vX (mem_filter.mp h).1)] at this
    lia
  -- every connector lies on the cycle
  have RC : ∀ w ∈ R, w ∈ C := by
    intro w hw
    by_contra wC
    have wJ : w ∉ J := (mem_filter.mp hw).2.1
    have h2 := le_card_adj FH MJ J5 hw
    have two : 1 < (X.filter (H.Adj w)).card := by
      have h1 := card_filter_add_card_filter_not (s := J) (fun i => H.Adj w i)
      have h3 := card_filter_add_card_filter_not (s := X) (fun i => H.Adj w i)
      have h4 := card_le_card (filter_subset_filter (fun i => ¬H.Adj w i) XJ)
      lia
    have wD : w ∉ D := by
      intro h
      obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (X.filter (H.Adj w)).card by lia)
      obtain ⟨x1, x2⟩ := mem_filter.mp hx
      exact Xnc x x1 w h x2.symm
    obtain ⟨x, hx, y, hy, xy⟩ := one_lt_card.mp two
    obtain ⟨x1, x2⟩ := mem_filter.mp hx
    obtain ⟨y1, y2⟩ := mem_filter.mp hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp x1
    obtain ⟨j, hj, rfl⟩ := mem_image.mp y1
    have key : ∀ i ∈ Kt, ∀ j ∈ Kt, i < j → H.Adj w (c (i + 1)) → H.Adj w (c (j + 1)) → False := by
      intro i hi j hj h a b
      obtain ⟨m, m0, mn, rfl⟩ := Ktm i hi j hj h
      exact F2 i m m0 mn (mem_filter.mp hi).2 (mem_filter.mp hj).2 [w] w w (Seg.single _) a.symm
        b (List.nodup_singleton _) (by simpa using ⟨wC, wD⟩)
    rcases lt_trichotomy i j with h | rfl | h
    exacts [key i hi j hj h x2 y2, xy rfl, key j hj i hi h y2 x2]
  have Rn : ∀ x ∈ X, x ∉ R := fun x hx h => (mem_filter.mp h).2.1 (XJ hx)
  -- consecutive vertices have at most one common successor neighbor
  have F8 : ∀ j, ∀ x1 ∈ X, ∀ x2 ∈ X, x1 ≠ x2 → H.Adj (c j) x1 → H.Adj (c j) x2 →
      H.Adj (c (j + 1)) x1 → H.Adj (c (j + 1)) x2 → False := by
    intro j x1 h1 x2 h2 ne a1 a2 b1 b2
    have cj : c (j + 1 + n - 1) = c j := by
      rw [show j + 1 + n - 1 = j + n by lia, cper]
    have key : ∀ x ∈ X, H.Adj (c j) x → H.Adj (c (j + 1)) x →
        ∃ p, p + 1 < n ∧ contact (j + 1 + p) ∧ c (j + 1 + p + 1) = x := by
      intro x hx a b
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨p, pn, hp⟩ := shift (j + 1) i
      have h0 := hp 0
      simp only [Nat.add_zero] at h0
      refine ⟨p, ?_, cont_congr i _ h0.symm (mem_filter.mp hi).2, hp 1⟩
      refine lt_of_le_of_ne pn fun e => a.ne ?_
      rw [← hp 1, show j + 1 + p + 1 = j + 1 + n by lia, cper]
      exact (by
        have : c (j + 1) = c (j + 1) := rfl
        exact absurd (hp 1) (fun h => by
          rw [show j + 1 + p + 1 = j + 1 + n by lia, cper] at h
          exact b.ne h))
    obtain ⟨p1, l1, k1, e1⟩ := key x1 h1 a1 b1
    obtain ⟨p2, l2, k2, e2⟩ := key x2 h2 a2 b2
    have pne : p1 ≠ p2 := fun e => ne (by rw [← e1, ← e2, e])
    rcases lt_or_gt_of_ne pne with h | h
    · exact F5 (j + 1) p1 p2 h l2 k1 k2 (by rw [cj, e1]; exact a1) (e2 ▸ b2)
    · exact F5 (j + 1) p2 p1 h l1 k2 k1 (by rw [cj, e2]; exact a2) (e1 ▸ b1)
  have common : ∀ a b : Option V, X.card ≤ (X.filter (H.Adj a)).card + 1 →
      X.card ≤ (X.filter (H.Adj b)).card + 1 →
      ∃ x1 ∈ X, ∃ x2 ∈ X, x1 ≠ x2 ∧ H.Adj a x1 ∧ H.Adj a x2 ∧ H.Adj b x1 ∧ H.Adj b x2 := by
    intro a b ha hb
    have : 1 < (X.filter (H.Adj a) ∩ X.filter (H.Adj b)).card := by
      have h1 := card_union_add_card_inter (X.filter (H.Adj a)) (X.filter (H.Adj b))
      have h2 := card_le_card (union_subset (filter_subset (H.Adj a) X)
        (filter_subset (H.Adj b) X))
      lia
    obtain ⟨x1, m1, x2, m2, ne⟩ := one_lt_card.mp this
    obtain ⟨a1, b1⟩ := mem_inter.mp m1
    obtain ⟨a2, b2⟩ := mem_inter.mp m2
    exact ⟨x1, (mem_filter.mp a1).1, x2, (mem_filter.mp a2).1, ne, (mem_filter.mp a1).2,
      (mem_filter.mp a2).2, (mem_filter.mp b1).2, (mem_filter.mp b2).2⟩
  have noncontact : ∀ i, ¬contact i → ∀ d ∈ D, ¬H.Adj (c i) d := fun i h d hd e =>
    h ⟨d, hd, e⟩
  -- predecessors of contacts are not contacts
  have Pnc : ∀ i, contact i → ¬contact (i + n - 1) := by
    intro i hi h
    exact F1 _ h (by
      refine cont_congr i _ ?_ hi
      rw [pred_next])
  have Pdist : ∀ i ∈ Kt, ∀ j ∈ Kt, i ≠ j → c (i + n - 1) ≠ c (j + n - 1) ∧
      ¬H.Adj (c (i + n - 1)) (c (j + n - 1)) := by
    have key : ∀ i ∈ Kt, ∀ j ∈ Kt, i < j → c (i + n - 1) ≠ c (j + n - 1) ∧
        ¬H.Adj (c (i + n - 1)) (c (j + n - 1)) := by
      intro i hi j hj h
      obtain ⟨m, m0, mn, rfl⟩ := Ktm i hi j hj h
      refine ⟨fun e => ?_, F4 i m m0 mn (mem_filter.mp hi).2 (mem_filter.mp hj).2⟩
      have := congrArg (fun x => x) e
      have e1 : c (i + n - 1 + m) = c (i + n - 1) := by
        rw [show i + n - 1 + m = i + m + n - 1 by lia]
        exact e.symm
      exact modne _ m m0 mn e1
    intro i hi j hj ne
    rcases lt_or_gt_of_ne ne with h | h
    · exact key i hi j hj h
    · obtain ⟨a, b⟩ := key j hj i hi h
      exact ⟨a.symm, fun e => b e.symm⟩
  have Jbr : ∀ w, w ∉ R → ∃ t ∈ J, w ∈ branch H J t := fun w hw => exists_branch MJ hw
  have Jc : ∀ t ∈ J, ∀ x ∈ branch H J t, ∀ y ∈ branch H J t, x ≠ y → H.Adj x y :=
    fun t ht x hx y hy ne => branch_clique FH MJ J5 ht hx hy ne
  have notv : ∀ i, ¬contact i → ∀ t ∈ J, c i ∈ branch H J t → t ≠ some v := by
    intro i hi t ht h e
    subst e
    refine hi ⟨some v, vD, ?_⟩
    exact Jc _ vJ _ h _ (self_mem_branch vJ) fun e => hv (e ▸ cC i)
  -- no predecessor of a contact is a connector
  have F9 : ∀ i ∈ Kt, c (i + n - 1) ∉ R := by
    intro i hi yR
    have hic := (mem_filter.mp hi).2
    have ync := Pnc i hic
    have ysee := most _ yR (noncontact _ ync)
    have xu : ∀ x ∈ X, H.Adj none x := fun x hx => cone_none fun e => noneJ (e ▸ XJ hx)
    by_cases hu : c i = none
    · have uu : X.card ≤ (X.filter (H.Adj (c i))).card + 1 := by
        rw [filter_true_of_mem fun x hx => hu ▸ xu x hx]; lia
      obtain ⟨x1, m1, x2, m2, ne, a1, a2, b1, b2⟩ := common _ _ ysee uu
      exact F8 (i + n - 1) x1 m1 x2 m2 ne a1 a2 (by rwa [pred_next]) (by rwa [pred_next])
    have iiu : i ≠ iu := fun e => hu (e ▸ iue)
    have upred : c (iu + n - 1) ∉ R := by
      intro h
      have usee := most _ h (noncontact _ (Pnc iu (mem_filter.mp iuK).2))
      have uu : X.card ≤ (X.filter (H.Adj (c iu))).card + 1 := by
        rw [filter_true_of_mem fun x hx => iue ▸ xu x hx]; lia
      obtain ⟨x1, m1, x2, m2, ne, a1, a2, b1, b2⟩ := common _ _ usee uu
      exact F8 (iu + n - 1) x1 m1 x2 m2 ne a1 a2 (by rwa [pred_next]) (by rwa [pred_next])
    -- the connector predecessor misses the branch of the successor
    have miss : ∀ k ∈ Kt, c (k + n - 1) ∈ R → ¬H.Adj (c (k + n - 1)) (c (k + 1)) := by
      intro k hk kR e
      have hkc := (mem_filter.mp hk).2
      have cR := Kc k hk
      have xk : c (k + 1) ∈ X := mem_image_of_mem _ hk
      -- the contact sees another successor
      obtain ⟨x, hx, xne⟩ : ∃ x ∈ X.filter (H.Adj (c k)), x ≠ c (k + 1) := by
        refine exists_mem_ne ?_ _
        rcases Option.eq_none_or_eq_some (c k) with h0 | ⟨u, h0⟩
        · rw [filter_true_of_mem fun x hx => h0 ▸ xu x hx]; lia
        have h2 := le_card_adj FH MJ J5 cR
        have : 1 < (X.filter (H.Adj (c k))).card := by
          have h1 := card_filter_add_card_filter_not (s := J) (fun i => H.Adj (c k) i)
          have h3 := card_filter_add_card_filter_not (s := X) (fun i => H.Adj (c k) i)
          have h4 := card_le_card (filter_subset_filter (fun i => ¬H.Adj (c k) i) XJ)
          lia
        exact this
      obtain ⟨xX', xa⟩ := mem_filter.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp xX'
      obtain ⟨q, qn', hq⟩ := shift k j
      have h0 := hq 0
      have h1 := hq 1
      simp only [Nat.add_zero] at h0 h1
      have q0 : 0 < q := by
        rcases Nat.eq_zero_or_pos q with h | h
        · exact absurd (h ▸ h1).symm xne
        · exact h
      have qn2 : q + 1 < n := by
        refine lt_of_le_of_ne qn' fun h => Rn _ xX' ?_
        rw [← h1, show k + q + 1 = k + n by lia, cper]
        exact cR
      exact F5 k 0 q q0 qn2 (by simpa using hkc)
        (cont_congr j _ h0.symm (mem_filter.mp hj).2) (by simpa using e) (h1 ▸ xa)
    have others : ∀ k ∈ Kt, c (k + n - 1) ∈ R → ∀ j ∈ Kt, j ≠ k → c (j + n - 1) ∉ R →
        c (j + n - 1) ∈ branch H J (c (k + 1)) := by
      intro k hk kR j hj jk jR
      obtain ⟨t, ht, htb⟩ := Jbr _ jR
      have jnc := Pnc j (mem_filter.mp hj).2
      have tv := notv _ jnc t ht htb
      have xk : c (k + 1) ∈ J := XJ (mem_image_of_mem _ hk)
      by_cases e : t = c (k + 1)
      · exact e ▸ htb
      exfalso
      have nadj := (Pdist k hk j hj jk.symm).2
      have knc := Pnc k (mem_filter.mp hk).2
      refine not_three_exceptions FH MJ J5 kR {some v, c (k + 1), t} ?_ ?_ ?_
      · intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        exacts [vJ, xk, ht]
      · have vk : some v ≠ c (k + 1) := fun h => vX (h ▸ mem_image_of_mem _ hk)
        rw [card_insert_of_notMem (by simp [vk, Ne.symm tv]),
          card_insert_of_notMem (by simpa using Ne.symm e), card_singleton]
        lia
      · intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact ⟨_, self_mem_branch vJ, noncontact _ knc _ vD⟩
        · exact ⟨_, self_mem_branch xk, miss k hk kR⟩
        · exact ⟨_, htb, nadj⟩
    set j0 := iu with hj0
    have z0 := others i hi yR iu iuK iiu.symm upred
    -- a third and a second connector predecessor
    obtain ⟨k, hk, ki, kiu⟩ : ∃ k ∈ Kt, k ≠ i ∧ k ≠ iu := by
      have h1 := pred_card_le_card_erase (s := Kt) (a := i)
      have h2 := pred_card_le_card_erase (s := Kt.erase i) (a := iu)
      obtain ⟨k, hk⟩ : ((Kt.erase i).erase iu).Nonempty := card_pos.mp (by lia)
      obtain ⟨a, hk⟩ := mem_erase.mp hk
      obtain ⟨b, hk⟩ := mem_erase.mp hk
      exact ⟨k, hk, b, a⟩
    have kR : c (k + n - 1) ∈ R := by
      by_contra h
      have zk := others i hi yR k hk ki h
      have ne := Pdist k hk iu iuK kiu
      exact ne.2 (Jc _ (XJ (mem_image_of_mem _ hi)) _ zk _ z0 ne.1)
    have z0' := others k hk kR iu iuK kiu.symm upred
    have xne : c (i + 1) ≠ c (k + 1) := fun h => ki (KtI i hi k hk h).symm
    exact (branch_anticomplete FH MJ J5 (XJ (mem_image_of_mem _ hi)) (XJ (mem_image_of_mem _ hk))
      xne z0 z0').1 rfl
  have Snc : ∀ i ∈ Kt, c (i + 1) ∉ R := fun i hi => Rn _ (mem_image_of_mem _ hi)
  -- no two consecutive connectors
  have F10 : ∀ j, c j ∈ R → c (j + 1) ∉ R := by
    intro j h1 h2
    by_cases a : contact j
    · obtain ⟨t, ht, -, e⟩ := KtD j a
      exact Snc t ht (e ▸ h2)
    by_cases b : contact (j + 1)
    · obtain ⟨t, ht, e, -⟩ := KtD (j + 1) b
      refine F9 t ht ?_
      have : c (t + n - 1) = c j := by
        rw [cinj]
        have e' : t % n = (j + 1) % n := (cinj _ _).mp e
        have : (t + n - 1) % n = (j + n) % n := by
          have h3 : t + n - 1 ≡ j + 1 + n - 1 [MOD n] := by
            have := Nat.ModEq.add_right (n - 1) e'
            rwa [← Nat.add_sub_assoc (by lia), ← Nat.add_sub_assoc (by lia)] at this
          rw [show j + 1 + n - 1 = j + n by lia] at h3
          exact h3
        rwa [Nat.add_mod_right] at this
      rw [this]; exact h1
    obtain ⟨x1, m1, x2, m2, ne, a1, a2, b1, b2⟩ := common _ _
      (most _ h1 (noncontact _ a)) (most _ h2 (noncontact _ b))
    exact F8 j x1 m1 x2 m2 ne a1 a2 b1 b2
  -- no branch precedes two connectors
  have F11 : ∀ j m, 0 < m → m < n → c j ∉ R → c (j + m) ∉ R → H.Adj (c j) (c (j + m)) →
      c (j + 1) ∈ R → c (j + m + 1) ∈ R → False := by
    have predeq : ∀ a i, c (a + 1) = c i → c a = c (i + n - 1) := by
      intro a i e
      rw [cinj] at e ⊢
      have h1 : a + 1 + (n - 1) ≡ i + (n - 1) [MOD n] := Nat.ModEq.add_right (n - 1) e
      rw [show a + 1 + (n - 1) = a + n by lia, show i + (n - 1) = i + n - 1 by lia] at h1
      have h2 : (a + n) % n = (i + n - 1) % n := h1
      rwa [Nat.add_mod_right] at h2
    have win : ∀ j s s', 0 < s → s ≤ n → 0 < s' → s' ≤ n → c (j + s) = c (j + s') → s = s' := by
      intro j s s' h1 h2 h3 h4 e
      rcases lt_trichotomy s s' with h | h | h
      · exact absurd (show c (j + s + (s' - s)) = c (j + s) by
          rw [show j + s + (s' - s) = j + s' by lia]; exact e.symm)
          (modne _ _ (by lia) (by lia))
      · exact h
      · exact absurd (show c (j + s' + (s - s')) = c (j + s') by
          rw [show j + s' + (s - s') = j + s by lia]; exact e) (modne _ _ (by lia) (by lia))
    -- facts shared by all cases
    have base : ∀ j m, 0 < m → m < n → c j ∉ R → c (j + m) ∉ R → H.Adj (c j) (c (j + m)) →
        c (j + 1) ∈ R → c (j + m + 1) ∈ R → 2 ≤ m ∧ m + 2 ≤ n := by
      intro j m m0 mn v w _ c' d'
      constructor
      · rcases eq_or_lt_of_le (show 1 ≤ m from m0) with h | h
        · exact absurd (h ▸ c') w
        · exact h
      · by_contra h
        have : j + m + 1 = j + n := by lia
        rw [this, cper] at d'
        exact v d'
    have noncont : ∀ j, c j ∉ R → ¬contact j := by
      intro j h a
      obtain ⟨k, hk, e, -⟩ := KtD j a
      exact h (e ▸ Kc k hk)
    have vpos : ∀ j, c (j + 1 + (n - 1)) = c j := by
      intro j
      rw [show j + 1 + (n - 1) = j + n by lia, cper]
    have sides : ∀ j m, 0 < m → m < n →
        Seg H (arc c (j + 1) m) (c (j + 1)) (c (j + m)) ∧
        Seg H (arc c (j + m + 1) (n - m)) (c (j + m + 1)) (c j) := by
      intro j m m0 mn
      constructor
      · have := sarc (j + 1) m m0
        rwa [show j + 1 + m - 1 = j + m by lia] at this
      · have := sarc (j + m + 1) (n - m) (by lia)
        rwa [show j + m + 1 + (n - m) - 1 = j + n by lia, cper] at this
    have total : ∀ j m, m < n → (arc c (j + 1) m ++ (arc c (j + m + 1) (n - m)).reverse).Perm
        (arc c (j + 1) n) := by
      intro j m mn
      rw [full (j + 1) m mn, show j + 1 + m = j + m + 1 by lia]
      exact (List.reverse_perm _).append_left _
    have one : ∀ j m, 0 < m → m < n → c j ∉ R → c (j + m) ∉ R → H.Adj (c j) (c (j + m)) →
        c (j + 1) ∈ R → c (j + m + 1) ∈ R → contact (j + 1) → ¬contact (j + m + 1) → False := by
      intro j m m0 mn vR wR vw c'R d'R ca cb
      obtain ⟨m2, mn2⟩ := base j m m0 mn vR wR vw c'R d'R
      obtain ⟨sA, sB⟩ := sides j m m0 mn
      set others := Kt.filter fun i => c i ≠ c (j + 1) with hoth
      have oc : 3 ≤ others.card := by
        have h1 := card_filter_add_card_filter_not (s := Kt) (fun i => c i ≠ c (j + 1))
        have h2 : (Kt.filter fun i => ¬c i ≠ c (j + 1)).card ≤ 1 := by
          refine card_le_one.mpr fun a ha b hb => ?_
          obtain ⟨a1, a2⟩ := mem_filter.mp ha
          obtain ⟨b1, b2⟩ := mem_filter.mp hb
          have a3 := mem_range.mp (mem_filter.mp a1).1
          have b3 := mem_range.mp (mem_filter.mp b1).1
          rw [not_not] at a2 b2
          have := (cinj _ _).mp (a2.trans b2.symm)
          rwa [Nat.mod_eq_of_lt a3, Nat.mod_eq_of_lt b3] at this
        lia
      have pos' : ∀ i, ∃ t, i ∈ others → t < n ∧ 0 < t ∧ c (j + 1 + t) = c i ∧
          c (j + 1 + t + 1) = c (i + 1) ∧ t ≠ m ∧ t ≠ n - 1 := by
        intro i
        by_cases hi : i ∈ others
        swap
        · exact ⟨0, fun h => absurd h hi⟩
        obtain ⟨iK, ine⟩ := mem_filter.mp hi
        obtain ⟨t, tn, h⟩ := shift (j + 1) i
        have h0 := h 0
        simp only [Nat.add_zero] at h0
        have ci := (mem_filter.mp iK).2
        refine ⟨t, fun _ => ⟨tn, Nat.pos_of_ne_zero fun e => ine ?_, h0, h 1, fun e => cb ?_,
          fun e => noncont j vR ?_⟩⟩
        · rw [← h0, e, Nat.add_zero]
        · refine cont_congr i _ ?_ ci
          rw [← h0, e, show j + 1 + m = j + m + 1 by lia]
        · refine cont_congr i _ ?_ ci
          rw [← h0, e, vpos]
      choose t ht using pos'
      set z := fun i => if t i < m then c (i + n - 1) else c (i + 1) with hz
      have zpos : ∀ i ∈ others, t i < m → z i = c (j + t i) := by
        intro i hi h
        obtain ⟨-, -, e, -⟩ := ht i hi
        simp only [hz, ite_eq_left h]
        exact (predeq (j + t i) i (by rwa [show j + t i + 1 = j + 1 + t i by lia])).symm
      have zpos' : ∀ i ∈ others, ¬t i < m → z i = c (j + (t i + 2)) := by
        intro i hi h
        obtain ⟨-, -, -, e, -⟩ := ht i hi
        simp only [hz, ite_eq_right h]
        rw [← e, show j + 1 + t i + 1 = j + (t i + 2) by lia]
      have zK : ∀ i ∈ others, i ∈ Kt := fun i hi => (mem_filter.mp hi).1
      have zR : ∀ i ∈ others, z i ∉ R := by
        intro i hi
        simp only [hz]
        split
        exacts [F9 i (zK i hi), Snc i (zK i hi)]
      have znc : ∀ i ∈ others, ¬contact (if t i < m then i + n - 1 else i + 1) := by
        intro i hi
        have ci := (mem_filter.mp (zK i hi)).2
        split
        exacts [Pnc i ci, F1 i ci]
      have zc : ∀ i, z i = c (if t i < m then i + n - 1 else i + 1) := by
        intro i
        simp only [hz]
        split <;> rfl
      have tinj : ∀ a ∈ others, ∀ b ∈ others, t a = t b → a = b := by
        intro a ha b hb e
        have h1 := (ht a ha).2.2.1
        have h2 := (ht b hb).2.2.1
        rw [e, h2] at h1
        have a3 := mem_range.mp (mem_filter.mp (zK a ha)).1
        have b3 := mem_range.mp (mem_filter.mp (zK b hb)).1
        have := (cinj _ _).mp h1
        rw [Nat.mod_eq_of_lt b3, Nat.mod_eq_of_lt a3] at this
        exact this.symm
      have zinj : Set.InjOn z others := by
        intro a ha b hb e
        have ha' : a ∈ others := ha
        have hb' : b ∈ others := hb
        obtain ⟨an, a0, -, -, am, a1⟩ := ht a ha'
        obtain ⟨bn, b0, -, -, bm, b1⟩ := ht b hb'
        refine tinj a ha' b hb' ?_
        by_cases h1 : t a < m <;> by_cases h2 : t b < m
        · rw [zpos a ha' h1, zpos b hb' h2] at e
          exact win j _ _ a0 (by lia) b0 (by lia) e
        · rw [zpos a ha' h1, zpos' b hb' h2] at e
          have := win j _ _ a0 (by lia) (by lia) (by lia) e
          lia
        · rw [zpos' a ha' h1, zpos b hb' h2] at e
          have := win j _ _ (by lia) (by lia) b0 (by lia) e
          lia
        · rw [zpos' a ha' h1, zpos' b hb' h2] at e
          have := win j _ _ (by lia) (by lia) (by lia) (by lia) e
          lia
      set Z := others.image z with hZ
      have Zc : 3 ≤ Z.card := by rwa [card_image_of_injOn zinj]
      set Y := Kt.image fun i => c (i + n - 1) with hY
      have Yind : ∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → ¬H.Adj a b := by
        intro a ha b hb ne
        obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hb
        exact (Pdist i hi k hk fun e => ne (e ▸ rfl)).2
      have ZXY : Z ⊆ X ∪ Y := by
        intro a ha
        obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
        simp only [hz]
        split
        exacts [mem_union_right _ (mem_image_of_mem _ (zK i hi)),
          mem_union_left _ (mem_image_of_mem _ (zK i hi))]
      have Zfacts : ∀ a ∈ Z, ∃ t0 ∈ J, t0 ≠ some v ∧ a ∈ branch H J t0 := by
        intro a ha
        obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
        obtain ⟨t0, h0, hb⟩ := Jbr _ (zR i hi)
        rw [zc] at hb
        exact ⟨t0, h0, notv _ (znc i hi) t0 h0 hb, by rw [zc]; exact hb⟩
      have few : ∀ t0 ∈ J, (Z.filter fun a => a ∈ branch H J t0).card ≤ 2 := by
        intro t0 h0
        have single : ∀ U : Finset (Option V), (∀ a ∈ U, ∀ b ∈ U, a ≠ b → ¬H.Adj a b) →
            (U.filter fun a => a ∈ branch H J t0).card ≤ 1 := by
          intro U hU
          refine card_le_one.mpr fun a ha b hb => by_contra fun ne => ?_
          obtain ⟨a1, a2⟩ := mem_filter.mp ha
          obtain ⟨b1, b2⟩ := mem_filter.mp hb
          exact hU a a1 b b1 ne (Jc _ h0 a a2 b b2 ne)
        have sub : (Z.filter fun a => a ∈ branch H J t0) ⊆
            (X.filter fun a => a ∈ branch H J t0) ∪ (Y.filter fun a => a ∈ branch H J t0) := by
          rw [← filter_union]
          exact filter_subset_filter _ ZXY
        exact (card_le_card sub).trans ((card_union_le _ _).trans (add_le_add
          (single X fun a ha b hb _ => Xind a ha b hb) (single Y Yind)))
      obtain ⟨z1, hz1⟩ : Z.Nonempty := card_pos.mp (by lia)
      obtain ⟨t1, t1J, t1v, z1b⟩ := Zfacts z1 hz1
      obtain ⟨z2, hz2, z2b⟩ : ∃ z2 ∈ Z, z2 ∉ branch H J t1 := by
        by_contra h
        push Not at h
        have := few t1 t1J
        rw [filter_true_of_mem h] at this
        lia
      obtain ⟨t2, t2J, t2v, z2b'⟩ := Zfacts z2 hz2
      have t12 : t1 ≠ t2 := fun e => z2b (e ▸ z2b')
      -- the second connector is complete to one of the two branches
      obtain ⟨i, hi, adj⟩ : ∃ i ∈ others, H.Adj (c (j + m + 1)) (z i) := by
        have : H.Adj (c (j + m + 1)) z1 ∨ H.Adj (c (j + m + 1)) z2 := by
          by_contra h
          rw [not_or] at h
          refine not_three_exceptions FH MJ J5 d'R {some v, t1, t2} ?_ ?_ ?_
          · intro a ha
            simp only [mem_insert, mem_singleton] at ha
            rcases ha with rfl | rfl | rfl
            exacts [vJ, t1J, t2J]
          · rw [card_insert_of_notMem (by simp [Ne.symm t1v, Ne.symm t2v]),
              card_insert_of_notMem (by simpa using t12), card_singleton]
            lia
          · intro a ha
            simp only [mem_insert, mem_singleton] at ha
            rcases ha with rfl | rfl | rfl
            exacts [⟨_, self_mem_branch vJ, noncontact _ cb _ vD⟩, ⟨z1, z1b, h.1⟩, ⟨z2, z2b', h.2⟩]
        rcases this with h | h
        · obtain ⟨i, hi, e⟩ := mem_image.mp hz1
          exact ⟨i, hi, e ▸ h⟩
        · obtain ⟨i, hi, e⟩ := mem_image.mp hz2
          exact ⟨i, hi, e ▸ h⟩
      obtain ⟨tn, t0, ei, ei1, tm, tn1⟩ := ht i hi
      -- cut the path just before the contact
      obtain ⟨L, Rr, split, sL, sR⟩ : ∃ L Rr, arc c (j + 1) m ++
          (arc c (j + m + 1) (n - m)).reverse = L ++ Rr ∧ Seg H L (c (j + 1)) (z i) ∧
          Seg H Rr (c i) (c (j + m + 1)) := by
        by_cases h : t i < m
        · have s1 : Seg H (arc c (j + 1) (t i)) (c (j + 1)) (z i) := by
            have := sarc (j + 1) (t i) t0
            rwa [show j + 1 + t i - 1 = j + t i by lia, ← zpos i hi h] at this
          have s2 : Seg H (arc c (j + 1 + t i) (m - t i)) (c i) (c (j + m)) := by
            have := sarc (j + 1 + t i) (m - t i) (by lia)
            rwa [show j + 1 + t i + (m - t i) - 1 = j + m by lia, ei] at this
          refine ⟨_, arc c (j + 1 + t i) (m - t i) ++ (arc c (j + m + 1) (n - m)).reverse, ?_, s1,
            s2.append vw.symm sB.reverse⟩
          rw [← List.append_assoc, ← arc_add, show t i + (m - t i) = m by lia]
        · have s1 : Seg H (arc c (j + t i + 2) (n - t i - 1)) (z i) (c j) := by
            have := sarc (j + t i + 2) (n - t i - 1) (by lia)
            rwa [show j + t i + 2 + (n - t i - 1) - 1 = j + n by lia, cper,
              show j + t i + 2 = j + (t i + 2) by lia, ← zpos' i hi h] at this
          have s2 : Seg H (arc c (j + m + 1) (t i - m + 1)) (c (j + m + 1)) (c i) := by
            have := sarc (j + m + 1) (t i - m + 1) (by lia)
            rwa [show j + m + 1 + (t i - m + 1) - 1 = j + 1 + t i by lia, ei] at this
          refine ⟨arc c (j + 1) m ++ (arc c (j + t i + 2) (n - t i - 1)).reverse, _, ?_,
            sA.append vw.symm s1.reverse, s2.reverse⟩
          rw [List.append_assoc, ← List.reverse_append,
            show j + t i + 2 = j + m + 1 + (t i - m + 1) by lia, ← arc_add,
            show t i - m + 1 + (n - t i - 1) = n - m by lia]
      obtain ⟨Q, d, d2, hs, e1, e2, qn, qD, qne⟩ := link (j + 1) i ca (mem_filter.mp (zK i hi)).2
      have s := (sL.reverse.append e1 hs).append e2 sR
      refine longer _ Q _ _ (j + 1) s adj ?_ qn (fun q hq => DC q (qD q hq)) qne
      have perm := (split ▸ total j m mn)
      refine List.Perm.trans ?_ (perm.append_right Q)
      rw [List.perm_iff_count]
      intro x
      simp only [List.count_append, List.count_reverse]
      lia
    have two : ∀ j m, 0 < m → m < n → c j ∉ R → c (j + m) ∉ R → H.Adj (c j) (c (j + m)) →
        c (j + 1) ∈ R → c (j + m + 1) ∈ R → ¬contact (j + 1) → ¬contact (j + m + 1) → False := by
      intro j m m0 mn vR wR vw c'R d'R ca cb
      obtain ⟨m2, mn2⟩ := base j m m0 mn vR wR vw c'R d'R
      obtain ⟨sA, sB⟩ := sides j m m0 mn
      obtain ⟨x1, x1X, x2, x2X, x12, a1, a2, b1, b2⟩ := common _ _
        (most _ c'R (noncontact _ ca)) (most _ d'R (noncontact _ cb))
      set P := arc c (j + 1) m ++ (arc c (j + m + 1) (n - m)).reverse with hP'
      -- cut the path at the edge from a contact to its successor
      have cutat : ∀ x ∈ X, ∃ i L Rr p q, contact i ∧ c (i + 1) = x ∧ P = L ++ Rr ∧
          Seg H L (c (j + 1)) p ∧ Seg H Rr q (c (j + m + 1)) ∧
          (p = c i ∧ q = x ∧ L.length < m ∨ p = x ∧ q = c i ∧ m < L.length) := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
        have ci := (mem_filter.mp hi).2
        obtain ⟨t, tn, h⟩ := shift (j + 1) i
        have h0 := h 0
        have h1 := h 1
        simp only [Nat.add_zero] at h0
        have tn1 : t ≠ n - 1 := fun e => noncont j vR (cont_congr i _ (by rw [← h0, e, vpos]) ci)
        have tm1 : t ≠ m - 1 := fun e => noncont (j + m) wR (cont_congr i _ (by
          rw [← h0, e, show j + 1 + (m - 1) = j + m by lia]) ci)
        by_cases ht : t < m
        · have s1 : Seg H (arc c (j + 1) (t + 1)) (c (j + 1)) (c i) := by
            have := sarc (j + 1) (t + 1) (by lia)
            rwa [show j + 1 + (t + 1) - 1 = j + 1 + t by lia, h0] at this
          have s2 : Seg H (arc c (j + 1 + (t + 1)) (m - (t + 1))) (c (i + 1)) (c (j + m)) := by
            have := sarc (j + 1 + (t + 1)) (m - (t + 1)) (by lia)
            rwa [show j + 1 + (t + 1) + (m - (t + 1)) - 1 = j + m by lia,
              show j + 1 + (t + 1) = j + 1 + t + 1 by lia, h1,
              ← show j + 1 + (t + 1) = j + 1 + t + 1 by lia] at this
          refine ⟨i, _, arc c (j + 1 + (t + 1)) (m - (t + 1)) ++
            (arc c (j + m + 1) (n - m)).reverse, _, _, ci, rfl, ?_, s1,
            s2.append vw.symm sB.reverse, Or.inl ⟨rfl, rfl, by simp [arc]; lia⟩⟩
          rw [← List.append_assoc, ← arc_add, show t + 1 + (m - (t + 1)) = m by lia]
        · have s1 : Seg H (arc c (j + 1 + t + 1) (n - (t + 1))) (c (i + 1)) (c j) := by
            have := sarc (j + 1 + t + 1) (n - (t + 1)) (by lia)
            rwa [show j + 1 + t + 1 + (n - (t + 1)) - 1 = j + n by lia, cper, h1] at this
          have s2 : Seg H (arc c (j + m + 1) (t - m + 1)) (c (j + m + 1)) (c i) := by
            have := sarc (j + m + 1) (t - m + 1) (by lia)
            rwa [show j + m + 1 + (t - m + 1) - 1 = j + 1 + t by lia, h0] at this
          refine ⟨i, arc c (j + 1) m ++ (arc c (j + 1 + t + 1) (n - (t + 1))).reverse, _, _, _, ci,
            rfl, ?_, sA.append vw.symm s1.reverse, s2.reverse,
            Or.inr ⟨rfl, rfl, by simp [arc]; lia⟩⟩
          rw [List.append_assoc, ← List.reverse_append,
            show j + 1 + t + 1 = j + m + 1 + (t - m + 1) by lia, ← arc_add,
            show t - m + 1 + (n - (t + 1)) = n - m by lia]
      have go : ∀ y1 ∈ X, ∀ y2 ∈ X, y1 ≠ y2 → H.Adj (c (j + 1)) y1 → H.Adj (c (j + 1)) y2 →
          H.Adj (c (j + m + 1)) y1 → H.Adj (c (j + m + 1)) y2 →
          ∀ i1 L1 R1 p1 q1 i2 L2 R2 p2 q2, contact i1 → c (i1 + 1) = y1 → P = L1 ++ R1 →
          Seg H L1 (c (j + 1)) p1 → Seg H R1 q1 (c (j + m + 1)) →
          (p1 = c i1 ∧ q1 = y1 ∧ L1.length < m ∨ p1 = y1 ∧ q1 = c i1 ∧ m < L1.length) →
          contact i2 → c (i2 + 1) = y2 → P = L2 ++ R2 →
          Seg H L2 (c (j + 1)) p2 → Seg H R2 q2 (c (j + m + 1)) →
          (p2 = c i2 ∧ q2 = y2 ∧ L2.length < m ∨ p2 = y2 ∧ q2 = c i2 ∧ m < L2.length) →
          L1.length < L2.length → False := by
        intro y1 y1X y2 y2X ne a1 a2 b1 b2 i1 L1 R1 p1 q1 i2 L2 R2 p2 q2 ci1 e1 s1 sL1 sR1 o1
          ci2 e2 s2 sL2 sR2 o2 lt
        have pre : L1 <+: L2 := List.prefix_of_prefix_length_le ⟨R1, s1.symm⟩ ⟨R2, s2.symm⟩ lt.le
        obtain ⟨M, rfl⟩ := pre
        have R1e : R1 = M ++ R2 := by
          have := s1.symm.trans s2
          rw [List.append_assoc] at this
          exact List.append_cancel_left this
        have Mne : M ≠ [] := by
          rintro rfl
          simp at lt
        have sM : Seg H M q1 p2 := by
          refine ⟨?_, ?_, ?_⟩
          · exact (R1e ▸ sR1.chain : (M ++ R2).IsChain H.Adj).left_of_append
          · have := R1e ▸ sR1.head
            rwa [List.head?_append_of_ne_nil _ Mne] at this
          · have := sL2.last
            rwa [List.getLast?_append_of_ne_nil _ Mne] at this
        have permP : (L1 ++ M ++ R2).Perm (arc c (j + 1) n) := s2 ▸ total j m mn
        obtain ⟨Q, d, d2, hs, f1, f2, qn, qD, qne⟩ := link i1 i2 ci1 ci2
        have finish : ∀ l a b, Seg H l a b → H.Adj b a → l.Perm (L1 ++ M ++ R2 ++ Q) → False :=
          fun l a b hl e hp => longer l Q a b (j + 1) hl e (hp.trans (permP.append_right Q)) qn
            (fun q hq => DC q (qD q hq)) qne
        have perm : ∀ l : List (Option V), (∀ x, l.count x =
            L1.count x + M.count x + R2.count x + Q.count x) → l.Perm (L1 ++ M ++ R2 ++ Q) := by
          intro l h
          rw [List.perm_iff_count]
          intro x
          rw [h x]
          simp only [List.count_append]
        rcases o1 with ⟨rfl, rfl, l1⟩ | ⟨rfl, rfl, l1⟩ <;>
          rcases o2 with ⟨rfl, rfl, l2⟩ | ⟨rfl, rfl, l2⟩
        · have s := ((sL1.append f1 hs).append f2 sM.reverse).append b1.symm sR2.reverse
          refine finish _ _ _ s (by rw [← e2]; exact (e2 ▸ a2).symm) (perm _ fun x => ?_)
          simp only [List.count_append, List.count_reverse]
          lia
        · have s := ((sL1.append f1 hs).append f2 sR2).append b1 sM
          refine finish _ _ _ s a2.symm (perm _ fun x => ?_)
          simp only [List.count_append]
          lia
        · rw [List.length_append] at l2
          lia
        · have s := ((sL1.append b1.symm sR2.reverse).append f2.symm hs.reverse).append f1.symm sM
          refine finish _ _ _ s a2.symm (perm _ fun x => ?_)
          simp only [List.count_append, List.count_reverse]
          lia
      obtain ⟨i1, L1, R1, p1, q1, ci1, e1, s1, sL1, sR1, o1⟩ := cutat x1 x1X
      obtain ⟨i2, L2, R2, p2, q2, ci2, e2, s2, sL2, sR2, o2⟩ := cutat x2 x2X
      rcases lt_trichotomy L1.length L2.length with h | h | h
      · exact go x1 x1X x2 x2X x12 a1 a2 b1 b2 i1 L1 R1 p1 q1 i2 L2 R2 p2 q2 ci1 e1 s1 sL1 sR1 o1
          ci2 e2 s2 sL2 sR2 o2 h
      · have L12 : L1 = L2 := by
          have h1 : L1 <+: L2 :=
            List.prefix_of_prefix_length_le ⟨R1, s1.symm⟩ ⟨R2, s2.symm⟩ h.le
          exact h1.eq_of_length h
        have pe : p1 = p2 := by
          have := sL1.last
          rw [L12, sL2.last] at this
          exact (Option.some.inj this).symm
        rcases o1 with ⟨o1p, -, l1⟩ | ⟨o1p, -, l1⟩ <;>
          rcases o2 with ⟨o2p, -, l2⟩ | ⟨o2p, -, l2⟩
        · have : c i1 = c i2 := o1p.symm.trans (pe.trans o2p)
          refine x12 (e1.symm.trans (((cinj _ _).mpr ?_).trans e2))
          exact Nat.ModEq.add_right 1 ((cinj _ _).mp this)
        · lia
        · lia
        · exact x12 (o1p.symm.trans (pe.trans o2p))
      · exact go x2 x2X x1 x1X x12.symm a2 a1 b2 b1 i2 L2 R2 p2 q2 i1 L1 R1 p1 q1 ci2 e2 s2 sL2
          sR2 o2 ci1 e1 s1 sL1 sR1 o1 h
    intro j m m0 mn vR wR vw c'R d'R
    have back : c (j + m + (n - m)) = c j := by
      rw [show j + m + (n - m) = j + n by lia, cper]
    have back1 : c (j + m + (n - m) + 1) = c (j + 1) := by
      rw [show j + m + (n - m) + 1 = j + 1 + n by lia, cper]
    by_cases ca : contact (j + 1) <;> by_cases cb : contact (j + m + 1)
    · have h := F4 (j + 1) m m0 mn ca (by rwa [show j + 1 + m = j + m + 1 by lia])
      refine h ?_
      rw [show j + 1 + n - 1 = j + n by lia, cper,
        show j + 1 + m + n - 1 = j + m + n by lia, cper]
      exact vw
    · exact one j m m0 mn vR wR vw c'R d'R ca cb
    · exact one (j + m) (n - m) (by lia) (by lia) wR (back ▸ vR) (back.symm ▸ vw.symm) d'R
        (back1.symm ▸ c'R) cb (fun h => ca (cont_congr _ _ back1 h))
    · exact two j m m0 mn vR wR vw c'R d'R ca cb
  -- count the branches
  have pred_of : ∀ s ∈ R, ∃ j, c (j + 1) = s ∧ c j ∉ R := by
    intro s hs
    obtain ⟨i, -, e⟩ := Cc s (RC s hs)
    refine ⟨i + n - 1, by rw [pred_next, e], fun h => F10 _ h ?_⟩
    rw [pred_next, e]; exact hs
  have rep : ∀ s, ∃ t, s ∈ R → t ∈ J ∧ t ≠ some v ∧ ∃ j, c (j + 1) = s ∧ c j ∉ R ∧
      c j ∈ branch H J t := by
    intro s
    by_cases hs : s ∈ R
    swap
    · exact ⟨s, fun h => absurd h hs⟩
    obtain ⟨j, e, hj⟩ := pred_of s hs
    obtain ⟨t, ht, htb⟩ := Jbr _ hj
    refine ⟨t, fun _ => ⟨ht, ?_, j, e, hj, htb⟩⟩
    refine notv j (fun h => ?_) t ht htb
    obtain ⟨k, hk, ek, -⟩ := KtD j h
    exact hj (ek ▸ Kc k hk)
  choose r hr using rep
  have rinj : Set.InjOn r R := by
    intro s hs s' hs' e
    obtain ⟨ht, -, j, e1, j1, j2⟩ := hr s hs
    obtain ⟨-, -, k, e2, k1, k2⟩ := hr s' hs'
    rw [← e] at k2
    by_contra ne
    have jk : c j ≠ c k := fun h => ne (by
      rw [← e1, ← e2]
      have := (cinj _ _).mp h
      exact (cinj _ _).mpr (Nat.ModEq.add_right 1 this))
    obtain ⟨m, mn, hm⟩ := shift j k
    have h0 := hm 0
    have h1 := hm 1
    simp only [Nat.add_zero] at h0 h1
    have m0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h, Nat.add_zero] at h0
        exact absurd h0 jk
      · exact h
    refine F11 j m m0 mn j1 (h0 ▸ k1) (h0 ▸ Jc _ ht _ j2 _ k2 jk) (e1 ▸ hs) (h1 ▸ e2 ▸ hs')
  have count : R.card + 1 ≤ J.card := by
    have sub : insert (some v) (R.image r) ⊆ J := by
      intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · exact vJ
      obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
      exact (hr s hs).1
    have := card_le_card sub
    rwa [card_insert_of_notMem (fun h => by
      obtain ⟨s, hs, e⟩ := mem_image.mp h
      exact (hr s hs).2.1 e), card_image_of_injOn rinj] at this
  -- back in `G`
  set JG := univ.filter fun x : V => some x ∈ J with hJG
  have JGim : JG.image some = J := by
    ext a
    rcases a with - | x
    · simp [noneJ]
    · simp [hJG]
  have JGcard : JG.card = J.card := by
    rw [← JGim, card_image_of_injective _ (Option.some_injective _)]
  have MG : MaxIndep G JG := by
    refine ⟨fun x hx y hy e => Jind _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2 e,
      fun x hx => ?_⟩
    obtain ⟨i, hi, e⟩ := Jdom (some x) fun h => hx (mem_filter.mpr ⟨mem_univ _, h⟩)
    obtain ⟨y, rfl⟩ := Option.ne_none_iff_exists'.mp fun h => noneJ (h ▸ hi)
    exact ⟨y, mem_filter.mpr ⟨mem_univ _, hi⟩, e⟩
  have noneR : none ∈ R := iue ▸ Kc iu iuK
  have connG : (conn G JG).image some = R.erase none := by
    have filt : ∀ x : V, (J.filter (H.Adj (some x))).card = (JG.filter (G.Adj x)).card := by
      intro x
      rw [← card_image_of_injective (JG.filter (G.Adj x)) (Option.some_injective _)]
      congr 1
      rw [← JGim]
      ext a
      simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, h⟩
        exact ⟨y, ⟨hy, h⟩, rfl⟩
      · rintro ⟨y, ⟨hy, h⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, h⟩
    have memJ : ∀ x : V, some x ∈ J ↔ x ∈ JG := fun x => by simp [hJG]
    ext a
    rcases a with - | x
    · simp
    simp only [mem_image, Option.some.injEq, exists_eq_right, mem_erase, ne_eq, reduceCtorEq,
      not_false_eq_true, true_and, hRdef, conn, mem_filter, mem_univ, memJ, filt]
  have cut : (conn G JG).card + 2 ≤ JG.card := by
    have h1 := congrArg card connG
    rw [card_image_of_injective _ (Option.some_injective _), card_erase_of_mem noneR] at h1
    have : 0 < R.card := card_pos.mpr ⟨_, noneR⟩
    lia
  have := conn_le_of_cut hF hG hI hmax h5 MG (by lia) cut
  lia

/-! ## The cut criterion -/

/-- Every deletion of a vertex set `S` leaves at most `|S| + 1` components. -/
def CutCondition (G : SimpleGraph V) : Prop :=
  ∀ S : Finset V, Nat.card (G.induce (↑S : Set V)ᶜ).ConnectedComponent ≤ S.card + 1

omit [DecidableRel G.Adj] in
/-- A spanning path gives the cut condition. -/
lemma cutCondition_of_path {l : List V} (hl : IsPath G l) (all : ∀ v, v ∈ l) :
    CutCondition G := by
  classical
  intro S
  set H := G.induce (↑S : Set V)ᶜ with hH
  -- the first vertex of each component along the path
  have first : ∀ C : H.ConnectedComponent, ∃ o : Option S,
      (o = none ∧ ∃ h t, l = h :: t ∧ ∃ m : h ∉ S, H.connectedComponentMk ⟨h, m⟩ = C) ∨
      ∃ s : S, o = some s ∧ ∃ L w R, l = L ++ (s : V) :: w :: R ∧
        ∃ m : w ∉ S, H.connectedComponentMk ⟨w, m⟩ = C := by
    intro C
    let P : V → Bool := fun v => decide (∃ m : v ∉ S, H.connectedComponentMk ⟨v, m⟩ = C)
    obtain ⟨⟨x, xS⟩, rfl⟩ := C.exists_rep
    have ex : ∃ v ∈ l, P v = true := ⟨x, all x, decide_eq_true ⟨xS, rfl⟩⟩
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr ex)
    obtain ⟨pz, L, R, e, before⟩ := List.find?_eq_some_iff_append.mp hz
    obtain ⟨zS, zC⟩ := of_decide_eq_true pz
    rcases L.eq_nil_or_concat with rfl | ⟨L', s, rfl⟩
    · exact ⟨none, Or.inl ⟨rfl, z, R, by simpa using e, zS, zC⟩⟩
    have sz : G.Adj s z := by
      have ch := hl.2
      rw [e, List.concat_eq_append, List.isChain_append] at ch
      exact ch.2.2 s (by simp) z (by simp)
    have sS : s ∈ S := by
      by_contra h
      have ad : H.Adj ⟨s, h⟩ ⟨z, zS⟩ := sz
      have : P s = true := decide_eq_true
        ⟨h, (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj ad).trans zC⟩
      have no := before s (by simp)
      rw [this] at no
      exact Bool.noConfusion no
    exact ⟨some ⟨s, sS⟩, Or.inr ⟨⟨s, sS⟩, rfl, L', z, R, by simpa using e, zS, zC⟩⟩
  choose f hf using first
  have inj : Function.Injective f := by
    intro C D e
    have h1 := hf C
    have h2 := hf D
    rw [← e] at h2
    rcases h1 with ⟨n1, h, t, l1, m1, c1⟩ | ⟨s, o1, L, w, R, l1, m1, c1⟩
    · rcases h2 with ⟨-, h', t', l2, m2, c2⟩ | ⟨s, o2, -⟩
      · have : h = h' := (List.cons.inj (l1.symm.trans l2)).1
        subst this
        exact c1.symm.trans c2
      · rw [n1] at o2; cases o2
    · rcases h2 with ⟨n2, -⟩ | ⟨s', o2, L', w', R', l2, m2, c2⟩
      · rw [n2] at o1; cases o1
      have : s = s' := Option.some.inj (o1.symm.trans o2)
      subst this
      have same : L = L' ∧ (w :: R) = (w' :: R') := by
        have e' := l1.symm.trans l2
        have nd := hl.1
        rw [l1] at nd
        rcases List.append_eq_append_iff.mp e' with ⟨a, h1, h2⟩ | ⟨a, h1, h2⟩
        · rcases a with - | ⟨y, a⟩
          · simp at h1 h2
            exact ⟨h1.symm, by simp [h2]⟩
          have : (s : V) ∈ L' := by
            have := (List.cons.inj h2).1
            rw [h1, this]; simp
          rw [l1.symm.trans l2] at nd
          exact absurd rfl ((List.nodup_append.mp nd).2.2 _ this _ List.mem_cons_self)
        · rcases a with - | ⟨y, a⟩
          · simp at h1 h2
            exact ⟨h1, by simp [h2]⟩
          have : (s : V) ∈ L := by
            have := (List.cons.inj h2).1
            rw [h1, this]; simp
          exact absurd rfl ((List.nodup_append.mp nd).2.2 _ this _ List.mem_cons_self)
      have : w = w' := (List.cons.inj same.2).1
      subst this
      exact c1.symm.trans c2
  have := Nat.card_le_card_of_injective f inj
  simpa [Nat.card_eq_fintype_card] using this

/-- **The cut criterion.** A vertex-critical graph with no induced `P₃ + 3P₁` and a maximum
independent set `I` of size at least five has a spanning path if and only if deleting any vertex
set `S` leaves at most `|S| + 1` components. Both hold exactly when at least `|I| - 1` vertices
outside `I` each have at least two neighbors in `I`. -/
theorem spanning_path_tfae (hF : Free G) (hG : Critical G K) {I : Finset V}
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬G.Adj x y)
    (hmax : ∀ A : Finset V, (∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y) → A.card ≤ I.card)
    (h5 : 5 ≤ I.card) :
    [∃ l, IsPath G l ∧ ∀ v, v ∈ l, CutCondition G,
      I.card ≤ (conn G I).card + 1].TFAE := by
  classical
  tfae_have 1 → 2 := fun ⟨_, hl, all⟩ => cutCondition_of_path hl all
  tfae_have 3 → 1 := exists_spanning_path hF hG hI hmax h5
  tfae_have 2 → 3 := by
    intro cut
    have MI : MaxIndep G I := by
      refine ⟨hI, fun v hv => by_contra fun h => ?_⟩
      push Not at h
      have := hmax (insert v I) fun x hx y hy => by
        rcases mem_insert.mp hx with h1 | h1 <;> rcases mem_insert.mp hy with h2 | h2
        · rw [h1, h2]; exact G.irrefl
        · rw [h1]; exact h y h2
        · rw [h2]; exact fun e => h x h1 e.symm
        · exact hI x h1 y h2
      rw [card_insert_of_notMem hv] at this
      lia
    -- deleting the connectors separates the members of `I`
    set R := conn G I with hR
    set H := G.induce (↑R : Set V)ᶜ with hH
    have m : ∀ i ∈ I, i ∉ R := fun i hi => notMem_conn hi
    let f : I → H.ConnectedComponent := fun i => H.connectedComponentMk ⟨i.1, m i.1 i.2⟩
    have inj : Function.Injective f := by
      intro i j e
      have reach := SimpleGraph.ConnectedComponent.exact e
      have stay : ∀ a b : ((↑R : Set V)ᶜ : Set V), H.Reachable a b →
          a.1 ∈ branch G I i.1 → b.1 ∈ branch G I i.1 := by
        intro a b h ha
        rw [SimpleGraph.reachable_iff_reflTransGen] at h
        induction h with
        | refl => exact ha
        | @tail x y _ hxy ih =>
          have yR : y.1 ∉ R := y.2
          obtain ⟨k, hk, yk⟩ := exists_branch MI yR
          by_cases h : k = i.1
          · exact h ▸ yk
          exact absurd (show G.Adj x.1 y.1 from hxy)
            (branch_anticomplete hF MI h5 i.2 hk (Ne.symm h) ih yk).2
      have := stay _ _ reach (self_mem_branch i.2)
      obtain ⟨-, h | h⟩ := mem_branch.mp this
      · exact Subtype.ext h.symm
      · exact absurd h (hI _ j.2 _ i.2)
    have h1 := Nat.card_le_card_of_injective f inj
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at h1
    exact h1.trans (cut R)
  tfae_finish

end PathPerfectThreeIsolates

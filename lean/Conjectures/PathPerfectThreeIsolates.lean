import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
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

end PathPerfectThreeIsolates

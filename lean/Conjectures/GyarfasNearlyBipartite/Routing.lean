import Conjectures.GyarfasNearlyBipartite.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Subdivisions of graphs and walks through them

`Subdivision H G` says that `G` is obtained from `H` by replacing its edges with paths of arbitrary
positive lengths. The weaker structure `Routing H G` only asks for internally disjoint paths of `G`
along the edges of `H`. Walks of `H` lift to walks of `G`, and a subdivision of the complete graph
on four vertices in `H` with odd lifted paths gives a totally odd one in `G`.
-/

namespace GyarfasNearlyBipartite

open SimpleGraph

variable {U V W : Type*}

/-- Internally disjoint paths of `G` along the edges of `H`, one for each direction of an edge. -/
structure Routing (H : SimpleGraph W) (G : SimpleGraph V) where
  /-- The vertex of `G` representing a vertex of `H`. -/
  branch : W → V
  branch_injective : Function.Injective branch
  /-- The path replacing an edge. -/
  path : ∀ {u v : W}, H.Adj u v → G.Walk (branch u) (branch v)
  isPath : ∀ {u v : W} (h : H.Adj u v), (path h).IsPath
  branch_mem : ∀ {u v : W} (h : H.Adj u v) (w : W), branch w ∈ (path h).support → w = u ∨ w = v
  disjoint : ∀ {u v u' v' : W} (h : H.Adj u v) (h' : H.Adj u' v'), s(u, v) ≠ s(u', v') →
    ∀ x ∈ (path h).support, x ∈ (path h').support → ∃ w, x = branch w

/-- `G` is a subdivision of `H`: every edge of `H` is replaced by a path, different paths are
internally disjoint, and `G` has no other vertices or edges. -/
structure Subdivision (H : SimpleGraph W) (G : SimpleGraph V) extends Routing H G where
  path_symm : ∀ {u v : W} (h : H.Adj u v), path h.symm = (path h).reverse
  vertex_cover : ∀ x : V, (∃ w, x = branch w) ∨ ∃ (u v : W) (h : H.Adj u v), x ∈ (path h).support
  edge_cover : ∀ {x y : V}, G.Adj x y → ∃ (u v : W) (h : H.Adj u v), s(x, y) ∈ (path h).edges

theorem isPath_append_of {G : SimpleGraph V} {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    (hp : p.IsPath) (hq : q.IsPath) (h : ∀ x ∈ p.support, x ∈ q.support → x = v) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  have hq' := hq.support_nodup
  rw [← Walk.cons_tail_support, List.nodup_cons] at hq'
  refine ⟨hp.support_nodup, hq'.2, ?_⟩
  rintro x hx _ hy rfl
  exact hq'.1 (h x hx (List.mem_of_mem_tail hy) ▸ hy)

theorem exists_walk_of_list {W : Type*} {H : SimpleGraph W} : ∀ (l : List W) (a b : W),
    l.head? = some a → l.getLast? = some b → l.IsChain H.Adj →
    ∃ p : H.Walk a b, p.support = l := by
  intro l
  induction l with
  | nil => intro a b h; simp at h
  | cons x l ih =>
    intro a b ha hb hc
    obtain rfl : x = a := by simpa using ha
    cases l with
    | nil =>
      obtain rfl : x = b := by simpa using hb
      exact ⟨.nil, rfl⟩
    | cons y l =>
      rw [List.isChain_cons_cons] at hc
      obtain ⟨p, hp⟩ := ih y b rfl (by simpa using hb) hc.2
      exact ⟨.cons hc.1 p, by rw [Walk.support_cons, hp]⟩

namespace Routing

variable {H : SimpleGraph W} {G : SimpleGraph V} (R : Routing H G)

/-- The walk of `G` following a walk of `H`. -/
def lift : ∀ {u v : W}, H.Walk u v → G.Walk (R.branch u) (R.branch v)
  | _, _, .nil => .nil
  | _, _, .cons h p => (R.path h).append (lift p)

theorem mem_lift {u v : W} (p : H.Walk u v) {x : V} (hx : x ∈ (R.lift p).support) :
    (∃ w ∈ p.support, x = R.branch w) ∨ ((¬∃ w, x = R.branch w) ∧
      ∃ (a b : W) (h : H.Adj a b), s(a, b) ∈ p.edges ∧ x ∈ (R.path h).support) := by
  induction p with
  | nil => left; simpa [lift] using hx
  | @cons u v w h p ih =>
    rw [lift, Walk.mem_support_append_iff] at hx
    rcases hx with hx | hx
    · by_cases hb : ∃ w, x = R.branch w
      · obtain ⟨w, rfl⟩ := hb
        left
        refine ⟨w, ?_, rfl⟩
        rcases R.branch_mem h w hx with rfl | rfl <;> simp
      · exact Or.inr ⟨hb, u, v, h, by simp, hx⟩
    · rcases ih hx with ⟨w, hw, rfl⟩ | ⟨hb, a, b, h', he, hx⟩
      · exact Or.inl ⟨w, by simp [hw], rfl⟩
      · exact Or.inr ⟨hb, a, b, h', by simp [he], hx⟩

theorem branch_mem_lift {u v : W} (p : H.Walk u v) {w : W}
    (hw : R.branch w ∈ (R.lift p).support) : w ∈ p.support := by
  rcases R.mem_lift p hw with ⟨w', h, h'⟩ | ⟨h, -⟩
  · rwa [R.branch_injective h']
  · exact absurd ⟨w, rfl⟩ h

/-- The lifts of walks without common edges meet only at common vertices. -/
theorem lift_disjoint {u v u' v' : W} (p : H.Walk u v) (q : H.Walk u' v')
    (he : ∀ e ∈ p.edges, e ∉ q.edges) {x : V} (hx : x ∈ (R.lift p).support)
    (hx' : x ∈ (R.lift q).support) : ∃ w, x = R.branch w ∧ w ∈ p.support ∧ w ∈ q.support := by
  rcases R.mem_lift p hx with ⟨w, h, rfl⟩ | ⟨hb, a, b, h, hab, hxp⟩
  · exact ⟨w, rfl, h, R.branch_mem_lift q hx'⟩
  · rcases R.mem_lift q hx' with ⟨w, -, rfl⟩ | ⟨-, a', b', h', hab', hxq⟩
    · exact absurd ⟨w, rfl⟩ hb
    · refine absurd (R.disjoint h h' ?_ x hxp hxq) hb
      intro e
      exact he _ hab (e ▸ hab')

theorem isPath_lift {u v : W} (p : H.Walk u v) (hp : p.IsPath) : (R.lift p).IsPath := by
  induction p with
  | nil => exact Walk.IsPath.nil
  | @cons u v w h p ih =>
    rw [Walk.cons_isPath_iff] at hp
    refine isPath_append_of (R.isPath h) (ih hp.1) fun x hx hx' => ?_
    have hx1 : x ∈ (R.lift (Walk.cons h .nil)).support := by
      rw [lift, Walk.mem_support_append_iff]; exact Or.inl hx
    obtain ⟨y, rfl, h1, h2⟩ := R.lift_disjoint (Walk.cons h .nil) p (by
      intro e he he'
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he
      subst he
      exact hp.2 (p.fst_mem_support_of_mem_edges he')) hx1 hx'
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at h1
    rcases h1 with rfl | rfl
    · exact absurd h2 hp.2
    · rfl

/-- The sum of a weight over the consecutive pairs of a list. -/
def weight (σ : W → W → ZMod 2) : List W → ZMod 2
  | u :: v :: l => σ u v + weight σ (v :: l)
  | _ => 0

/-- If the parities of the paths are `c u + c v + σ u v`, the parity of a lifted walk is computed
in the same way. -/
theorem length_lift {c : W → ZMod 2} {σ : W → W → ZMod 2}
    (hc : ∀ {u v : W} (h : H.Adj u v), ((R.path h).length : ZMod 2) = c u + c v + σ u v)
    {u v : W} (p : H.Walk u v) :
    ((R.lift p).length : ZMod 2) = c u + c v + weight σ p.support := by
  induction p with
  | nil => simp [lift, weight, CharTwo.add_self_eq_zero]
  | @cons u v w h p ih =>
    rw [lift, Walk.length_append, Nat.cast_add, ih, hc, Walk.support_cons]
    have : weight σ (u :: p.support) = σ u v + weight σ p.support := by
      rw [← Walk.cons_tail_support p]; rfl
    rw [this]
    have key : ∀ a b c d e : ZMod 2, a + b + d + (b + c + e) = a + c + (d + e) := by decide
    exact key _ _ _ _ _

/-- A routing of `H` in `G` after a routing of `K` in `H`. -/
def comp {K : SimpleGraph U} (R : Routing H G) (Q : Routing K H) : Routing K G where
  branch := R.branch ∘ Q.branch
  branch_injective := R.branch_injective.comp Q.branch_injective
  path h := R.lift (Q.path h)
  isPath h := R.isPath_lift _ (Q.isPath h)
  branch_mem h w hw := Q.branch_mem h w (R.branch_mem_lift _ hw)
  disjoint {u v u' v'} h h' hne x hx hx' := by
    obtain ⟨w, rfl, h1, h2⟩ := R.lift_disjoint (Q.path h) (Q.path h') (by
      intro e he he'
      induction e with
      | h a b =>
        have hab : a ≠ b := ((Q.path h).adj_of_mem_edges he).ne
        obtain ⟨a', rfl⟩ := Q.disjoint h h' hne a ((Q.path h).fst_mem_support_of_mem_edges he)
          ((Q.path h').fst_mem_support_of_mem_edges he')
        obtain ⟨b', rfl⟩ := Q.disjoint h h' hne b ((Q.path h).snd_mem_support_of_mem_edges he)
          ((Q.path h').snd_mem_support_of_mem_edges he')
        have hab' : a' ≠ b' := fun e => hab (e ▸ rfl)
        have h1 := Q.branch_mem h a' ((Q.path h).fst_mem_support_of_mem_edges he)
        have h2 := Q.branch_mem h b' ((Q.path h).snd_mem_support_of_mem_edges he)
        have h3 := Q.branch_mem h' a' ((Q.path h').fst_mem_support_of_mem_edges he')
        have h4 := Q.branch_mem h' b' ((Q.path h').snd_mem_support_of_mem_edges he')
        have e1 : s(a', b') = s(u, v) := by
          rw [Sym2.eq_iff]; rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp_all
        have e2 : s(a', b') = s(u', v') := by
          rw [Sym2.eq_iff]; rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl <;> simp_all
        exact hne (e1.symm.trans e2)) hx hx'
    obtain ⟨z, rfl⟩ := Q.disjoint h h' hne w h1 h2
    exact ⟨z, rfl⟩

/-- The lifts of six paths of `H` forming a subdivision of the complete graph on four vertices form
such a subdivision in `G`. -/
theorem lift_system (t : Fin 4 → W) (p : ∀ i j : Fin 4, H.Walk (t i) (t j))
    (hp : ∀ i j, i < j → (p i j).IsPath ∧ (∀ m, t m ∈ (p i j).support → m = i ∨ m = j) ∧
      ∀ k l, k < l → (i, j) ≠ (k, l) →
        ∀ x, x ∈ (p i j).support → x ∈ (p k l).support → ∃ m, x = t m) :
    ∀ i j, i < j → (R.lift (p i j)).IsPath ∧
      (∀ m, R.branch (t m) ∈ (R.lift (p i j)).support → m = i ∨ m = j) ∧
      ∀ k l, k < l → (i, j) ≠ (k, l) →
        ∀ x, x ∈ (R.lift (p i j)).support → x ∈ (R.lift (p k l)).support →
          ∃ m, x = R.branch (t m) := by
  intro i j hij
  obtain ⟨h1, h3, h4⟩ := hp i j hij
  refine ⟨R.isPath_lift _ h1, fun m hm => h3 m (R.branch_mem_lift _ hm), ?_⟩
  intro k l hkl hne x hx hx'
  obtain ⟨w, rfl, hw, hw'⟩ := R.lift_disjoint (p i j) (p k l) (by
    intro e he he'
    induction e with
    | h a b =>
      have hab : a ≠ b := ((p i j).adj_of_mem_edges he).ne
      obtain ⟨a', rfl⟩ := h4 k l hkl hne a ((p i j).fst_mem_support_of_mem_edges he)
        ((p k l).fst_mem_support_of_mem_edges he')
      obtain ⟨b', rfl⟩ := h4 k l hkl hne b ((p i j).snd_mem_support_of_mem_edges he)
        ((p k l).snd_mem_support_of_mem_edges he')
      have hab' : a' ≠ b' := fun e => hab (e ▸ rfl)
      have q1 := h3 a' ((p i j).fst_mem_support_of_mem_edges he)
      have q2 := h3 b' ((p i j).snd_mem_support_of_mem_edges he)
      have q3 := (hp k l hkl).2.1 a' ((p k l).fst_mem_support_of_mem_edges he')
      have q4 := (hp k l hkl).2.1 b' ((p k l).snd_mem_support_of_mem_edges he')
      have key : ∀ i j k l a b : Fin 4, i < j → k < l → a ≠ b → (a = i ∨ a = j) →
          (b = i ∨ b = j) → (a = k ∨ a = l) → (b = k ∨ b = l) → (i, j) = (k, l) := by
        decide +kernel
      exact hne (key i j k l a' b' hij hkl hab' q1 q2 q3 q4)) hx hx'
  obtain ⟨m, rfl⟩ := h4 k l hkl hne w hw hw'
  exact ⟨m, rfl⟩

/-- Six paths of `H` forming a subdivision of the complete graph on four vertices give a totally
odd one in `G` if their lifts are odd. -/
theorem hasTotallyOddK4 (t : Fin 4 → W) (ht : Function.Injective t)
    (p : ∀ i j : Fin 4, H.Walk (t i) (t j))
    (hp : ∀ i j, i < j → (p i j).IsPath ∧ Odd (R.lift (p i j)).length ∧
      (∀ m, t m ∈ (p i j).support → m = i ∨ m = j) ∧
      ∀ k l, k < l → (i, j) ≠ (k, l) →
        ∀ x, x ∈ (p i j).support → x ∈ (p k l).support → ∃ m, x = t m) :
    HasTotallyOddK4 G := by
  have h := R.lift_system t p fun i j hij =>
    ⟨(hp i j hij).1, (hp i j hij).2.2.1, (hp i j hij).2.2.2⟩
  exact ⟨R.branch ∘ t, fun i j => R.lift (p i j), R.branch_injective.comp ht, fun i j hij =>
    ⟨(h i j hij).1, (hp i j hij).2.1, (h i j hij).2.1, (h i j hij).2.2⟩⟩

end Routing

end GyarfasNearlyBipartite

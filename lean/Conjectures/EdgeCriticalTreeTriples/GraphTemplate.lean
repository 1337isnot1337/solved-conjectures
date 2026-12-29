import Conjectures.EdgeCriticalTreeTriples.GraphClone
import Conjectures.EdgeCriticalTreeTriples.Template

/-!
# Extremal graphs of a bounded template form
-/

namespace EdgeCriticalTreeTriples

open Finset

/-- Two sets without a complete bipartite graph with `h` vertices on each side miss many pairs. -/
lemma cross_missing {V : Type*} [DecidableEq V] (R : V → V → Prop) [DecidableRel R] (h : ℕ) :
    ∀ S S' : Finset V, (∀ Q ⊆ S, ∀ Q' ⊆ S', (∀ x ∈ Q, ∀ y ∈ Q', R x y) → h ≤ #Q → #Q' < h) →
      #S * #S' ≤ h * #{q ∈ S ×ˢ S' | ¬ R q.1 q.2} + h * (#S + #S') := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro S' hno
    by_cases hS : #S < h
    · calc #S * #S' ≤ h * #S' := Nat.mul_le_mul_right _ hS.le
        _ ≤ _ := by
          refine le_trans ?_ (Nat.le_add_left _ _)
          exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    obtain ⟨Q, hQ, hQh⟩ := exists_subset_card_eq (not_lt.1 hS)
    have hpos : 0 < h := lt_of_le_of_lt (Nat.zero_le _) (hno Q hQ ∅ (by simp) (by simp) hQh.ge)
    have hss : S \ Q ⊂ S := by
      refine (Finset.ssubset_iff_subset_ne.2 ⟨sdiff_subset, fun he => ?_⟩)
      have := card_sdiff_add_card_eq_card hQ
      rw [he] at this; omega
    have h1 := ih (S \ Q) hss S' fun P hP Q' hQ' => hno P (hP.trans sdiff_subset) Q' hQ'
    have h2 := hno Q hQ {y ∈ S' | ∀ x ∈ Q, R x y} (filter_subset _ _)
      (fun x hx y hy => (mem_filter.1 hy).2 x hx) hQh.ge
    have h3 : #S' ≤ #{y ∈ S' | ∀ x ∈ Q, R x y} + #{q ∈ Q ×ˢ S' | ¬ R q.1 q.2} := by
      rw [← card_filter_add_card_filter_not (s := S') fun y => ∀ x ∈ Q, R x y]
      refine Nat.add_le_add_left ?_ _
      refine (card_le_card (t := ({q ∈ Q ×ˢ S' | ¬ R q.1 q.2}).image Prod.snd) fun y hy => ?_).trans
        card_image_le
      obtain ⟨hy, hx⟩ := mem_filter.1 hy
      push Not at hx
      obtain ⟨x, hx, hxy⟩ := hx
      exact mem_image.2 ⟨(x, y), mem_filter.2 ⟨mem_product.2 ⟨hx, hy⟩, hxy⟩, rfl⟩
    have h4 : #{q ∈ (S \ Q) ×ˢ S' | ¬ R q.1 q.2} + #{q ∈ Q ×ˢ S' | ¬ R q.1 q.2} =
        #{q ∈ S ×ˢ S' | ¬ R q.1 q.2} := by
      rw [← card_union_of_disjoint, ← filter_union, ← union_product, sdiff_union_of_subset hQ]
      refine disjoint_filter_filter ?_
      rw [disjoint_product]; exact .inl sdiff_disjoint
    have h5 := card_sdiff_add_card_eq_card hQ
    rw [hQh] at h5
    have h6 : #S' ≤ h + #{q ∈ Q ×ˢ S' | ¬ R q.1 q.2} := by omega
    have h7 := Nat.mul_le_mul_left h h6
    rw [← h4, ← h5]
    calc (#(S \ Q) + h) * #S' = #(S \ Q) * #S' + h * #S' := by ring
      _ ≤ (h * #{q ∈ (S \ Q) ×ˢ S' | ¬ R q.1 q.2} + h * (#(S \ Q) + #S')) +
          h * (h + #{q ∈ Q ×ˢ S' | ¬ R q.1 q.2}) := Nat.add_le_add h1 h7
      _ = _ := by ring

/-- Few members of a finite set lie in small classes. -/
lemma card_small_classes {ι β : Type*} [DecidableEq β] (S : Finset ι) (g : ι → β) (P : Finset β)
    (hg : ∀ z, g z ∈ P) (h : ℕ) : #{z ∈ S | #{z' ∈ S | g z' = g z} < h} ≤ #P * h := by
  classical
  rw [Nat.mul_comm]
  refine card_le_mul_card_image_of_maps_to (f := g) (fun z _ => hg z) _ fun b _ => ?_
  by_cases hb : ({z ∈ {z ∈ S | #{z' ∈ S | g z' = g z} < h} | g z = b}).Nonempty
  · obtain ⟨z, hz⟩ := hb
    obtain ⟨hzX, rfl⟩ := mem_filter.1 hz
    refine (card_le_card fun z' hz' => ?_).trans (mem_filter.1 hzX).2.le
    obtain ⟨hz', he⟩ := mem_filter.1 hz'
    exact mem_filter.2 ⟨(mem_filter.1 hz').1, he⟩
  · rw [not_nonempty_iff_eq_empty.1 hb]; simp

section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The position of the core `C` and the two sides of the bipartite graph outside. -/
structure Sides (G : SimpleGraph V) [DecidableRel G.Adj] (W C Z₁ Z₂ : Finset V) : Prop where
  sub : W ⊆ C
  cover : ∀ v, v ∉ C ↔ v ∈ Z₁ ∨ v ∈ Z₂
  disj : Disjoint Z₁ Z₂
  ind₁ : ∀ x ∈ Z₁, ∀ y ∈ Z₁, ¬ G.Adj x y
  ind₂ : ∀ x ∈ Z₂, ∀ y ∈ Z₂, ¬ G.Adj x y
  adj : ∀ w ∈ W, ∀ y, y ∉ C → G.Adj w y
  two : ∀ x z y, {x, z, y} ∈ G.cliqueFinset 3 → z ∉ C → y ∉ C → x ∈ W

variable {G : SimpleGraph V} [DecidableRel G.Adj] {W C Z₁ Z₂ : Finset V}

lemma Sides.symm (P : Sides G W C Z₁ Z₂) : Sides G W C Z₂ Z₁ :=
  ⟨P.sub, fun v => (P.cover v).trans or_comm, P.disj.symm, P.ind₂, P.ind₁, P.adj, P.two⟩

lemma Sides.card (P : Sides G W C Z₁ Z₂) : #C + #Z₁ + #Z₂ = Fintype.card V := by
  have h : Cᶜ = Z₁ ∪ Z₂ := by ext v; simp [P.cover v]
  rw [← card_add_card_compl C, h, card_union_of_disjoint P.disj, Nat.add_assoc]

/-- Counting by the number of vertices outside `C`. -/
lemma Sides.count (P : Sides G W C Z₁ Z₂) :
    #(G.cliqueFinset 3) + #W * #{q ∈ Z₁ ×ˢ Z₂ | ¬ G.Adj q.1 q.2} ≤
      #{h ∈ G.cliqueFinset 3 | h ⊆ C} + (∑ z ∈ Z₁, #(prof (G.cliqueFinset 3) C z) +
        ∑ z ∈ Z₂, #(prof (G.cliqueFinset 3) C z)) + #W * (#Z₁ * #Z₂) := by
  set H := G.cliqueFinset 3
  have hH : IsTripleSystem H := isTripleSystem_triangles
  have hpair : ∀ x z y, {x, z, y} ∈ H → z ∉ C → y ∉ C →
      {x, z, y} ∈ (W ×ˢ {q ∈ Z₁ ×ˢ Z₂ | G.Adj q.1 q.2}).image
        fun q => ({q.1, q.2.1, q.2.2} : Finset V) := by
    intro x z y hh hz hy
    have hx := P.two x z y hh hz hy
    have hzy := (mem_triangles.1 hh).2.2
    rcases (P.cover z).1 hz with h | h <;> rcases (P.cover y).1 hy with h' | h'
    · exact absurd hzy (P.ind₁ z h y h')
    · exact mem_image.2 ⟨(x, z, y), mem_product.2 ⟨hx, mem_filter.2 ⟨mem_product.2 ⟨h, h'⟩, hzy⟩⟩, rfl⟩
    · refine mem_image.2 ⟨(x, y, z), mem_product.2 ⟨hx, mem_filter.2 ⟨mem_product.2 ⟨h', h⟩,
        hzy.symm⟩⟩, ?_⟩
      exact congrArg (insert x) (Finset.pair_comm y z)
    · exact absurd hzy (P.ind₂ z h y h')
  have h1 : H ⊆ {h ∈ H | h ⊆ C} ∪ ((Z₁ ∪ Z₂).biUnion fun z => (prof H C z).image (insert z)) ∪
      (W ×ˢ {q ∈ Z₁ ×ˢ Z₂ | G.Adj q.1 q.2}).image fun q => ({q.1, q.2.1, q.2.2} : Finset V) := by
    intro h hh
    by_cases hC : h ⊆ C
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hh, hC⟩))
    obtain ⟨z, hz, hzC⟩ := not_subset.1 hC
    obtain ⟨a, b, rfl⟩ := exists_eq_triple₁ hH hh hz
    obtain ⟨n1, n2, n3⟩ := triple_ne hH hh
    by_cases ha : a ∈ C
    · by_cases hb : b ∈ C
      · refine mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨z, mem_union.2
          ((P.cover z).1 hzC), mem_image.2
          ⟨{a, b}, mem_filter.2 ⟨mem_powersetCard.2 ⟨?_, card_pair n3⟩, hh⟩, rfl⟩⟩))
        simp [insert_subset_iff, ha, hb]
      · have e : ({z, a, b} : Finset V) = {a, z, b} := Finset.insert_comm _ _ _
        rw [e] at hh ⊢
        exact mem_union_right _ (hpair _ _ _ hh hzC hb)
    · have e : ({z, a, b} : Finset V) = {b, z, a} := by
        rw [Finset.pair_comm, Finset.insert_comm]
      rw [e] at hh ⊢
      exact mem_union_right _ (hpair _ _ _ hh hzC ha)
  have h2 : #{q ∈ Z₁ ×ˢ Z₂ | G.Adj q.1 q.2} + #{q ∈ Z₁ ×ˢ Z₂ | ¬ G.Adj q.1 q.2} = #Z₁ * #Z₂ := by
    rw [card_filter_add_card_filter_not, card_product]
  have h3 := (card_le_card h1).trans (card_union_le _ _)
  have h4 := card_union_le {h ∈ H | h ⊆ C} ((Z₁ ∪ Z₂).biUnion fun z => (prof H C z).image (insert z))
  have h5 : #((Z₁ ∪ Z₂).biUnion fun z => (prof H C z).image (insert z)) ≤
      ∑ z ∈ Z₁ ∪ Z₂, #(prof H C z) :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  rw [sum_union P.disj] at h5
  have h6 : #((W ×ˢ {q ∈ Z₁ ×ˢ Z₂ | G.Adj q.1 q.2}).image
      fun q => ({q.1, q.2.1, q.2.2} : Finset V)) ≤ #W * #{q ∈ Z₁ ×ˢ Z₂ | G.Adj q.1 q.2} :=
    card_image_le.trans (card_product _ _).le
  rw [← h2, Nat.mul_add]
  omega

variable {α : Type*} [Fintype α] {T : SimpleGraph α} [DecidableRel T.Adj]

/-- Two classes with a complete bipartite graph between large subsets can replace all others. -/
lemma Sides.clone (P : Sides G W C Z₁ Z₂) (hfree : (triangleExpansion T).Free G)
    (hpos : 0 < Fintype.card α + #T.edgeFinset) {Q₁ Q₂ : Finset V} (hQ₁ : Q₁ ⊆ Z₁) (hQ₂ : Q₂ ⊆ Z₂)
    (hc : ∀ x ∈ Q₁, ∀ y ∈ Q₂, G.Adj x y) (h1 : Fintype.card α + #T.edgeFinset ≤ #Q₁)
    (h2 : Fintype.card α + #T.edgeFinset ≤ #Q₂) {F₁ F₂ : Finset (Finset V)}
    (hF₁ : ∀ e ∈ F₁, e ⊆ C ∧ #e = 2) (hF₂ : ∀ e ∈ F₂, e ⊆ C ∧ #e = 2)
    (hH₁ : ∀ e ∈ F₁, ∀ y ∈ Q₁, insert y e ∈ G.cliqueFinset 3)
    (hH₂ : ∀ e ∈ F₂, ∀ y ∈ Q₂, insert y e ∈ G.cliqueFinset 3) (k₁ k₂ : ℕ) :
    #{h ∈ G.cliqueFinset 3 | h ⊆ C} + #F₁ * k₁ + #F₂ * k₂ + #W * (k₁ * k₂) ≤
      exTriangles (#C + (k₁ + k₂)) T := by
  have m1 : ∀ y ∈ Q₁, y ∉ C := fun y hy => (P.cover y).2 (.inl (hQ₁ hy))
  have m2 : ∀ y ∈ Q₂, y ∉ C := fun y hy => (P.cover y).2 (.inr (hQ₂ hy))
  exact graph_clone_bound hfree P.sub (disjoint_left.2 m1) (disjoint_left.2 m2)
    (disjoint_of_subset_left hQ₁ (disjoint_of_subset_right hQ₂ P.disj)) hc h1 h2
    (card_pos.1 (hpos.trans_le h1)) (card_pos.1 (hpos.trans_le h2))
    (fun w hw y hy => P.adj w hw y (m1 y hy)) (fun w hw y hy => P.adj w hw y (m2 y hy))
    hF₁ hF₂ hH₁ hH₂ k₁ k₂

/-- The arithmetic of the averaging step. -/
lemma average_arith {n a₁ a₂ l t e p h N : ℝ} (ht : 1 ≤ t) (hl : 0 ≤ l) (he : 0 ≤ e) (hp : 0 ≤ p)
    (hh : 0 ≤ h) (hN : 0 ≤ N) (hn : 0 < n) (hs : a₁ + a₂ ≤ n) (h1 : n / 4 ≤ a₁) (h2 : n / 4 ≤ a₂)
    (hbig : 32 * (p * h) ≤ n)
    (h3 : a₁ * a₂ * (t * l) ≤ a₁ * a₂ * e + (h * l + h * (N * (a₁ + a₂))) * (p * (a₁ + a₂))) :
    l ≤ 2 * e + 32 * (p * h * N) := by
  by_contra! hcon
  have hpos : 0 ≤ p * h * N := by positivity
  have hle : e ≤ l := by linarith
  have hlt : l ≤ t * l := by nlinarith
  have q1 : n / 4 * (n / 4) ≤ a₁ * a₂ := by gcongr; linarith
  have q2 : n / 4 * (n / 4) * (l - e) ≤ a₁ * a₂ * (l - e) := by gcongr
  have q3 : a₁ * a₂ * l ≤ a₁ * a₂ * (t * l) := by
    have : 0 ≤ a₁ * a₂ := le_trans (by positivity) q1
    gcongr
  have hs0 : 0 ≤ a₁ + a₂ := by linarith
  have q4 : (h * l + h * (N * (a₁ + a₂))) * (p * (a₁ + a₂)) ≤
      (h * l + h * (N * n)) * (p * n) := by gcongr
  have q5 : 32 * (p * h) * (l * n) ≤ n * (l * n) := by gcongr
  have q6 : n ^ 2 * l ≤ n ^ 2 * (2 * e + 32 * (p * h * N)) := by nlinarith
  exact absurd (le_of_mul_le_mul_left q6 (by positivity)) (not_le.2 hcon)

/-- In a graph with the largest number of triangles few pairs across the sides are missing. -/
theorem graph_missing_le (P : Sides G W C Z₁ Z₂) (hfree : (triangleExpansion T).Free G)
    (hpos : 0 < Fintype.card α + #T.edgeFinset) (hW : 1 ≤ #W)
    (hex : #(G.cliqueFinset 3) = exTriangles (Fintype.card V) T)
    (hlow : #W * (#Z₁ * #Z₂) ≤ #(G.cliqueFinset 3)) (h1 : (Fintype.card V : ℝ) / 4 ≤ #Z₁)
    (h2 : (Fintype.card V : ℝ) / 4 ≤ #Z₂) (hn : 0 < Fintype.card V)
    (hbig : 32 * (#C ^ 2 * (Fintype.card α + #T.edgeFinset)) ≤ Fintype.card V) :
    #{q ∈ Z₁ ×ˢ Z₂ | ¬ G.Adj q.1 q.2} ≤ 2 * #C ^ 3 +
      32 * (#C ^ 2 * (Fintype.card α + #T.edgeFinset) * 2 ^ #C ^ 2) := by
  classical
  set h := Fintype.card α + #T.edgeFinset
  set p := #C ^ 2
  set D := {q ∈ Z₁ ×ˢ Z₂ | ¬ G.Adj q.1 q.2} with hD
  have hcount := P.count
  set H := G.cliqueFinset 3 with hHdef
  have hH : IsTripleSystem H := isTripleSystem_triangles
  have he0 := card_inside_le_pow hH C
  have hcard := P.card
  let f : V → ℕ := fun z => #(prof H C z)
  let cls : Finset V → Finset (Finset V) → Finset V := fun Z F => {z ∈ Z | prof H C z = F}
  let U : Finset (Finset V) → Finset (Finset V) → Prop := fun F F' => ∃ Q ⊆ cls Z₁ F,
    ∃ Q' ⊆ cls Z₂ F', (∀ x ∈ Q, ∀ y ∈ Q', G.Adj x y) ∧ h ≤ #Q ∧ h ≤ #Q'
  let Pr : Finset (Finset (Finset V)) := (powersetCard 2 C).powerset
  have hPr : #Pr ≤ 2 ^ p := by
    rw [card_powerset, card_powersetCard]
    exact Nat.pow_le_pow_right (by norm_num) (choose_le_pow' _ _)
  have hprof : ∀ z, prof H C z ∈ Pr := fun z => mem_powerset.2 (filter_subset _ _)
  set R := ∑ z ∈ Z₁, f z + ∑ z ∈ Z₂, f z
  change #H + #W * #D ≤ _ + R + _ at hcount
  -- usable pairs of profiles
  have huse : ∀ x y, U (prof H C x) (prof H C y) → #W * #D + (f x * #Z₁ + f y * #Z₂) ≤ R := by
    rintro x y ⟨Q, hQ, Q', hQ', hc, hh, hh'⟩
    have h3 := P.clone hfree hpos (hQ.trans (filter_subset _ _)) (hQ'.trans (filter_subset _ _)) hc
      hh hh' (F₁ := prof H C x) (F₂ := prof H C y)
      (fun e he => mem_powersetCard.1 (mem_filter.1 he).1)
      (fun e he => mem_powersetCard.1 (mem_filter.1 he).1)
      (fun e he z hz => by
        rw [← (mem_filter.1 (hQ hz)).2] at he; exact (mem_filter.1 he).2)
      (fun e he z hz => by
        rw [← (mem_filter.1 (hQ' hz)).2] at he; exact (mem_filter.1 he).2) #Z₁ #Z₂
    rw [← Nat.add_assoc, hcard, ← hex] at h3
    change #{h ∈ H | h ⊆ C} + f x * _ + f y * _ + _ ≤ #H at h3
    omega
  let B : Finset (V × V) := {q ∈ Z₁ ×ˢ Z₂ | ¬ U (prof H C q.1) (prof H C q.2)}
  have hB : #B ≤ h * #D + h * (2 ^ p * (#Z₁ + #Z₂)) := by
    let I : Finset (Finset (Finset V) × Finset (Finset V)) := {q ∈ Pr ×ˢ Pr | ¬ U q.1 q.2}
    have e1 : #B = ∑ q ∈ I, #(cls Z₁ q.1) * #(cls Z₂ q.2) := by
      rw [card_eq_sum_card_fiberwise (f := fun q => (prof H C q.1, prof H C q.2)) (t := I)]
      · refine sum_congr rfl fun q hq => ?_
        rw [← card_product]
        congr 1; ext ⟨x, y⟩
        simp only [B, cls, mem_filter, mem_product]
        constructor
        · rintro ⟨⟨⟨a, b⟩, -⟩, rfl⟩; exact ⟨⟨a, rfl⟩, b, rfl⟩
        · rintro ⟨⟨a, a'⟩, b, b'⟩
          exact ⟨⟨⟨a, b⟩, by rw [a', b']; exact (mem_filter.1 hq).2⟩, Prod.ext a' b'⟩
      · intro q hq
        exact mem_filter.2 ⟨mem_product.2 ⟨hprof _, hprof _⟩, (mem_filter.1 hq).2⟩
    have e2 : ∑ q ∈ I, #{r ∈ cls Z₁ q.1 ×ˢ cls Z₂ q.2 | ¬ G.Adj r.1 r.2} ≤ #D := by
      rw [← card_biUnion]
      · refine card_le_card (biUnion_subset.2 fun q _ => filter_subset_filter _
          (product_subset_product (filter_subset _ _) (filter_subset _ _)))
      · intro q _ q' _ hne
        rw [Function.onFun, disjoint_left]
        intro r hr hr'
        obtain ⟨a, b⟩ := mem_product.1 (mem_filter.1 hr).1
        obtain ⟨a', b'⟩ := mem_product.1 (mem_filter.1 hr').1
        exact hne (Prod.ext ((mem_filter.1 a).2.symm.trans (mem_filter.1 a').2)
          ((mem_filter.1 b).2.symm.trans (mem_filter.1 b').2))
    have e4 : ∀ Z : Finset V, ∑ F ∈ Pr, #(cls Z F) = #Z := fun Z =>
      (card_eq_sum_card_fiberwise fun z _ => hprof z).symm
    have e3 : ∑ q ∈ I, (#(cls Z₁ q.1) + #(cls Z₂ q.2)) ≤ 2 ^ p * (#Z₁ + #Z₂) := by
      calc _ ≤ ∑ q ∈ Pr ×ˢ Pr, (#(cls Z₁ q.1) + #(cls Z₂ q.2)) :=
            sum_le_sum_of_subset (filter_subset _ _)
        _ = #Pr * (#Z₁ + #Z₂) := by
            rw [sum_product]
            simp only [sum_add_distrib, sum_const, smul_eq_mul, e4, ← mul_sum]
            ring
        _ ≤ _ := Nat.mul_le_mul_right _ hPr
    calc #B = ∑ q ∈ I, #(cls Z₁ q.1) * #(cls Z₂ q.2) := e1
      _ ≤ ∑ q ∈ I, (h * #{r ∈ cls Z₁ q.1 ×ˢ cls Z₂ q.2 | ¬ G.Adj r.1 r.2} +
            h * (#(cls Z₁ q.1) + #(cls Z₂ q.2))) := by
          refine sum_le_sum fun q hq => cross_missing G.Adj h _ _ fun Q hQ Q' hQ' hc hh => ?_
          by_contra! hcon
          exact (mem_filter.1 hq).2 ⟨Q, hQ, Q', hQ', hc, hh, hcon⟩
      _ ≤ _ := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
          exact Nat.add_le_add (Nat.mul_le_mul_left _ e2) (Nat.mul_le_mul_left _ e3)
  -- averaging over all pairs
  have hsum : ∑ q ∈ Z₁ ×ˢ Z₂, (f q.1 * #Z₁ + f q.2 * #Z₂) = #Z₁ * #Z₂ * R := by
    rw [sum_product]
    simp only [sum_add_distrib, sum_const, smul_eq_mul, ← sum_mul, ← mul_sum, R]
    ring
  have hall : ∑ q ∈ Z₁ ×ˢ Z₂, (#W * #D + (f q.1 * #Z₁ + f q.2 * #Z₂)) ≤
      ∑ q ∈ Z₁ ×ˢ Z₂, ((R + #C ^ 3) + if q ∈ B then p * (#Z₁ + #Z₂) else 0) := by
    refine sum_le_sum fun q hq => ?_
    split_ifs with hqB
    · have a1 : #W * #D ≤ R + #C ^ 3 := by omega
      have a2 := Nat.mul_le_mul_right #Z₁ (card_prof_le H C q.1)
      have a3 := Nat.mul_le_mul_right #Z₂ (card_prof_le H C q.2)
      change f q.1 * _ ≤ p * _ at a2
      change f q.2 * _ ≤ p * _ at a3
      rw [Nat.mul_add]; omega
    · have hU : U (prof H C q.1) (prof H C q.2) := by
        by_contra hU; exact hqB (mem_filter.2 ⟨hq, hU⟩)
      have := huse q.1 q.2 hU
      omega
  rw [sum_add_distrib, hsum, sum_const, sum_add_distrib, sum_const, sum_ite_mem,
    inter_eq_right.2 (filter_subset _ _), sum_const, card_product, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, Nat.mul_add (#Z₁ * #Z₂) R] at hall
  have hall' : #Z₁ * #Z₂ * (#W * #D) ≤ #Z₁ * #Z₂ * #C ^ 3 +
      (h * #D + h * (2 ^ p * (#Z₁ + #Z₂))) * (p * (#Z₁ + #Z₂)) := by
    have := Nat.mul_le_mul_right (p * (#Z₁ + #Z₂)) hB
    linarith
  have hfin := average_arith (n := Fintype.card V) (a₁ := #Z₁) (a₂ := #Z₂) (l := #D) (t := #W)
    (e := (#C ^ 3 : ℕ)) (p := p) (h := h) (N := (2 ^ p : ℕ)) (by exact_mod_cast hW)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hn) (by exact_mod_cast (by omega : #Z₁ + #Z₂ ≤ Fintype.card V)) h1 h2
    (by exact_mod_cast hbig) (by exact_mod_cast hall')
  exact_mod_cast hfin

omit [Fintype α] [DecidableRel T.Adj] in
/-- Vertices of one side with the same pairs in `C` keep the same pairs in a larger core. -/
lemma Sides.same_prof (P : Sides G W C Z₁ Z₂) {y y' : V} (hy : y ∈ Z₁) (hy' : y' ∉ C)
    (hfull : ∀ x ∈ Z₂, G.Adj y' x)
    (hp : prof (G.cliqueFinset 3) C y' = prof (G.cliqueFinset 3) C y) {C' : Finset V}
    {e : Finset V} (he : e ∈ prof (G.cliqueFinset 3) C' y) : insert y' e ∈ G.cliqueFinset 3 := by
  obtain ⟨he, heH⟩ := mem_filter.1 he
  obtain ⟨-, he2⟩ := mem_powersetCard.1 he
  by_cases hec : e ⊆ C
  · have : e ∈ prof (G.cliqueFinset 3) C y := mem_filter.2 ⟨mem_powersetCard.2 ⟨hec, he2⟩, heH⟩
    rw [← hp] at this
    exact (mem_filter.1 this).2
  · obtain ⟨x, hx, hxC⟩ := not_subset.1 hec
    obtain ⟨u, hu⟩ : ∃ u, e = {u, x} := by
      obtain ⟨a, b, -, rfl⟩ := card_eq_two.1 he2
      rcases mem_insert.1 hx with rfl | hx
      · exact ⟨b, Finset.pair_comm _ _⟩
      · rw [mem_singleton.1 hx]; exact ⟨a, rfl⟩
    subst hu
    rw [Finset.insert_comm] at heH ⊢
    have huW := P.two u y x heH ((P.cover y).2 (.inl hy)) hxC
    have hyx := (mem_triangles.1 heH).2.2
    have hxZ : x ∈ Z₂ := ((P.cover x).1 hxC).resolve_left fun h => P.ind₁ y hy x h hyx
    exact mem_triangles.2 ⟨P.adj u huW y' hy', P.adj u huW x hxC, hfull x hxZ⟩

set_option maxHeartbeats 1200000 in
/-- **An extremal graph has as many triangles as a bounded template**, with `a` core vertices,
`e₀` triangles in the core and `f₁`, `f₂` triangles at the vertices of the two sides. -/
theorem graph_template_of (P : Sides G W C Z₁ Z₂) (hfree : (triangleExpansion T).Free G)
    (hpos : 0 < Fintype.card α + #T.edgeFinset)
    (hex : #(G.cliqueFinset 3) = exTriangles (Fintype.card V) T) {m : ℕ}
    (hm : #{q ∈ Z₁ ×ˢ Z₂ | ¬ G.Adj q.1 q.2} ≤ m)
    (h1 : 2 * m + 2 ^ #C ^ 2 * (Fintype.card α + #T.edgeFinset) < #Z₁)
    (h2 : 2 * m + 2 ^ #C ^ 2 * (Fintype.card α + #T.edgeFinset) < #Z₂) :
    ∃ a e₀ f₁ f₂ k₁ k₂ : ℕ,
      a ≤ #C + 2 * m + 2 * (2 ^ #C ^ 2 * (Fintype.card α + #T.edgeFinset)) ∧
      e₀ ≤ a ^ 3 ∧ f₁ ≤ a ^ 2 ∧ f₂ ≤ a ^ 2 ∧ a + (k₁ + k₂) = Fintype.card V ∧
      exTriangles (Fintype.card V) T = e₀ + f₁ * k₁ + f₂ * k₂ + #W * (k₁ * k₂) ∧
      ∀ l₁ l₂, e₀ + f₁ * l₁ + f₂ * l₂ + #W * (l₁ * l₂) ≤ exTriangles (a + (l₁ + l₂)) T := by
  classical
  set h := Fintype.card α + #T.edgeFinset
  set H := G.cliqueFinset 3 with hHdef
  set D := {q ∈ Z₁ ×ˢ Z₂ | ¬ G.Adj q.1 q.2} with hD
  let X : Finset V := D.image Prod.fst ∪ D.image Prod.snd
  let small : Finset V → Finset V := fun S => {z ∈ S | #{z' ∈ S | prof H C z' = prof H C z} < h}
  let Pr : Finset (Finset (Finset V)) := (powersetCard 2 C).powerset
  have hsmall : ∀ S, #(small S) ≤ 2 ^ #C ^ 2 * h := by
    intro S
    refine (card_small_classes S (prof H C) Pr (fun z => mem_powerset.2 (filter_subset _ _))
      h).trans (Nat.mul_le_mul_right _ ?_)
    rw [card_powerset, card_powersetCard]
    exact Nat.pow_le_pow_right (by norm_num) (choose_le_pow' _ _)
  have hX : #X ≤ 2 * m := by
    have h3 := card_union_le (D.image Prod.fst) (D.image Prod.snd)
    have h4 : #(D.image Prod.fst) ≤ #D := card_image_le
    have h5 : #(D.image Prod.snd) ≤ #D := card_image_le
    change #(D.image Prod.fst ∪ D.image Prod.snd) ≤ _
    omega
  have hfull₁ : ∀ x ∈ Z₁ \ X, ∀ y ∈ Z₂, G.Adj x y := by
    intro x hx y hy
    by_contra hcon
    exact (mem_sdiff.1 hx).2 (mem_union_left _ (mem_image.2 ⟨(x, y), mem_filter.2
      ⟨mem_product.2 ⟨(mem_sdiff.1 hx).1, hy⟩, hcon⟩, rfl⟩))
  have hfull₂ : ∀ y ∈ Z₂ \ X, ∀ x ∈ Z₁, G.Adj y x := by
    intro y hy x hx
    by_contra hcon
    exact (mem_sdiff.1 hy).2 (mem_union_right _ (mem_image.2 ⟨(x, y), mem_filter.2
      ⟨mem_product.2 ⟨hx, (mem_sdiff.1 hy).1⟩, fun h => hcon h.symm⟩, rfl⟩))
  let Y₁ := (Z₁ \ X) \ small (Z₁ \ X)
  let Y₂ := (Z₂ \ X) \ small (Z₂ \ X)
  let C' := C ∪ X ∪ (small (Z₁ \ X) ∪ small (Z₂ \ X))
  have hs1 : small (Z₁ \ X) ⊆ Z₁ := (filter_subset _ _).trans sdiff_subset
  have hs2 : small (Z₂ \ X) ⊆ Z₂ := (filter_subset _ _).trans sdiff_subset
  have hC' : #C' ≤ #C + 2 * m + 2 * (2 ^ #C ^ 2 * h) := by
    have a1 := card_union_le (C ∪ X) (small (Z₁ \ X) ∪ small (Z₂ \ X))
    have a2 := card_union_le C X
    have a3 := card_union_le (small (Z₁ \ X)) (small (Z₂ \ X))
    have a4 := hsmall (Z₁ \ X)
    have a5 := hsmall (Z₂ \ X)
    change #(C ∪ X ∪ (small (Z₁ \ X) ∪ small (Z₂ \ X))) ≤ _
    omega
  have hCC : C ⊆ C' := subset_union_left.trans subset_union_left
  have y1 : Y₁ ⊆ Z₁ \ X := sdiff_subset
  have y2 : Y₂ ⊆ Z₂ \ X := sdiff_subset
  have P' : Sides G W C' Y₁ Y₂ := by
    refine ⟨P.sub.trans hCC, fun v => ?_, ?_, fun x hx y hy => ?_, fun x hx y hy => ?_,
      fun w hw y hy => P.adj w hw y fun h => hy (hCC h),
      fun x z y hh hz hy => P.two x z y hh (fun h => hz (hCC h)) fun h => hy (hCC h)⟩
    · have a1 := P.cover v
      have a2 := @hs1 v
      have a3 := @hs2 v
      have a4 : v ∈ Z₁ → v ∉ Z₂ := fun h => disjoint_left.1 P.disj h
      simp only [C', Y₁, Y₂, mem_union, mem_sdiff]
      tauto
    · exact disjoint_of_subset_left (y1.trans sdiff_subset)
        (disjoint_of_subset_right (y2.trans sdiff_subset) P.disj)
    · exact P.ind₁ x (mem_sdiff.1 (y1 hx)).1 y (mem_sdiff.1 (y1 hy)).1
    · exact P.ind₂ x (mem_sdiff.1 (y2 hx)).1 y (mem_sdiff.1 (y2 hy)).1
  -- the class of a remaining vertex
  let cls : Finset V → V → Finset V := fun S z => {z' ∈ S | prof H C z' = prof H C z}
  have hcls : ∀ S, ∀ z ∈ S \ small S, h ≤ #(cls S z) ∧ cls S z ⊆ S \ small S := by
    intro S z hz
    obtain ⟨hzS, hzs⟩ := mem_sdiff.1 hz
    have hbig : h ≤ #(cls S z) := by
      by_contra! hcon
      exact hzs (mem_filter.2 ⟨hzS, hcon⟩)
    refine ⟨hbig, fun z' hz' => ?_⟩
    obtain ⟨hz'S, he⟩ := mem_filter.1 hz'
    refine mem_sdiff.2 ⟨hz'S, fun h' => ?_⟩
    have := (mem_filter.1 h').2
    simp only [cls, he] at this hbig
    omega
  have hne : ∀ S : Finset V, 2 * m + 2 ^ #C ^ 2 * h < #S →
      ((S \ X) \ small (S \ X)).Nonempty := by
    intro S hS
    have a1 := le_card_sdiff X S
    have a2 := le_card_sdiff (small (S \ X)) (S \ X)
    have a3 := hsmall (S \ X)
    exact card_pos.1 (by omega)
  obtain ⟨u, hu, hmax₁⟩ := exists_max_image Y₁ (fun y => #(prof H C' y)) (hne Z₁ h1)
  obtain ⟨v, hv, hmax₂⟩ := exists_max_image Y₂ (fun y => #(prof H C' y)) (hne Z₂ h2)
  obtain ⟨b1, b2⟩ := hcls _ u hu
  obtain ⟨b3, b4⟩ := hcls _ v hv
  have hclone := P'.clone hfree hpos b2 b4
    (fun x hx y hy => hfull₁ x (y1 (b2 hx)) y (mem_sdiff.1 (y2 (b4 hy))).1) b1 b3
    (F₁ := prof H C' u) (F₂ := prof H C' v)
    (fun e he => mem_powersetCard.1 (mem_filter.1 he).1)
    (fun e he => mem_powersetCard.1 (mem_filter.1 he).1)
    (fun e he z hz => P.same_prof (mem_sdiff.1 (y1 hu)).1
      ((P.cover z).2 (.inl (mem_sdiff.1 (y1 (b2 hz))).1)) (hfull₁ z (y1 (b2 hz)))
      (mem_filter.1 hz).2 he)
    (fun e he z hz => P.symm.same_prof (mem_sdiff.1 (y2 hv)).1
      ((P.cover z).2 (.inr (mem_sdiff.1 (y2 (b4 hz))).1)) (hfull₂ z (y2 (b4 hz)))
      (mem_filter.1 hz).2 he)
  have h3 := P'.count
  have h4 : ∑ z ∈ Y₁, #(prof H C' z) ≤ #Y₁ * #(prof H C' u) := by
    rw [← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ hmax₁
  have h5 : ∑ z ∈ Y₂, #(prof H C' z) ≤ #Y₂ * #(prof H C' v) := by
    rw [← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ hmax₂
  have h6 := hclone #Y₁ #Y₂
  have h7 := P'.card
  rw [Nat.add_assoc] at h7
  rw [h7] at h6
  refine ⟨#C', #{h ∈ H | h ⊆ C'}, #(prof H C' u), #(prof H C' v), #Y₁, #Y₂, hC',
    card_inside_le_pow isTripleSystem_triangles C', card_prof_le H C' u, card_prof_le H C' v, h7,
    ?_, hclone⟩
  rw [Nat.mul_comm] at h4 h5
  rw [← hHdef] at h3 h6
  omega

end

end EdgeCriticalTreeTriples

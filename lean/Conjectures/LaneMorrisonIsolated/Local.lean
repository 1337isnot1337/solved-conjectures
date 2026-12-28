import Conjectures.LaneMorrisonIsolated.Defs
import Conjectures.LaneMorrisonIsolated.Repair
import Conjectures.YanPengSparsePerfection.LLL

/-!
# Avoiding rainbow connected sets with many edges

The local lemma is applied to the repaired random colouring of a graph `B`.  The bad events are
indexed by connected vertex sets of bounded size with many edges.
-/

namespace LaneMorrisonIsolated

open Finset Function SimpleGraph

/-! ## Independence of events on disjoint sets of coordinates -/

section Independence

variable {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]

/-- An event determined by the coordinates in `S` is independent of one determined by the
coordinates outside `S`. -/
lemma card_inter_mul_card (S : Finset I) (P Q : Finset (I → C))
    (hP : ∀ ω ω', (∀ i ∈ S, ω i = ω' i) → ω ∈ P → ω' ∈ P)
    (hQ : ∀ ω ω', (∀ i ∉ S, ω i = ω' i) → ω ∈ Q → ω' ∈ Q) :
    #(P ∩ Q) * #(univ : Finset (I → C)) ≤ #P * #Q := by
  rw [← card_product, ← card_product]
  let F : (I → C) × (I → C) → (I → C) × (I → C) := fun p =>
    (fun i => if i ∈ S then p.1 i else p.2 i, fun i => if i ∈ S then p.2 i else p.1 i)
  have hF : ∀ p, F (F p) = p := by
    intro p
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      by_cases h : i ∈ S <;> simp [F, h]
  refine card_le_card_of_injOn F ?_ (fun a _ b _ hab => by rw [← hF a, hab, hF])
  intro p hp
  simp only [coe_product, Set.mem_prod, mem_coe, mem_inter, mem_univ, and_true] at hp ⊢
  exact ⟨hP p.1 _ (fun i hi => by simp [F, hi]) hp.1,
    hQ p.1 _ (fun i hi => by simp [F, hi]) hp.2⟩

end Independence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Counting connected vertex sets -/

section Count

variable (B : SimpleGraph V) [DecidableRel B.Adj]

/-- Vertex sets grown from `v` in `i` steps by adding neighbours. -/
def grown (v : V) : ℕ → Finset (Finset V)
  | 0 => {{v}}
  | i + 1 => grown v i ∪
      (grown v i).biUnion fun Y => Y.biUnion fun y => (B.neighborFinset y).image (insert · Y)

lemma card_of_mem_grown (v : V) (i : ℕ) : ∀ Y ∈ grown B v i, #Y ≤ i + 1 := by
  induction i with
  | zero => simp [grown]
  | succ i ih =>
    intro Y hY
    rcases mem_union.1 hY with h | h
    · exact (ih Y h).trans (by omega)
    · obtain ⟨Z, hZ, h⟩ := mem_biUnion.1 h
      obtain ⟨y, -, h⟩ := mem_biUnion.1 h
      obtain ⟨u, -, rfl⟩ := mem_image.1 h
      exact (card_insert_le _ _).trans (Nat.add_le_add_right (ih Z hZ) 1)

lemma card_grown_le (v : V) {D k : ℕ} (hD : ∀ x, B.degree x ≤ D) (i : ℕ) (hi : i ≤ k) :
    #(grown B v i) ≤ (k * D + 1) ^ i := by
  induction i with
  | zero => simp [grown]
  | succ i ih =>
    have ih := ih (by omega)
    have h1 : #((grown B v i).biUnion fun Y => Y.biUnion fun y =>
        (B.neighborFinset y).image (insert · Y)) ≤ #(grown B v i) * (k * D) := by
      refine card_biUnion_le_card_mul _ _ _ fun Y hY => ?_
      refine (card_biUnion_le_card_mul _ _ D fun y _ => ?_).trans ?_
      · exact card_image_le.trans ((B.card_neighborFinset_eq_degree y).trans_le (hD y))
      · exact Nat.mul_le_mul_right _ ((card_of_mem_grown B v i Y hY).trans (by omega))
    calc #(grown B v (i + 1)) ≤ #(grown B v i) + #(grown B v i) * (k * D) :=
          (card_union_le _ _).trans (Nat.add_le_add_left h1 _)
      _ = #(grown B v i) * (k * D + 1) := by ring
      _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_right _ ih

variable {B}

lemma exists_grown {X : Finset V} (hX : (B.induce (X : Set V)).Connected) {v : V} (hv : v ∈ X)
    (i : ℕ) : ∃ Z ∈ grown B v i, Z ⊆ X ∧ v ∈ Z ∧ (Z = X ∨ i + 1 ≤ #Z) := by
  induction i with
  | zero => exact ⟨{v}, by simp [grown], by simpa using hv, by simp, Or.inr (by simp)⟩
  | succ i ih =>
    obtain ⟨Z, hZ, hZX, hvZ, h⟩ := ih
    by_cases hZe : Z = X
    · exact ⟨Z, mem_union_left _ hZ, hZX, hvZ, Or.inl hZe⟩
    have hcard := h.resolve_left hZe
    obtain ⟨x, hxX, hxZ⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hZX, hZe⟩)
    obtain ⟨p⟩ := hX.preconnected ⟨v, hv⟩ ⟨x, hxX⟩
    obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {y | (y : V) ∈ Z} hvZ hxZ
    have hadj : B.Adj d.fst d.snd := d.adj
    refine ⟨insert (d.snd : V) Z, ?_, insert_subset d.snd.2 hZX, mem_insert_of_mem hvZ, Or.inr ?_⟩
    · refine mem_union_right _ (mem_biUnion.2 ⟨Z, hZ, mem_biUnion.2 ⟨d.fst, hd1, ?_⟩⟩)
      exact mem_image_of_mem _ (by simpa using hadj)
    · rw [card_insert_of_notMem hd2]
      omega

/-- At most `(kD + 1) ^ k` connected sets of at most `k` vertices contain a given vertex. -/
lemma card_connected_le {D k : ℕ} (hD : ∀ x, B.degree x ≤ D) (v : V) (F : Finset (Finset V))
    (hF : ∀ X ∈ F, v ∈ X ∧ #X ≤ k ∧ (B.induce (X : Set V)).Connected) :
    #F ≤ (k * D + 1) ^ k := by
  refine (card_le_card fun X hX => ?_).trans (card_grown_le B v hD k le_rfl)
  obtain ⟨hv, hk, hc⟩ := hF X hX
  obtain ⟨Z, hZ, hZX, -, h | h⟩ := exists_grown hc hv k
  · exact h ▸ hZ
  · have := card_le_card hZX
    omega

end Count

/-! ## The conflict relation between edges -/

section Edges

variable (B : SimpleGraph V) [DecidableRel B.Adj]

/-- The edges of `B` which share a vertex with the edge `e`. -/
def nbEdges (e : Sym2 V) : Finset (Sym2 V) :=
  {f ∈ B.edgeFinset | f ≠ e ∧ e ∈ B.edgeFinset ∧ ∃ v ∈ e, v ∈ f}

/-- The edges of `B` inside `X`. -/
def edgesIn (X : Finset V) : Finset (Sym2 V) := {e ∈ B.edgeFinset | ∀ v ∈ e, v ∈ X}

/-- The edges of `B` with an endpoint in `X`. -/
def edgesAt (X : Finset V) : Finset (Sym2 V) := {e ∈ B.edgeFinset | ∃ v ∈ e, v ∈ X}

variable {B}

lemma nbEdges_symm (e f : Sym2 V) (h : f ∈ nbEdges B e) : e ∈ nbEdges B f := by
  simp only [nbEdges, mem_filter] at h ⊢
  exact ⟨h.2.2.1, h.2.1.symm, h.1, h.2.2.2.imp fun v hv => hv.symm⟩

lemma notMem_nbEdges (e : Sym2 V) : e ∉ nbEdges B e := by simp [nbEdges]

lemma card_nbEdges_le {D : ℕ} (hD : ∀ x, B.degree x ≤ D) (e : Sym2 V) :
    #(nbEdges B e) ≤ 2 * D := by
  induction e with
  | _ a b =>
  have hsub : nbEdges B s(a, b) ⊆ B.incidenceFinset a ∪ B.incidenceFinset b := by
    intro f hf
    simp only [nbEdges, mem_filter] at hf
    obtain ⟨hf, -, -, v, hv, hvf⟩ := hf
    rw [mem_edgeFinset] at hf
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact mem_union_left _ (by rw [mem_incidenceFinset]; exact ⟨hf, hvf⟩)
    · exact mem_union_right _ (by rw [mem_incidenceFinset]; exact ⟨hf, hvf⟩)
  have h := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_incidenceFinset_eq_degree, card_incidenceFinset_eq_degree] at h
  have := hD a
  have := hD b
  omega

lemma card_nbEdges_inter_le {X : Finset V} (e : Sym2 V) :
    #(nbEdges B e ∩ edgesIn B X) ≤ 2 * #X := by
  induction e with
  | _ a b =>
  have hsub : nbEdges B s(a, b) ∩ edgesIn B X ⊆
      X.image (fun x => s(a, x)) ∪ X.image (fun x => s(b, x)) := by
    intro f hf
    simp only [nbEdges, edgesIn, mem_inter, mem_filter] at hf
    obtain ⟨⟨-, -, -, v, hv, hvf⟩, -, hX⟩ := hf
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hvf
    have hw := hX w (Sym2.mem_mk_right _ _)
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact mem_union_left _ (mem_image_of_mem _ hw)
    · exact mem_union_right _ (mem_image_of_mem _ hw)
  have h := (card_le_card hsub).trans (card_union_le _ _)
  have h1 := card_image_le (s := X) (f := fun x => s(a, x))
  have h2 := card_image_le (s := X) (f := fun x => s(b, x))
  omega

lemma edgesIn_subset_edgesAt (X : Finset V) : edgesIn B X ⊆ edgesAt B X := by
  intro e he
  simp only [edgesIn, edgesAt, mem_filter] at he ⊢
  refine ⟨he.1, ?_⟩
  induction e with
  | _ a b => exact ⟨a, Sym2.mem_mk_left _ _, he.2 a (Sym2.mem_mk_left _ _)⟩

lemma nbEdges_subset_edgesAt {X : Finset V} {e : Sym2 V} (he : e ∈ edgesIn B X) :
    nbEdges B e ⊆ edgesAt B X := by
  intro f hf
  simp only [edgesIn, edgesAt, nbEdges, mem_filter] at he hf ⊢
  obtain ⟨hf, -, -, v, hv, hvf⟩ := hf
  exact ⟨hf, v, hvf, he.2 v hv⟩

lemma staysRainbow_congr {C : Type*} [DecidableEq C] {X : Finset V} {ω ω' : Sym2 V → C}
    (h : ∀ i ∈ edgesAt B X, ω i = ω' i) (hω : StaysRainbow (nbEdges B) (edgesIn B X) ω) :
    StaysRainbow (nbEdges B) (edgesIn B X) ω' := by
  intro e he f hf hne hc
  have h1 := h e (edgesIn_subset_edgesAt X he)
  have h2 := h f (edgesIn_subset_edgesAt X hf)
  refine (hω e he f hf hne (by rw [h1, h2, hc])).imp ?_ ?_
  · rintro ⟨i, hi, hc⟩
    exact ⟨i, hi, by rw [← h i (nbEdges_subset_edgesAt he hi), hc, h1]⟩
  · rintro ⟨i, hi, hc⟩
    exact ⟨i, hi, by rw [← h i (nbEdges_subset_edgesAt hf hi), hc, h2]⟩

/-- The repaired colouring: an edge with a conflict gets a colour of its own. -/
def repair {C : Type*} [DecidableEq C] (B : SimpleGraph V) [DecidableRel B.Adj]
    (ω : Sym2 V → C) (e : Sym2 V) : C ⊕ Sym2 V :=
  if ∃ i ∈ nbEdges B e, ω i = ω e then Sum.inr e else Sum.inl (ω e)

lemma isProper_repair {C : Type*} [DecidableEq C] (ω : Sym2 V → C) :
    IsProper B (repair B ω) := by
  intro u v w huv huw hvw h
  have hne : s(u, v) ≠ s(u, w) := fun h => hvw (Sym2.congr_right.1 h)
  unfold repair at h
  split_ifs at h with h1 h2
  · exact hne (Sum.inr_injective h)
  · refine h1 ⟨s(u, w), ?_, (Sum.inl_injective h).symm⟩
    simp only [nbEdges, mem_filter, mem_edgeFinset, mem_edgeSet]
    exact ⟨huw, hne.symm, huv, u, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩

lemma staysRainbow_of_injOn {C : Type*} [DecidableEq C] {ω : Sym2 V → C} {E : Finset (Sym2 V)}
    (h : Set.InjOn (repair B ω) E) : StaysRainbow (nbEdges B) E ω := by
  intro e he f hf hne hc
  by_contra hno
  rw [not_or] at hno
  exact hne (h he hf (by unfold repair; rw [ite_eq_right hno.1, ite_eq_right hno.2, hc]))

end Edges

/-- The local lemma for the repaired colouring.  If every set `X` in the family has probability at
most `p` of staying rainbow, some initial colouring destroys all of them. -/
theorem exists_repair {B : SimpleGraph V} [DecidableRel B.Adj] {N D k : ℕ} [NeZero N]
    (hD : ∀ x, B.degree x ≤ D) (F : Finset (Finset V))
    (hF : ∀ X ∈ F, #X ≤ k ∧ (B.induce (X : Set V)).Connected) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p * (k * (D + 1) * (k * D + 1) ^ k) ≤ 1 / 4) (hp1 : p ≤ 1 / 4)
    (hprob : ∀ X ∈ F, (#{ω : Sym2 V → Fin N | StaysRainbow (nbEdges B) (edgesIn B X) ω} : ℝ) ≤
      p * Fintype.card (Sym2 V → Fin N)) :
    ∃ ω : Sym2 V → Fin N, ∀ X ∈ F, ¬ StaysRainbow (nbEdges B) (edgesIn B X) ω := by
  let Ev : Finset V → Finset (Sym2 V → Fin N) :=
    fun X => {ω | StaysRainbow (nbEdges B) (edgesIn B X) ω}
  have key := YanPengSparsePerfection.lll (univ : Finset (Sym2 V → Fin N)) F Ev
    (fun X Y => ¬ Disjoint (edgesAt B X) (edgesAt B Y)) (fun _ => p)
    (card_pos.2 univ_nonempty) (fun X hX => by simpa [Ev] using hprob X hX) (fun _ _ => hp1)
    ?_ ?_
  · obtain ⟨ω, hω⟩ := key
    refine ⟨ω, fun X hX h => ?_⟩
    simp only [YanPengSparsePerfection.avoid, mem_filter] at hω
    exact hω.2 X hX (mem_filter.2 ⟨mem_univ _, h⟩)
  · intro X hX
    rw [sum_const, nsmul_eq_mul]
    have hsub : F.filter (fun Y => ¬ Disjoint (edgesAt B X) (edgesAt B Y)) ⊆
        (X.biUnion fun x => insert x (B.neighborFinset x)).biUnion fun y => {Y ∈ F | y ∈ Y} := by
      intro Y hY
      obtain ⟨hYF, hY⟩ := mem_filter.1 hY
      obtain ⟨e, he, he'⟩ := not_disjoint_iff.1 hY
      simp only [edgesAt, mem_filter, mem_edgeFinset] at he he'
      obtain ⟨heB, x, hxe, hxX⟩ := he
      obtain ⟨-, y, hye, hyY⟩ := he'
      refine mem_biUnion.2 ⟨y, mem_biUnion.2 ⟨x, hxX, ?_⟩, mem_filter.2 ⟨hYF, hyY⟩⟩
      obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hxe
      rcases Sym2.mem_iff.1 hye with rfl | rfl
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (by simpa using heB)
    have h1 : #(F.filter fun Y => ¬ Disjoint (edgesAt B X) (edgesAt B Y)) ≤
        k * (D + 1) * (k * D + 1) ^ k := by
      refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ _ fun y _ =>
        card_connected_le hD y _ fun Y hY => ?_).trans (Nat.mul_le_mul_right _ ?_))
      · obtain ⟨h1, h2⟩ := mem_filter.1 hY
        exact ⟨h2, hF Y h1⟩
      · refine (card_biUnion_le_card_mul _ _ (D + 1) fun x _ => ?_).trans
          (Nat.mul_le_mul_right _ (hF X hX).1)
        refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
        exact (B.card_neighborFinset_eq_degree x).trans_le (hD x)
    have h2 : (#(F.filter fun Y => ¬ Disjoint (edgesAt B X) (edgesAt B Y)) : ℝ) ≤
        k * (D + 1) * (k * D + 1) ^ k := by exact_mod_cast h1
    calc _ ≤ (k * (D + 1) * (k * D + 1) ^ k : ℝ) * p := mul_le_mul_of_nonneg_right h2 hp0
      _ ≤ 1 / 4 := by linarith
  · intro X _ S _ _ hS
    have h := card_inter_mul_card (edgesAt B X) (Ev X)
      (YanPengSparsePerfection.avoid univ Ev S) ?_ ?_
    · rw [inter_univ]
      exact_mod_cast h
    · intro ω ω' h hω
      rw [mem_filter] at hω ⊢
      exact ⟨mem_univ _, staysRainbow_congr h hω.2⟩
    · intro ω ω' h hω
      simp only [YanPengSparsePerfection.avoid, mem_filter, mem_univ, true_and, Ev] at hω ⊢
      intro Y hY hR
      refine hω Y hY (staysRainbow_congr (fun i hi => (h i fun hiX => ?_).symm) hR)
      exact disjoint_left.1 (not_not.1 (hS Y hY)) hiX hi

end LaneMorrisonIsolated

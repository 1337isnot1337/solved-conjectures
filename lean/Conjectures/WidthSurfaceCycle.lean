import Conjectures.WidthSurfaceTrail
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Cycles of the boundary graph are not contractible

Each edge of a one-face embedding is passed once in each direction. So a labeling of the boundary
graph by integers extends over the disk, whatever its values.
-/

namespace WidthSurface

/-- The walk through a sequence of vertices. -/
theorem exists_walk {α : Type*} (G : SimpleGraph α) (v : ℕ → α) (n : ℕ) : ∀ m b, b = m + n →
    (∀ i, m ≤ i → i < b → G.Adj (v i) (v (i + 1))) →
    ∃ p : G.Walk (v m) (v b), p.length = n ∧ p.support = (List.range' m (n + 1)).map v ∧
      p.edges = (List.range' m n).map fun i => s(v i, v (i + 1)) := by
  induction n with
  | zero => rintro m b rfl _; exact ⟨.nil, rfl, by simp, by simp⟩
  | succ n ih =>
    intro m b hb h
    obtain ⟨p, p1, p2, p3⟩ := ih (m + 1) b (by omega) fun i hi hb => h i (by omega) hb
    refine ⟨.cons (h m le_rfl (by omega)) p, by simp [p1], ?_, ?_⟩
    · rw [SimpleGraph.Walk.support_cons, p2, List.range'_succ (n := n + 1)]; rfl
    · rw [SimpleGraph.Walk.edges_cons, p3, List.range'_succ (n := n)]; rfl

theorem lab_cons {α Γ : Type*} [Group Γ] {G : SimpleGraph α} (φ : α → α → Γ) {a b c : α}
    (h : G.Adj a b) (p : G.Walk b c) : Triangulation.lab φ (SimpleGraph.Walk.cons h p).support =
      φ a b * Triangulation.lab φ p.support := by
  cases p <;> simp [Triangulation.lab]

theorem lab_one {α Γ : Type*} [Group Γ] (φ : α → α → Γ) (v : ℕ → α) (n : ℕ) : ∀ m,
    (∀ i, m ≤ i → i < m + n → φ (v i) (v (i + 1)) = 1) →
    Triangulation.lab φ ((List.range' m (n + 1)).map v) = 1 := by
  induction n with
  | zero => intro m _; rfl
  | succ n ih =>
    intro m h
    have := ih (m + 1) fun i hi hb => h i (by omega) (by omega)
    rw [List.range'_succ (n := n)] at this
    rw [List.range'_succ (n := n + 1), List.range'_succ (n := n)]
    simp only [List.map_cons, Triangulation.lab] at this ⊢
    rw [h m le_rfl (by omega), one_mul]
    exact this

namespace Wall

variable {V : Type*} {L : ℤ} (W : Wall V L)

open Classical in
/-- Values on the hexagon that are compatible with the gluing give a flat labeling. -/
theorem exists_flat (η : ℤ × ℤ → ℤ)
    (H : ∀ i j, 0 ≤ i → i < 6 * L → 0 ≤ j → j < 6 * L → W.w i = W.w (j + 1) →
      W.w (i + 1) = W.w j → η (per L (i + 1)) - η (per L i) = η (per L j) - η (per L (j + 1))) :
    ∃ φ : W.Vert → W.Vert → Multiplicative ℤ, W.surface.Flat φ ∧
      ∀ p u (h : Flag L p u), φ ⟨W.pt p, _, h.2.1, rfl⟩ ⟨W.pt (p + u), _, h.2.2.1, rfl⟩ =
        Multiplicative.ofAdd (η (p + u) - η p) := by
  have hL := W.three
  let D : V ⊕ (ℤ × ℤ) → V ⊕ (ℤ × ℤ) → ℤ := fun a b =>
    if h : ∃ f : (ℤ × ℤ) × (ℤ × ℤ), Flag L f.1 f.2 ∧ W.pt f.1 = a ∧ W.pt (f.1 + f.2) = b then
      η (h.choose.1 + h.choose.2) - η h.choose.1 else 0
  have hD : ∀ p u, Flag L p u → D (W.pt p) (W.pt (p + u)) = η (p + u) - η p := by
    intro p u h
    have h' : ∃ f : (ℤ × ℤ) × (ℤ × ℤ), Flag L f.1 f.2 ∧ W.pt f.1 = W.pt p ∧
        W.pt (f.1 + f.2) = W.pt (p + u) := ⟨(p, u), h, rfl, rfl⟩
    have hs := h'.choose_spec
    obtain ⟨e1, e2⟩ := W.flag_unique hs.1 h hs.2.1 hs.2.2
    simp only [D, dite_eq_left h']
    rw [e1, e2]
  -- values in both directions of an edge
  have hB : ∀ p u, Flag L p u → D (W.pt (p + u)) (W.pt p) = η p - η (p + u) := by
    intro p u h
    have e0 : p + u + -u = p := by abel
    rcases flag_or (by omega) h.1.neg h.2.2.1 (by rw [e0]; exact h.2.1) with h' | ⟨i, i0, i1, e1, e2⟩
    · have := hD _ _ h'
      rwa [e0] at this
    · rw [e0] at e2
      rw [e1, e2, W.pt_per i0 i1, W.pt_per' (by omega) (by omega)]
      obtain ⟨j, j0, j1, j2, j3⟩ := (Edge.symm W ⟨i, rfl, rfl⟩ : W.Edge _ _).rep
      have h1 := hD _ _ (flag_dir j0 j1)
      rw [← per_succ j0 j1, W.pt_per j0 j1, W.pt_per' (by omega) (by omega), j2, j3] at h1
      rw [h1]
      have := H i j i0 i1 j0 j1 j3.symm j2.symm
      omega
  refine ⟨fun a b => Multiplicative.ofAdd (D a.1 b.1), ⟨?_, ?_⟩, fun p u h => ?_⟩
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, p, u, hf, h1, h2, -⟩
    simp only at h1 h2
    subst h1 h2
    rw [← ofAdd_add]
    simp only [hD p u hf, hB p u hf]
    rw [sub_add_sub_cancel, sub_self, ofAdd_zero]
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨p, u, hf, h1, h2, h3⟩
    simp only at h1 h2 h3
    subst h1 h2 h3
    obtain ⟨n1, n2, n3⟩ := hf.next
    obtain ⟨m1, m2, m3⟩ := n1.next
    have e1 := hD _ _ hf
    have e2 := hD _ _ n1
    rw [n2] at e2 m1 m2
    have e4 : p + rot u + rot (rot (rot (rot u))) = p := by
      rw [← n2, rot_three, rot_rot]; abel
    have e3 := hB _ _ m1
    rw [e4] at e3
    rw [← ofAdd_add]
    simp only [e1, e2, e3]
    congr 1
    ring
  · simp only [hD p u h]

/-- A cycle of the boundary graph gives a noncontractible cycle of the surface. -/
theorem width_upper {r : ℕ} (hr : 3 ≤ r) (f : ℕ → V) (h0 : f r = f 0)
    (hf : ∀ i < r, W.Edge (f i) (f (i + 1))) (inj : ∀ i < r, ∀ j < r, f i = f j → i = j) :
    ∃ (v : W.Vert) (w : W.surface.graph.Walk v v), w.IsCycle ∧ w.length = r ∧
      ¬ W.surface.Contractible w := by
  have hL := W.three
  obtain ⟨k, k0, k1, k2, k3⟩ := (hf 0 (by omega)).rep
  obtain ⟨l, l0, l1, l2, l3⟩ := (hf 0 (by omega)).symm.rep
  -- the function counting passages of the first edge
  let S : ℤ → ℤ := fun i => (if k < i then 1 else 0) - (if l < i then 1 else 0)
  have hS : ∃ η : ℤ × ℤ → ℤ, ∀ i, 0 ≤ i → i < 6 * L → η (per L i) = S i := by
    classical
    refine ⟨fun p => if h : ∃ i, 0 ≤ i ∧ i < 6 * L ∧ per L i = p then S h.choose else 0, ?_⟩
    intro i i0 i1
    have h : ∃ j, 0 ≤ j ∧ j < 6 * L ∧ per L j = per L i := ⟨i, i0, i1, rfl⟩
    have hs := h.choose_spec
    simp only [dite_eq_left h]
    rw [per_inj hs.1 hs.2.1 i0 i1 hs.2.2]
  obtain ⟨η, hη⟩ := hS
  rw [zero_add] at k3 l2
  have hη' : ∀ i, 0 ≤ i → i ≤ 6 * L → η (per L i) = S i := by
    intro i i0 i1
    rcases eq_or_lt_of_le i1 with rfl | i1
    · rw [per_last L (by omega), hη 0 le_rfl (by omega)]
      simp only [S]
      split_ifs <;> omega
    · exact hη i i0 i1
  -- the change along a perimeter step
  have hχ : ∀ i, 0 ≤ i → i < 6 * L → η (per L (i + 1)) - η (per L i) =
      (if i = k then 1 else 0) - (if i = l then 1 else 0) := by
    intro i i0 i1
    rw [hη' _ (by omega) (by omega), hη' _ i0 (by omega)]
    simp only [S]
    split_ifs <;> omega
  have kk : ∀ i, 0 ≤ i → i < 6 * L → W.w i = f 0 → W.w (i + 1) = f 1 → i = k :=
    fun i i0 i1 a b => W.inj i0 i1 k0 k1 (a.trans k2.symm) (b.trans k3.symm)
  have ll : ∀ i, 0 ≤ i → i < 6 * L → W.w i = f 1 → W.w (i + 1) = f 0 → i = l :=
    fun i i0 i1 a b => W.inj i0 i1 l0 l1 (a.trans l2.symm) (b.trans l3.symm)
  obtain ⟨φ, hφ, hval⟩ := W.exists_flat η (by
    intro i j i0 i1 j0 j1 a b
    have e1 := hχ i i0 i1
    have e2 := hχ j j0 j1
    have c1 : i = k ↔ j = l :=
      ⟨fun h => ll j j0 j1 (by rw [← b, h, k3]) (by rw [← a, h, k2]),
        fun h => kk i i0 i1 (by rw [a, h, l3]) (by rw [b, h, l2])⟩
    have c2 : i = l ↔ j = k :=
      ⟨fun h => kk j j0 j1 (by rw [← b, h, l3]) (by rw [← a, h, l2]),
        fun h => ll i i0 i1 (by rw [a, h, k3]) (by rw [b, h, k2])⟩
    simp only [c1, c2] at e1
    omega)
  have hv : ∀ i, ∃ x : W.Vert, i ≤ r → x.1 = .inl (f i) := by
    intro i
    by_cases hi : i ≤ r
    · have : ∃ j, 0 ≤ j ∧ j < 6 * L ∧ W.w j = f i := by
        rcases eq_or_lt_of_le hi with rfl | hi
        · rw [h0]; exact ⟨k, k0, k1, k2⟩
        · obtain ⟨j, j0, j1, j2, -⟩ := (hf i hi).rep
          exact ⟨j, j0, j1, j2⟩
      obtain ⟨j, j0, j1, j2⟩ := this
      exact ⟨⟨_, per L j, (per_rim j0 j1).1, by rw [W.pt_per j0 j1, j2]⟩, fun _ => rfl⟩
    · exact ⟨⟨W.pt 0, 0, by simp [Hex]; omega, rfl⟩, fun h => absurd h hi⟩
  choose v hv1 using hv
  have hadj : ∀ i < r, W.surface.graph.Adj (v i) (v (i + 1)) := by
    intro i hi
    change W.Ad (v i).1 (v (i + 1)).1
    rw [hv1 i (by omega), hv1 (i + 1) (by omega)]
    exact (hf i hi).ad
  have hinj : ∀ i < r, ∀ j < r, v i = v j → i = j := by
    intro i hi j hj h
    refine inj i hi j hj (Sum.inl_injective (β := ℤ × ℤ) ?_)
    rw [← hv1 i (by omega), ← hv1 j (by omega), h]
  have hvr : v r = v 0 := Subtype.ext (by rw [hv1 r le_rfl, hv1 0 (by omega), h0])
  -- labels of the steps
  have hlab : ∀ i < r, φ (v i) (v (i + 1)) = Multiplicative.ofAdd (if i = 0 then 1 else 0) := by
    intro i hi
    obtain ⟨j, j0, j1, j2, j3⟩ := (hf i hi).rep
    have hF := flag_dir (L := L) j0 j1
    have e1 : (⟨W.pt (per L j), _, hF.2.1, rfl⟩ : W.Vert) = v i :=
      Subtype.ext (by simp only; rw [hv1 i (by omega), W.pt_per j0 j1, j2])
    have e2 : (⟨W.pt (per L j + dir L j), _, hF.2.2.1, rfl⟩ : W.Vert) = v (i + 1) :=
      Subtype.ext (by
        simp only
        rw [hv1 (i + 1) (by omega), ← per_succ j0 j1, W.pt_per' (by omega) (by omega), j3])
    have := hval _ _ hF
    rw [e1, e2, ← per_succ j0 j1, hχ j j0 j1] at this
    rw [this]
    congr 1
    have c1 : j = k ↔ i = 0 := by
      constructor
      · intro h; exact inj i hi 0 (by omega) (by rw [← j2, h, k2])
      · rintro rfl; exact kk j j0 j1 j2 j3
    have c2 : j ≠ l := by
      intro h
      have a : f i = f 1 := by rw [← j2, h, l2]
      have a := inj i hi 1 (by omega) a
      subst a
      have b : f 2 = f 0 := by rw [← l3, ← h, j3]
      have := inj 2 (by omega) 0 (by omega) b
      omega
    simp [c1, c2]
  obtain ⟨p, p1, p2, p3⟩ := exists_walk W.surface.graph v (r - 1) 1 r (by omega)
    fun i _ hi => hadj i hi
  rw [show r - 1 + 1 = r by omega] at p2
  have hinj' : ∀ i j, 1 ≤ i → i ≤ r → 1 ≤ j → j ≤ r → v i = v j → i = j := by
    intro i j i0 i1 j0 j1 h
    rcases eq_or_lt_of_le i1 with rfl | i1 <;> rcases eq_or_lt_of_le j1 with rfl | j1
    · rfl
    · rw [hvr] at h; have := hinj 0 (by omega) j j1 h; omega
    · rw [hvr] at h; have := hinj i i1 0 (by omega) h; omega
    · exact hinj i i1 j j1 h
  have ha := hadj 0 (by omega)
  have hl := hlab 0 (by omega)
  rw [zero_add, ← hvr] at ha hl
  refine ⟨v r, .cons ha p, ?_, by simp [p1]; omega, fun hc => ?_⟩
  · rw [SimpleGraph.Walk.cons_isCycle_iff]
    constructor
    · rw [SimpleGraph.Walk.isPath_def, p2]
      refine List.Nodup.map_on ?_ List.nodup_range'
      intro i hi j hj h
      rw [List.mem_range'_1] at hi hj
      exact hinj' i j hi.1 (by omega) hj.1 (by omega) h
    · rw [p3]
      intro h
      obtain ⟨i, hi, e⟩ := List.mem_map.1 h
      rw [List.mem_range'_1] at hi
      rcases Sym2.eq_iff.1 e with ⟨a, _⟩ | ⟨a, b⟩
      · have := hinj' i r hi.1 (by omega) (by omega) le_rfl a; omega
      · have := hinj' i 1 hi.1 (by omega) le_rfl (by omega) a
        have := hinj' (i + 1) r (by omega) (by omega) (by omega) le_rfl b
        omega
  · have h1 := hc.lab_eq hφ
    have h2 := lab_one φ v (r - 1) 1 fun i hi hb => by
      rw [hlab i (by omega), ite_eq_right (by omega)]; rfl
    rw [show r - 1 + 1 = r by omega, ← p2] at h2
    have : Triangulation.lab φ (SimpleGraph.Walk.cons ha p).support =
        φ (v r) (v 1) * Triangulation.lab φ p.support := lab_cons φ ha p
    rw [this, h2, hl, mul_one] at h1
    exact absurd (Multiplicative.ofAdd.injective h1) (by decide)

end Wall
end WidthSurface

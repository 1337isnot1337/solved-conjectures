import Conjectures.LeastPlanarUniversal.Structure
import Conjectures.ProductStructureSizeOfH.Planar

/-!
# The faces of a partial tube (last part of Lemma 3(1))

A drawing in the sphere is described here by a rotation system of genus zero, as in the module
`ProductStructureSizeOfH.Planar`. The boundary walks of the faces are the cycles of the face permutation
on the darts.

`faces_partialTube`: in every rotation system of genus zero of a partial tube, one face is bounded by the
rim, and all other faces are triangles.

The proof counts faces and does not use Whitney's theorem. By Euler's formula all faces but one are
triangles, and the last face has four edges. An edge of the rim lies in only one triangle of the graph, so
it is on the boundary of the last face.
-/

namespace LeastPlanarUniversal

open SimpleGraph Finset Equiv ProductStructureSizeOfH

variable {s : ℕ → Fin 4} {n : ℕ}

/-- Two neighbouring rim vertices have only one common neighbour. -/
lemma common_nbr_unique (s : ℕ → Fin 4) (n : ℕ) : ∀ (i : Fin 4) (x y : ℕ), x < 5 + n → y < 5 + n →
    (tube s).Adj (rim s n i) x → (tube s).Adj (rim s n (i + 1)) x →
    (tube s).Adj (rim s n i) y → (tube s).Adj (rim s n (i + 1)) y → x = y := by
  induction n with
  | zero =>
    intro i x y hx hy h1 h2 h3 h4
    have key : ∀ (i : Fin 4) (x y : Fin 5), wheelAdj i x = true → wheelAdj (i + 1 : Fin 4) x = true →
        wheelAdj i y = true → wheelAdj (i + 1 : Fin 4) y = true → x = y := by decide +kernel
    have hi : (i : ℕ) < 5 := by omega
    have hi' : ((i + 1 : Fin 4) : ℕ) < 5 := by omega
    exact congrArg Fin.val (key i ⟨x, hx⟩ ⟨y, hy⟩ ((wheelAdj_iff hi hx).1 h1) ((wheelAdj_iff hi' hx).1 h2)
      ((wheelAdj_iff hi hy).1 h3) ((wheelAdj_iff hi' hy).1 h4))
  | succ n ih =>
    -- a common neighbour of the new vertex and one of its neighbours on the new rim is the old rim vertex
    have new : ∀ j, (j = s n + 1 ∨ j = s n + 3) → ∀ x, x < 5 + (n + 1) → (tube s).Adj (5 + n) x →
        (tube s).Adj (rim s n j) x → x = rim s n (s n) := by
      intro j hj x hx h1 h2
      have hx' : x < 5 + n := by
        have := h1.ne
        omega
      obtain ⟨l, hl, rfl⟩ := (adj_new_iff hx').1 h1
      have hlj : l ≠ j := fun h => h2.ne (by rw [h])
      have hl2 : l ≠ j + 2 := fun h => not_adj_opposite s n j (h ▸ h2)
      rw [show l = s n by omega]
    intro i x y hx hy h1 h2 h3 h4
    by_cases hi : i = s n
    · rw [hi, rim_succ_self] at h1 h3
      rw [hi, rim_succ_of_ne (by omega)] at h2 h4
      rw [new _ (.inl rfl) x hx h1 h2, new _ (.inl rfl) y hy h3 h4]
    by_cases hi' : i + 1 = s n
    · rw [hi', rim_succ_self] at h2 h4
      rw [rim_succ_of_ne hi] at h1 h3
      rw [new i (.inr (by omega)) x hx h2 h1, new i (.inr (by omega)) y hy h4 h3]
    · rw [rim_succ_of_ne hi] at h1 h3
      rw [rim_succ_of_ne hi'] at h2 h4
      -- the new vertex is not adjacent to the vertex opposite to it
      have old : ∀ x, x < 5 + (n + 1) → (tube s).Adj (rim s n i) x → (tube s).Adj (rim s n (i + 1)) x →
          x < 5 + n := by
        intro x hx h1 h2
        by_contra hx'
        obtain rfl : x = 5 + n := by omega
        obtain ⟨l, hl, h⟩ := (adj_new_iff (rim_lt s n i)).1 h1.symm
        obtain ⟨l', hl', h'⟩ := (adj_new_iff (rim_lt s n (i + 1))).1 h2.symm
        have := rim_injective s n h
        have := rim_injective s n h'
        omega
      exact ih i x y (old x hx h1 h2) (old y hy h3 h4) h1 h2 h3 h4

/-- Every vertex has a neighbour outside two given ones. -/
lemma exists_third_nbr {x y z : ℕ} (hy : y < 5 + n) (hyx : y ≠ x) (hyz : y ≠ z) :
    ∃ u < 5 + n, u ≠ x ∧ u ≠ z ∧ (tube s).Adj y u := by
  have h := ((KrillMinorClass.connected_iff_cut _ _).1 (connected_without s n {x, z} card_le_two)).2 {y}
    ⟨y, ⟨hy, by simp [hyx, hyz]⟩, rfl⟩ (by
      obtain ⟨u, hu, hu'⟩ : ∃ u ∈ range 5, u ∉ ({x, y, z} : Finset ℕ) := by
        by_contra! hcon
        have h1 := card_le_card (s := range 5) (t := {x, y, z}) hcon
        have h2 := card_le_three (a := x) (b := y) (c := z)
        rw [card_range] at h1
        omega
      simp only [mem_insert, mem_singleton, not_or, mem_range] at hu hu'
      exact ⟨u, ⟨by omega, by simp [hu'.1, hu'.2.2]⟩, hu'.2.1⟩)
  obtain ⟨a, -, rfl, u, hu, -, hau⟩ := h
  have := hu.2
  simp only [mem_insert, mem_singleton, not_or] at this
  exact ⟨u, hu.1, this.1, this.2, hau⟩

lemma connected_partialTube (s : ℕ → Fin 4) (n : ℕ) : (partialTube s n).Connected := by
  have h := connected_image_on (G := partialTube s n) (f := id)
    ((connected_partialTube_compl s n).2 ∅ (by simp)) fun _ _ _ _ h => h
  have e : (id '' {x : Fin (5 + n) | x ∉ (∅ : Finset (Fin (5 + n)))}) = Set.univ := by simp
  rw [e] at h
  exact (induceUnivIso _).connected_iff.1 h

/-- If a permutation exchanges `a` and `b`, then the cycle of `a` has no other elements. -/
lemma eq_or_eq_of_sameCycle {α : Type*} [Finite α] {f : Perm α} {a b c : α} (h1 : f a = b) (h2 : f b = a)
    (h : f.SameCycle a c) : c = a ∨ c = b := by
  obtain ⟨i, -, rfl⟩ := h.exists_pow_eq'
  induction i with
  | zero => exact .inl rfl
  | succ i ih =>
    rw [pow_succ', Perm.mul_apply]
    rcases ih ⟨i, by simp⟩ with h | h <;> rw [h]
    exacts [.inr h1, .inl h2]

section

variable (R : RotationSystem (partialTube s n))

lemma face_face_ne (d : (partialTube s n).Dart) : R.face (R.face d) ≠ d := by
  intro h
  have h1 := (R.of_face_face h).2
  have h2 : (univ : Finset (Fin (5 + n))) ⊆ {d.fst, d.snd} := fun v _ => by
    have := h1 v ((connected_partialTube s n).preconnected _ _)
    simpa using this
  have h3 := card_le_card h2
  have h4 := card_le_two (a := d.fst) (b := d.snd)
  rw [card_univ, Fintype.card_fin] at h3
  omega

/-- The two darts of a rim edge are not both on triangular faces. -/
lemma not_both_triangles {d : (partialTube s n).Dart} {i : Fin 4}
    (hd : s(d.fst.1, d.snd.1) = s(rim s n i, rim s n (i + 1))) (h1 : R.face (R.face (R.face d)) = d)
    (h2 : R.face (R.face (R.face d.symm)) = d.symm) : False := by
  -- the third vertex of a triangular face
  have third : ∀ e : (partialTube s n).Dart, R.face (R.face (R.face e)) = e →
      (partialTube s n).Adj e.fst (R.face e).snd ∧ (partialTube s n).Adj e.snd (R.face e).snd ∧
        (R.face (R.face e)).fst = (R.face e).snd ∧ (R.face (R.face e)).snd = e.fst := by
    intro e he
    have e1 := R.face_fst e
    have e2 := R.face_fst (R.face e)
    have e3 := R.face_fst (R.face (R.face e))
    rw [he] at e3
    refine ⟨?_, e1 ▸ (R.face e).adj, e2, e3.symm⟩
    rw [← e2, e3]
    exact (R.face (R.face e)).adj.symm
  obtain ⟨a1, a2, a3, a4⟩ := third d h1
  obtain ⟨b1, b2, b3, b4⟩ := third d.symm h2
  have hz : (R.face d).snd = (R.face d.symm).snd := by
    refine Fin.ext ?_
    rcases Sym2.eq_iff.1 hd with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact common_nbr_unique s n i _ _ (Fin.is_lt _) (Fin.is_lt _) (h ▸ a1) (h' ▸ a2) (h ▸ b2) (h' ▸ b1)
    · exact common_nbr_unique s n i _ _ (Fin.is_lt _) (Fin.is_lt _) (h' ▸ a2) (h ▸ a1) (h' ▸ b1) (h ▸ b2)
  -- the rotation at the end of `d` exchanges two darts
  have r1 : R.next d.symm = R.face d := rfl
  have r2 : R.next (R.face d) = d.symm := by
    have h3 : R.face d = (R.face (R.face d.symm)).symm := by
      refine Dart.ext _ _ (Prod.ext ?_ ?_)
      · exact (R.face_fst d).trans b4.symm
      · exact hz.trans b3.symm
    rw [h3]
    exact h2
  obtain ⟨u, hu, hu1, hu2, hadj⟩ := exists_third_nbr (s := s) (n := n) (x := d.fst.1) (y := d.snd.1)
    (z := (R.face d).snd.1) d.snd.2 (fun h => d.adj.ne (Fin.ext h.symm)) (fun h => a2.ne (Fin.ext h))
  let c : (partialTube s n).Dart := ⟨(d.snd, ⟨u, hu⟩), hadj⟩
  have : Finite (partialTube s n).Dart := by classical exact Finite.of_fintype _
  rcases eq_or_eq_of_sameCycle r1 r2 ((R.sameCycle_iff d.symm c).2 rfl) with h | h
  · exact hu1 (congrArg (fun e : (partialTube s n).Dart => e.snd.1) h)
  · exact hu2 (congrArg (fun e : (partialTube s n).Dart => e.snd.1) h)

/-- At most four darts are not on triangular faces, if the genus is zero. -/
lemma card_not_triangle (hR : Nat.card (Fin (5 + n)) + R.numFaces =
      Nat.card (partialTube s n).edgeSet + 2 * Nat.card (partialTube s n).ConnectedComponent) :
    Nat.card {d // R.face (R.face (R.face d)) ≠ d} ≤ 4 := by
  classical
  have hconn := connected_partialTube s n
  have hE := card_edges_partialTube s n
  have hC : Nat.card (partialTube s n).ConnectedComponent = 1 := by
    have := hconn.preconnected.subsingleton_connectedComponent
    have := hconn.nonempty
    exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨connectedComponentMk _ (Classical.arbitrary _)⟩⟩
  have hI : Nat.card {v // ∀ w, ¬ (partialTube s n).Adj v w} = 0 := by
    have : IsEmpty {v // ∀ w, ¬ (partialTube s n).Adj v w} := ⟨fun ⟨v, hv⟩ => by
      obtain ⟨u, hu, -, -, h⟩ := exists_third_nbr (s := s) (n := n) (x := v.1 + 1) (z := v.1 + 1) v.2
        (by omega) (by omega)
      exact hv ⟨u, hu⟩ h⟩
    exact Nat.card_of_isEmpty
  have hD : Fintype.card (partialTube s n).Dart = 2 * Nat.card (partialTube s n).edgeSet := by
    rw [dart_card_eq_twice_card_edges, Nat.card_eq_fintype_card, ← edgeFinset_card]
  let π : (partialTube s n).Dart → Quotient (Perm.SameCycle.setoid R.face) := Quotient.mk _
  have hπ : ∀ d, π (R.face d) = π d := fun d =>
    Quotient.sound (Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl _ d))
  let N : Finset (partialTube s n).Dart := univ.filter fun d => R.face (R.face (R.face d)) ≠ d
  have n1 : ∀ d, R.face d ≠ d := R.face_ne
  have n2 := face_face_ne R
  -- the count for one face
  have key : ∀ q, (N.filter fun d => π d = q).card + 12 ≤ 4 * (univ.filter fun d => π d = q).card := by
    intro q
    have hle : (N.filter fun d => π d = q).card ≤ (univ.filter fun d => π d = q).card :=
      card_le_card (filter_subset_filter _ (subset_univ _))
    by_cases h : ∃ d ∈ N, π d = q
    · obtain ⟨d, hd, rfl⟩ := h
      have hd : R.face (R.face (R.face d)) ≠ d := (mem_filter.1 hd).2
      have h4 : ({d, R.face d, R.face (R.face d), R.face (R.face (R.face d))} : Finset _).card = 4 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp only [mem_singleton]; exact (n1 _).symm
        · simp only [mem_insert, mem_singleton, not_or]; exact ⟨(n1 _).symm, (n2 _).symm⟩
        · simp only [mem_insert, mem_singleton, not_or]
          exact ⟨(n1 _).symm, (n2 _).symm, hd.symm⟩
      have h5 := card_le_card (s := {d, R.face d, R.face (R.face d), R.face (R.face (R.face d))})
        (t := univ.filter fun e => π e = π d) (by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> simp [hπ])
      omega
    · have h0 : (N.filter fun d => π d = q).card = 0 :=
        card_eq_zero.2 (filter_eq_empty_iff.2 fun d hd hq => h ⟨d, hd, hq⟩)
      obtain ⟨d, rfl⟩ : ∃ d, π d = q := Quotient.exists_rep q
      have h3 : ({d, R.face d, R.face (R.face d)} : Finset _).card = 3 :=
        card_eq_three.2 ⟨_, _, _, (n1 _).symm, (n2 _).symm, (n1 _).symm, rfl⟩
      have h5 := card_le_card (s := {d, R.face d, R.face (R.face d)})
        (t := univ.filter fun e => π e = π d) (by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> simp [hπ])
      omega
  have h1 := sum_le_sum fun q (_ : q ∈ (univ : Finset (Quotient (Perm.SameCycle.setoid R.face)))) => key q
  rw [sum_add_distrib, ← mul_sum, ← card_eq_sum_card_fiberwise (by simp),
    ← card_eq_sum_card_fiberwise (by simp), sum_const, card_univ, card_univ, hD, smul_eq_mul] at h1
  have h2 : Nat.card {d // R.face (R.face (R.face d)) ≠ d} = N.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [RotationSystem.numFaces, hI, hC, Nat.card_fin, Nat.card_eq_fintype_card (α := Quotient _)] at hR
  rw [h2]
  omega

/-- **Lemma 3(1), the faces.** Let `R` be a rotation system of genus zero of a partial tube. There are
four darts `d 0, d 1, d 2, d 3`, one on each edge of the rim, that form the boundary walk of one face, and
all other darts are on faces whose boundary walk has length three. -/
theorem faces_partialTube (hR : Nat.card (Fin (5 + n)) + R.numFaces =
      Nat.card (partialTube s n).edgeSet + 2 * Nat.card (partialTube s n).ConnectedComponent) :
    ∃ d : Fin 4 → (partialTube s n).Dart,
      (∀ i, s((d i).fst.1, (d i).snd.1) = s(rim s n i, rim s n (i + 1))) ∧
      ((∀ i, R.face (d i) = d (i + 1)) ∨ ∀ i, R.face (d (i + 1)) = d i) ∧
      ∀ e, (∀ i, e ≠ d i) → R.face (R.face (R.face e)) = e := by
  classical
  let N : Finset (partialTube s n).Dart := univ.filter fun d => R.face (R.face (R.face d)) ≠ d
  have hN : N.card ≤ 4 := by
    have := card_not_triangle R hR
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
  have hd : ∀ i, ∃ d ∈ N, s(d.fst.1, d.snd.1) = s(rim s n i, rim s n (i + 1)) := by
    intro i
    let e : (partialTube s n).Dart := ⟨(⟨_, rim_lt s n i⟩, ⟨_, rim_lt s n (i + 1)⟩), rim_adj s n i⟩
    by_contra! hcon
    refine not_both_triangles R (d := e) (i := i) rfl ?_ ?_
    · by_contra h; exact hcon e (mem_filter.2 ⟨mem_univ _, h⟩) rfl
    · by_contra h; exact hcon e.symm (mem_filter.2 ⟨mem_univ _, h⟩) Sym2.eq_swap
  choose d hdN hd using hd
  have hr := rim_injective s n
  have hinj : Function.Injective d := by
    intro i j hij
    have h := (hd i).symm.trans ((congrArg (fun e : (partialTube s n).Dart => s(e.fst.1, e.snd.1)) hij).trans
      (hd j))
    rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, h'⟩
    · exact hr h
    · have := hr h
      have := hr h'
      omega
  have hNd : N = univ.image d := by
    refine (eq_of_subset_of_card_le (fun e he => ?_) ?_).symm
    · obtain ⟨i, -, rfl⟩ := mem_image.1 he
      exact hdN i
    · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
      exact hN
  have hface : ∀ i, ∃ j, R.face (d i) = d j := by
    intro i
    have h : R.face (d i) ∈ N := by
      refine mem_filter.2 ⟨mem_univ _, fun h => ?_⟩
      exact (mem_filter.1 (hdN i)).2 (R.face.injective h)
    rw [hNd] at h
    obtain ⟨j, -, hj⟩ := mem_image.1 h
    exact ⟨j, hj.symm⟩
  let fw : Fin 4 → Prop := fun i => (d i).fst.1 = rim s n i ∧ (d i).snd.1 = rim s n (i + 1)
  let bw : Fin 4 → Prop := fun i => (d i).fst.1 = rim s n (i + 1) ∧ (d i).snd.1 = rim s n i
  have hor : ∀ i, fw i ∨ bw i := fun i => Sym2.eq_iff.1 (hd i)
  have hfst : ∀ {i j}, R.face (d i) = d j → (d j).fst.1 = (d i).snd.1 := fun {i j} h => by
    rw [← h, R.face_fst]
  have hself : ∀ i, R.face (d i) ≠ d i := fun i => R.face_ne _
  have h1 : ∀ i, fw i → fw (i + 1) ∧ R.face (d i) = d (i + 1) := by
    intro i hi
    obtain ⟨j, hj⟩ := hface i
    have h := hfst hj
    rw [hi.2] at h
    rcases hor j with hj' | hj'
    · obtain rfl : j = i + 1 := hr (hj'.1.symm.trans h)
      exact ⟨hj', hj⟩
    · have := hr (hj'.1.symm.trans h)
      obtain rfl : j = i := by omega
      exact absurd hj (hself j)
  have h2 : ∀ i, bw (i + 1) → bw i ∧ R.face (d (i + 1)) = d i := by
    intro i hi
    obtain ⟨j, hj⟩ := hface (i + 1)
    have h := hfst hj
    rw [hi.2] at h
    rcases hor j with hj' | hj'
    · obtain rfl : j = i + 1 := hr (hj'.1.symm.trans h)
      exact absurd hj (hself _)
    · have := hr (hj'.1.symm.trans h)
      obtain rfl : j = i := by omega
      exact ⟨hj', hj⟩
  refine ⟨d, hd, ?_, fun e he => ?_⟩
  · rcases hor 0 with h | h
    · have k1 := (h1 0 h).1
      have k2 := (h1 1 k1).1
      have k3 := (h1 2 k2).1
      refine .inl fun i => ?_
      fin_cases i
      exacts [(h1 0 h).2, (h1 1 k1).2, (h1 2 k2).2, (h1 3 k3).2]
    · have k3 := (h2 3 h).1
      have k2 := (h2 2 k3).1
      have k1 := (h2 1 k2).1
      refine .inr fun i => ?_
      fin_cases i
      exacts [(h2 0 k1).2, (h2 1 k2).2, (h2 2 k3).2, (h2 3 h).2]
  · by_contra h
    have : e ∈ N := mem_filter.2 ⟨mem_univ _, h⟩
    rw [hNd] at this
    obtain ⟨i, -, hi⟩ := mem_image.1 this
    exact he i hi.symm

end

end LeastPlanarUniversal

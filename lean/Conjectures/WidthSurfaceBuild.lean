import Conjectures.WidthSurfaceBase
import Conjectures.WidthSurfaceRing

/-!
# The boundary walk of a given graph
-/

namespace WidthSurface

open List

section
variable {X : Type*} {W : List (X × X)} {f g : ℕ → X} {m n : ℕ} {z : X}

theorem torus_head {d : X × X} (h : W.head? = some d) : (torus W f m g n).head? = some d := by
  rw [torus, List.head?_append, h]; rfl

theorem torus_last (hn : 0 < n) (g0 : g 0 = z) : (torus W f m g n).getLast? = some (g 1, z) := by
  simp only [torus, List.getLast?_append, last_bw g hn, g0, Option.some_or]

theorem torus_split (hm : 0 < m) (f0 : f 0 = z) :
    ∃ T, torus W f m g n = W ++ T ∧ T.head? = some (z, f 1) ∧ T.length = 2 * m + 2 * n := by
  refine ⟨_, rfl, ?_, ?_⟩
  · rw [List.head?_append, head_fw f hm, f0]; rfl
  · simp only [List.length_append, length_fw, length_bw]; omega

end

/-- The word after the edges between hubs have been added. -/
theorem exists_net {r N s : ℕ} (h3 : 3 ≤ r) (hr : r ≤ s) (hs : 6 ≤ s) (P : List (Pt × Pt))
    (hP : ∀ p ∈ P, Hub N s p.1 ∧ Hub N s p.2 ∧ p.1 ≠ (0, 0) ∧ p.2 ≠ (0, 0) ∧ p.1 ≠ p.2)
    (hN : P.Pairwise fun p q => p ≠ q ∧ p.swap ≠ q) :
    ∃ C W t, Net r (Hub N s) (0, 0) P C W t (P.length + 1) 4 ∧ ∃ c ∈ C, ∃ c' ∈ C,
      c.1 0 = (0, 0) ∧ c'.1 0 = (0, 0) ∧ Cyc W (c'.1 1, (0, 0)) ((0, 0), c.1 1) := by
  induction P with
  | nil =>
    refine ⟨_, _, _, net_base hr hs h3 le_rfl, _, .inr ⟨0, Nat.zero_le _, rfl⟩, _, .inl rfl,
      ?_, rfl, ?_⟩
    · simp [rim]
    · have hM : 1 * s ≤ (N + 1) * s := Nat.mul_le_mul_right s (by omega)
      have e0 : rim N s 0 = (0, 0) := by simp [rim]
      have eM : rim N s ((N + 1) * s) = (0, 0) := by simp [rim]
      have := (@cyc_torus Pt [] (rim N s) (pth (0, 0) (0, 0) 1 r) ((N + 1) * s) r (0, 0) _ _
        (by omega) (by omega) e0 eM rfl (pth_last _ _ _ (by omega)) (.inr ⟨rfl, rfl, rfl⟩)
        (pth (0, 0) (0, 0) 1 r 1, (0, 0)) ((0, 0), rim N s 1)).2 (by simp)
      simpa using this
  | cons p P ih =>
    rw [List.pairwise_cons] at hN
    obtain ⟨C, W, t, h, c, hc, c', hc', e1, e2, e3⟩ :=
      ih (fun q hq => hP q (List.mem_cons_of_mem _ hq)) hN.2
    obtain ⟨p1, p2, p3, p4, p5⟩ := hP p List.mem_cons_self
    have hh : ¬ Has P p.1 p.2 := by
      rintro (hq | hq)
      · exact (hN.1 _ hq).1 rfl
      · exact (hN.1 _ hq).2 rfl
    obtain ⟨W', h', keep⟩ := h.ear p1 p2 p3 p4 p5 hh (n := s) hr hs
    exact ⟨_, W', _, h', c, .inr hc, c', .inr hc', e1, e2, keep e3⟩

/-- `j` pieces of length `L`, each of which starts and ends at the base point. -/
structure Stage (r : ℕ) (H : Pt → Prop) (P : List (Pt × Pt)) (L : ℕ) (C : Set ((ℕ → Pt) × ℕ))
    (W : List (Pt × Pt)) (t g v j : ℕ) : Prop where
  net : Net r H (0, 0) P C W t g v
  len : W.length = j * L
  head : ∃ c ∈ C, c.1 0 = (0, 0) ∧ W.head? = some ((0, 0), c.1 1)
  last : ∃ c ∈ C, c.1 0 = (0, 0) ∧ W.getLast? = some (c.1 1, (0, 0))
  split : ∀ i, 0 < i → i < j → ∃ A B, W = A ++ B ∧ A.length = i * L ∧
    (∃ c ∈ C, c.1 0 = (0, 0) ∧ B.head? = some ((0, 0), c.1 1)) ∧
    ∃ c ∈ C, c.1 0 = (0, 0) ∧ A.getLast? = some (c.1 1, (0, 0))

theorem Stage.next {r : ℕ} {H : Pt → Prop} {P : List (Pt × Pt)} {L : ℕ}
    {C : Set ((ℕ → Pt) × ℕ)} {W : List (Pt × Pt)} {t g v j : ℕ} (h : Stage r H P L C W t g v j)
    {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (rm : r ≤ m) (rn : r ≤ n) (hL : L = 2 * m + 2 * n) :
    ∃ C' W', C ⊆ C' ∧ W ⊆ W' ∧ Stage r H P L C' W' (t + 2) (g + 1) (v + 4) (j + 1) := by
  obtain ⟨c, hc, c0, c1⟩ := h.head
  obtain ⟨d, hd, d0, d1⟩ := h.last
  have hs : C ⊆ insert (pth (0, 0) (0, 0) (t + 1) n, n)
      (insert (pth (0, 0) (0, 0) t m, m) C) :=
    (Set.subset_insert _ _).trans (Set.subset_insert _ _)
  obtain ⟨T, hT, T1, T2⟩ := torus_split (W := W) (f := pth (0, 0) (0, 0) t m)
    (g := pth (0, 0) (0, 0) (t + 1) n) (n := n) (by omega : 0 < m) rfl
  refine ⟨_, _, hs, fun _ hd => mem_torus.2 (.inl hd), h.net.torus c1 d1 hm hn rm rn, ?_, ⟨c, hs hc, c0, torus_head c1⟩,
    ⟨_, .inl rfl, rfl, torus_last (by omega) rfl⟩, ?_⟩
  · rw [length_torus, h.len, Nat.add_mul j 1 L]; omega
  · intro i i0 i1
    rcases (by omega : i < j ∨ i = j) with hi | rfl
    · obtain ⟨A, B, hW, hA, ⟨a, ha, a0, a1⟩, b, hb, b0, b1⟩ := h.split i i0 hi
      refine ⟨A, B ++ T, by rw [hT, hW, List.append_assoc], hA, ⟨a, hs ha, a0, ?_⟩,
        b, hs hb, b0, b1⟩
      rw [List.head?_append, a1]; rfl
    · exact ⟨W, T, hT, h.len, ⟨_, .inr (.inl rfl), rfl, T1⟩, d, hs hd, d0, d1⟩

section
variable {W : List (Pt × Pt)} {L : ℤ} (h : (W.length : ℤ) = 6 * L) (hL : 3 ≤ L)

theorem dart_split {A B : List (Pt × Pt)} {a b : Pt × Pt} (hW : W = A ++ B)
    (hB : B.head? = some b) (hA : A.getLast? = some a) :
    dart W L h hL A.length = b ∧ dart W L h hL (A.length - 1) = a := by
  subst hW
  rw [List.head?_eq_getElem?, List.getElem?_eq_some_iff] at hB
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_some_iff] at hA
  obtain ⟨b0, rfl⟩ := hB
  obtain ⟨a0, rfl⟩ := hA
  rw [List.length_append] at h
  constructor
  · rw [dart_eq _ hL A.length (by rw [List.length_append]; omega)
      (Int.emod_eq_of_lt (by omega) (by push_cast at h; omega)), List.getElem_append_right le_rfl]
    simp
  · rw [dart_eq _ hL (A.length - 1) (by rw [List.length_append]; omega) (by
      rw [Int.emod_eq_of_lt (by omega) (by push_cast at h; omega)]; omega),
      List.getElem_append_left (by omega)]

theorem dart_wrap {a b : Pt × Pt} (hB : W.head? = some b) (hA : W.getLast? = some a) :
    dart W L h hL 0 = b ∧ dart W L h hL (0 - 1) = a := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_some_iff] at hB
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_some_iff] at hA
  obtain ⟨b0, rfl⟩ := hB
  obtain ⟨a0, rfl⟩ := hA
  constructor
  · exact dart_eq _ hL 0 b0 (by simp)
  · refine dart_eq _ hL _ a0 ?_
    rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    omega

end

/-- The boundary walk of a graph with edges `P`. -/
theorem exists_word {r N s : ℕ} (h3 : 3 ≤ r) (hr : r ≤ s) (hs : 6 ≤ s) (P : List (Pt × Pt))
    (hP : ∀ p ∈ P, Hub N s p.1 ∧ Hub N s p.2 ∧ p.1 ≠ (0, 0) ∧ p.2 ≠ (0, 0) ∧ p.1 ≠ p.2)
    (hN : P.Pairwise fun p q => p ≠ q ∧ p.swap ≠ q) :
    ∃ (C : Set ((ℕ → Pt) × ℕ)) (W : List (Pt × Pt)) (t n : ℕ),
      Net r (Hub N s) (0, 0) P C W t (P.length + 7) 28 ∧ r ≤ n + 1 ∧
      ∃ (hU : (W.length : ℤ) = 6 * ((n : ℤ) + 1)) (hL : 3 ≤ (n : ℤ) + 1),
        (∀ i, Corner ((n : ℤ) + 1) i → ∃ c ∈ C, ∃ c' ∈ C, c.1 0 = (0, 0) ∧ c'.1 0 = (0, 0) ∧
          dart W _ hU hL i = ((0, 0), c.1 1) ∧ dart W _ hU hL (i - 1) = (c'.1 1, (0, 0))) ∧
        ∃ c ∈ C, c.1 0 = (0, 0) ∧ c.1 c.2 = (0, 0) ∧ c.2 = r ∧
          ∀ i < r, (c.1 i, c.1 (i + 1)) ∈ W := by
  obtain ⟨C, W, t, h, c, hc, c', hc', e1, e2, e3⟩ := exists_net h3 hr hs P hP hN
  obtain ⟨W₀, hW, w1, w2⟩ := e3.cut
  have h0 := h.rot hW
  obtain ⟨M, hM⟩ : ∃ M, W₀.length = 2 * M :=
    ⟨(W₀.map Prod.fst).toFinset.card + 2 * (P.length + 1) - 1, by have := h0.count; omega⟩
  let L := 2 * M + 4 * r
  have s1 : Stage r (Hub N s) P L (insert (pth (0, 0) (0, 0) (t + 1) r, r)
      (insert (pth (0, 0) (0, 0) t r, r) C)) (torus W₀ (pth (0, 0) (0, 0) t r) r
      (pth (0, 0) (0, 0) (t + 1) r) r) (t + 2) (P.length + 1 + 1) (4 + 4) 1 := by
    have hs : C ⊆ insert (pth (0, 0) (0, 0) (t + 1) r, r)
        (insert (pth (0, 0) (0, 0) t r, r) C) :=
      (Set.subset_insert _ _).trans (Set.subset_insert _ _)
    refine ⟨h0.torus w1 w2 h3 h3 le_rfl le_rfl, ?_, ⟨c, hs hc, e1, torus_head w1⟩,
      ⟨_, .inl rfl, rfl, torus_last (by omega) rfl⟩, fun i i0 i1 => by omega⟩
    rw [length_torus, hM]; omega
  have hl : L = 2 * r + 2 * (M + r) := by omega
  obtain ⟨C2, W2, k2, l2, s2⟩ := s1.next h3 (by omega : 3 ≤ M + r) le_rfl (by omega) hl
  obtain ⟨C3, W3, k3, l3, s3⟩ := s2.next h3 (by omega : 3 ≤ M + r) le_rfl (by omega) hl
  obtain ⟨C4, W4, k4, l4, s4⟩ := s3.next h3 (by omega : 3 ≤ M + r) le_rfl (by omega) hl
  obtain ⟨C5, W5, k5, l5, s5⟩ := s4.next h3 (by omega : 3 ≤ M + r) le_rfl (by omega) hl
  obtain ⟨C6, W6, k6, l6, s6⟩ := s5.next h3 (by omega : 3 ≤ M + r) le_rfl (by omega) hl
  have hn : L = (L - 1) + 1 := by omega
  have hU : (W6.length : ℤ) = 6 * (((L - 1 : ℕ) : ℤ) + 1) := by rw [s6.len]; push_cast; omega
  have hL : 3 ≤ ((L - 1 : ℕ) : ℤ) + 1 := by omega
  refine ⟨C6, W6, _, L - 1, s6.net, by omega, hU, hL, ?_, ?_⟩
  · have key : ∀ j : ℕ, 0 < j → j < 6 → ∀ i : ℤ, i = j * (((L - 1 : ℕ) : ℤ) + 1) →
        ∃ c ∈ C6, ∃ c' ∈ C6, c.1 0 = (0, 0) ∧ c'.1 0 = (0, 0) ∧
          dart W6 _ hU hL i = ((0, 0), c.1 1) ∧ dart W6 _ hU hL (i - 1) = (c'.1 1, (0, 0)) := by
      intro j j0 j1 i hi
      obtain ⟨A, B, hW, hA, ⟨a, ha, a0, a1⟩, b, hb, b0, b1⟩ := s6.split j j0 j1
      have hi' : i = A.length := by
        rw [hi, hA]; push_cast; congr 1; omega
      rw [hi']
      exact ⟨a, ha, b, hb, a0, b0, dart_split hU hL hW a1 b1⟩
    intro i hi
    rcases hi with hi | hi | hi | hi | hi | hi
    · obtain ⟨a, ha, a0, a1⟩ := s6.head
      obtain ⟨b, hb, b0, b1⟩ := s6.last
      rw [hi]
      exact ⟨a, ha, b, hb, a0, b0, dart_wrap hU hL a1 b1⟩
    · exact key 1 (by omega) (by omega) i (by rw [hi]; simp)
    · exact key 2 (by omega) (by omega) i (by rw [hi]; simp)
    · exact key 3 (by omega) (by omega) i (by rw [hi]; simp)
    · exact key 4 (by omega) (by omega) i (by rw [hi]; simp)
    · exact key 5 (by omega) (by omega) i (by rw [hi]; simp)
  · exact ⟨(pth (0, 0) (0, 0) t r, r), k6 (k5 (k4 (k3 (k2 (.inr (.inl rfl)))))), rfl,
      pth_last _ _ _ (by omega), rfl, fun i hi => l6 (l5 (l4 (l3 (l2 (mem_torus.2
        (.inr (.inl (.inl ⟨i, hi, rfl⟩))))))))⟩

end WidthSurface

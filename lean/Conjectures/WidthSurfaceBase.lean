import Conjectures.WidthSurfaceNet

/-!
# The first pair of loops and the last ones

The first loop runs through all hubs. Later pairs of loops are attached at the base point.
-/

namespace WidthSurface

open List

section
variable {X : Type*} {W : List (X × X)} {f g : ℕ → X} {m n : ℕ} {z : X}

theorem torus_fst (hf : Loop W z f m) (hg : Loop W z g n) :
    ((torus W f m g n).map Prod.fst).Perm (W.map Prod.fst ++ (z :: z :: z :: z ::
      ((inn f m ++ inn f m) ++ (inn g n ++ inn g n)))) := by
  classical
  have m3 := hf.three
  have n3 := hg.three
  have b1 := bw_fst (f := f) (n := m) (by omega)
  have b2 := bw_fst (f := g) (n := n) (by omega)
  rw [List.perm_iff_count]
  intro d
  have b1 := b1.count_eq d
  have b2 := b2.count_eq d
  simp only [torus, List.map_append, fw_fst (show 0 < m by omega), fw_fst (show 0 < n by omega),
    List.count_append, List.count_cons, hf.zero, hf.last, hg.zero, hg.last] at b1 b2 ⊢
  omega

theorem loop_new (hf : Loop W z f m) : ∀ w ∈ inn f m, w ∉ W.map Prod.fst := by
  intro w hw hw'
  obtain ⟨i, i0, i1, rfl⟩ := mem_inn.1 hw
  obtain ⟨⟨b, c⟩, hd, e⟩ := List.mem_map.1 hw'
  simp only at e
  subst e
  exact hf.new i0 i1 hd

theorem loop_ne (hf : Loop W z f m) : z ∉ inn f m := by
  intro hz
  obtain ⟨i, i0, i1, e⟩ := mem_inn.1 hz
  exact hf.ne i0 i1 e.symm

end

namespace Net

variable {r : ℕ} {H : Pt → Prop} {z : Pt} {P : List (Pt × Pt)} {C : Set ((ℕ → Pt) × ℕ)}
  {W : List (Pt × Pt)} {t g v : ℕ}

/-- Attach a pair of loops at the base point. -/
theorem torus (h : Net r H z P C W t g v) {x y : Pt} (hy : W.head? = some (z, y))
    (hx : W.getLast? = some (x, z)) {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (rm : r ≤ m) (rn : r ≤ n) :
    Net r H z P (insert (pth z z (t + 1) n, n) (insert (pth z z t m, m) C))
      (WidthSurface.torus W (pth z z t m) m (pth z z (t + 1) n) n) (t + 2) (g + 1) (v + 4) := by
  have hp := h.pos
  have hf := h.loop (t' := t) (n := m) le_rfl hm
  have hg := h.loop (t' := t + 1) (n := n) (by omega) hn
  have ni : ∀ {t' l i}, t ≤ t' → 0 < i → i < l → ¬ H (pth z z t' l i) := by
    intro t' l i ht i0 i1 hi
    have := h.hubId hi
    rw [pth_inner z z t' i0 i1] at this
    simp only at this; omega
  have fg : ∀ {i j}, 0 < i → i < m → 0 < j → j < n → pth z z t m i ≠ pth z z (t + 1) n j := by
    intro i j i0 i1 j0 j1 e
    rw [pth_inner z z t i0 i1, pth_inner z z (t + 1) j0 j1] at e
    have := congrArg Prod.fst e
    simp only at this; omega
  have hE : Ends W z (pth z z t m) (pth z z (t + 1) n) x y := .inl ⟨hy, hx⟩
  have new := @cyc_torus Pt W (pth z z t m) (pth z z (t + 1) n) m n z x y (by omega) (by omega)
    hf.zero hf.last hg.zero hg.last hE
  have cx : Cyc W (x, z) (z, y) := .inr ⟨hx, hy⟩
  have hW := torus_fst hf hg
  have C1 := h.chains.insert hp h.hubId h.pathId h.base h.base rm (by omega : 0 < m)
  have id1 : ∀ {c}, c ∈ insert (pth z z t m, m) C → ∀ {i}, 0 < i → i < c.2 →
      (c.1 i).1 < t + 1 := by
    rintro c (rfl | hc) i i0 i1
    · simp only [pth_inner z z t i0 i1]; omega
    · exact (h.pathId hc i0 i1).trans (Nat.lt_succ_self t)
  refine ⟨h.ring.torus hf hg fg hE, C1.insert (by omega) h.hubId id1 h.base h.base rn (by omega),
    ?_, ?_, by omega, h.hubId, ?_, h.base, ?_, fun hd => mem_torus.2 (.inl (h.done hd)), h.ends,
    ?_, ?_, ?_, ?_, ?_⟩
  · rintro c (rfl | rfl | hc)
    · exact hn
    · exact hm
    · exact h.three hc
  · rintro c (rfl | rfl | hc) hz
    · exact (hz.elim (fun k => k hg.zero) fun k => k hg.last).elim
    · exact (hz.elim (fun k => k hf.zero) fun k => k hf.last).elim
    · exact h.six hc hz
  · rintro c (rfl | hc) i i0 i1
    · simp only [pth_inner z z (t + 1) i0 i1]; omega
    · exact (id1 hc i0 i1).trans (Nat.lt_succ_self _)
  · intro a b hd
    rcases mem_torus.1 hd with hd | (⟨i, hi, e⟩ | ⟨i, hi, e⟩) | ⟨i, hi, e⟩ | ⟨i, hi, e⟩
    · exact (h.dart hd).mono id ((Set.subset_insert _ _).trans (Set.subset_insert _ _))
    · exact .inr ⟨_, .inr (.inl rfl), i, hi, .inl ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩⟩
    · exact .inr ⟨_, .inr (.inl rfl), i, hi, .inr ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩⟩
    · exact .inr ⟨_, .inl rfl, i, hi, .inl ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩⟩
    · exact .inr ⟨_, .inl rfl, i, hi, .inr ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩⟩
  · have hz : z ∈ W.map Prod.fst := List.mem_map.2 ⟨(z, y), List.mem_of_head? hy, rfl⟩
    have hd : ∀ w ∈ inn (pth z z t m) m ++ inn (pth z z (t + 1) n) n, w ∉ W.map Prod.fst := by
      intro w hw
      rcases List.mem_append.1 hw with hw | hw
      · exact loop_new hf w hw
      · exact loop_new hg w hw
    have hI : (inn (pth z z t m) m ++ inn (pth z z (t + 1) n) n).Nodup := by
      rw [List.nodup_append]
      refine ⟨nodup_inn hf.toFresh, nodup_inn hg.toFresh, ?_⟩
      intro a ha b hb e
      obtain ⟨i, i0, i1, rfl⟩ := mem_inn.1 ha
      obtain ⟨j, j0, j1, rfl⟩ := mem_inn.1 hb
      exact fg i0 i1 j0 j1 e
    have c1 := card_new hI hd (R := (WidthSurface.torus W (pth z z t m) m (pth z z (t + 1) n)
      n).map Prod.fst) (by
        intro w
        rw [hW.mem_iff]
        simp only [List.mem_append, List.mem_cons]
        constructor
        · rintro (hw | rfl | rfl | rfl | rfl | (hw | hw) | hw | hw)
          · exact .inl hw
          · exact .inl hz
          · exact .inl hz
          · exact .inl hz
          · exact .inl hz
          · exact .inr (.inl hw)
          · exact .inr (.inl hw)
          · exact .inr (.inr hw)
          · exact .inr (.inr hw)
        · rintro (hw | hw | hw)
          · exact .inl hw
          · exact .inr (.inr (.inr (.inr (.inr (.inl (.inl hw))))))
          · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl hw)))))))
    have c2 := h.count
    rw [c1, length_torus, List.length_append, length_inn, length_inn]
    omega
  · intro u hu uz
    obtain ⟨a, b, hc, hb⟩ := h.free hu uz
    refine ⟨a, b, new.2 (.inl ?_), hb⟩
    rcases hc with hc | ⟨_, h2⟩
    · exact hc
    · rw [hy] at h2; cases h2; exact absurd rfl uz
  · intro a w b hc
    rcases new.1 hc with hc | (⟨i, hi, e, e'⟩ | ⟨i, hi, e, e'⟩) |
      (⟨i, hi, e, e'⟩ | ⟨i, hi, e, e'⟩) | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩
    · exact h.corner (.inl hc)
    all_goals cases e; cases e'; rintro ⟨e1, e2⟩
    · rcases Nat.eq_zero_or_pos i with rfl | i0
      · exact ni le_rfl (i := 2) (by omega) (by omega) e2
      · exact ni le_rfl i0 (by omega) e1
    · rcases Nat.eq_zero_or_pos i with rfl | i0
      · exact ni le_rfl (i := 2) (by omega) (by omega) e1
      · exact ni le_rfl i0 (by omega) e2
    · rcases Nat.eq_zero_or_pos i with rfl | i0
      · exact ni (t' := t + 1) (by omega) (i := 2) (by omega) (by omega) e2
      · exact ni (t' := t + 1) (by omega) i0 (by omega) e1
    · rcases Nat.eq_zero_or_pos i with rfl | i0
      · exact ni (t' := t + 1) (by omega) (i := 2) (by omega) (by omega) e1
      · exact ni (t' := t + 1) (by omega) i0 (by omega) e2
    · exact ni (t' := t + 1) (by omega) (by omega) (by omega) e2
    · exact ni le_rfl (by omega) (by omega) e2
    · exact ni (t' := t + 1) (by omega) (by omega) (by omega) e2
    · exact ni le_rfl (by omega) (by omega) e2
    · exact ni (t' := t + 1) (by omega) (by omega) (by omega) e1
  · intro w wz
    obtain ⟨e1, e2⟩ := h.visit w wz
    have hc := hW.count_eq w
    simp only [List.count_append, List.count_cons, beq_iff_eq, ite_eq_right wz.symm] at hc
    rw [hc]
    have a1 := List.nodup_iff_count_le_one.1 (nodup_inn hf.toFresh) w
    have a2 := List.nodup_iff_count_le_one.1 (nodup_inn hg.toFresh) w
    refine ⟨?_, ?_⟩
    · rw [Nat.even_iff] at e1 ⊢; omega
    · by_cases i1 : w ∈ inn (pth z z t m) m
      · have i2 : w ∉ inn (pth z z (t + 1) n) n := by
          intro i2
          obtain ⟨p, p0, p1, rfl⟩ := mem_inn.1 i1
          obtain ⟨q, q0, q1, e⟩ := mem_inn.1 i2
          exact fg p0 p1 q0 q1 e
        rw [List.count_eq_zero_of_not_mem (loop_new hf w i1), List.count_eq_zero_of_not_mem i2]
        omega
      · rw [List.count_eq_zero_of_not_mem i1]
        by_cases i2 : w ∈ inn (pth z z (t + 1) n) n
        · rw [List.count_eq_zero_of_not_mem (loop_new hg w i2)]
          omega
        · rw [List.count_eq_zero_of_not_mem i2]
          omega
  · have hc := hW.count_eq z
    simp only [List.count_append, List.count_cons, beq_self_eq_true, ite_true,
      List.count_eq_zero_of_not_mem (loop_ne hf), List.count_eq_zero_of_not_mem (loop_ne hg),
      h.visitBase] at hc
    rw [hc]

end Net

/-! ### The start -/

/-- The hubs are the multiples of `s` on the first loop. -/
def Hub (N s : ℕ) (x : Pt) : Prop := ∃ j ≤ N, x = (0, j * s)

/-- The first loop. -/
def rim (N s i : ℕ) : Pt := (0, i % ((N + 1) * s))

theorem hub_iff {N s i : ℕ} (hs : 0 < s) (hi : i < (N + 1) * s) :
    Hub N s (0, i) ↔ i % s = 0 := by
  constructor
  · rintro ⟨j, _, e⟩
    have e := congrArg Prod.snd e
    simp only at e
    rw [e]; exact Nat.mul_mod_left j s
  · intro h
    refine ⟨i / s, ?_, ?_⟩
    · have := (Nat.div_lt_iff_lt_mul hs).2 hi
      omega
    · rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)]

theorem hub_rim {N s i : ℕ} (hs : 0 < s) : Hub N s (rim N s i) ↔ i % s = 0 := by
  have hM : 0 < (N + 1) * s := Nat.mul_pos (Nat.succ_pos N) hs
  rw [rim, hub_iff hs (Nat.mod_lt _ hM), Nat.mod_mul_left_mod]

theorem mul_add_mod {j s i : ℕ} (h : i < s) : (j * s + i) % s = i := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h]

/-- The first boundary walk. -/
theorem net_base {r N s n : ℕ} (hr : r ≤ s) (hs : 6 ≤ s) (hn : 3 ≤ n) (rn : r ≤ n) :
    Net r (Hub N s) (0, 0) []
      (insert (pth (0, 0) (0, 0) 1 n, n) {c | ∃ j ≤ N, c = (fun i => rim N s (j * s + i), s)})
      (torus [] (rim N s) ((N + 1) * s) (pth (0, 0) (0, 0) 1 n) n) 2 1 4 := by
  obtain ⟨M, hM⟩ : ∃ M, M = (N + 1) * s := ⟨_, rfl⟩
  have hsM : s ≤ M := by rw [hM]; exact Nat.le_mul_of_pos_left s (Nat.succ_pos N)
  have hid : ∀ {x}, Hub N s x → x.1 = 0 := by rintro x ⟨j, _, rfl⟩; rfl
  have hb : Hub N s (0, 0) := ⟨0, Nat.zero_le _, by simp⟩
  have rlt : ∀ {i}, i < M → rim N s i = (0, i) := by
    intro i hi; rw [rim, ← hM, Nat.mod_eq_of_lt hi]
  have rM : rim N s M = (0, 0) := by rw [rim, ← hM, Nat.mod_self]
  have hE : Ring ([] : List (Pt × Pt)) := by
    refine ⟨List.nodup_nil, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Cyc, Next]
  have hf : Loop ([] : List (Pt × Pt)) (0, 0) (rim N s) M := by
    refine ⟨⟨by omega, ?_, by simp⟩, by omega, rlt (by omega), rM⟩
    intro i j hi hj h1 h2 e
    rw [rlt h2] at e
    rcases (by omega : j = M ∨ j < M) with rfl | h3
    · rw [rM] at e; have := congrArg Prod.snd e; simp only at this; omega
    · rw [rlt h3] at e; exact congrArg Prod.snd e
  have hg : Loop ([] : List (Pt × Pt)) (0, 0) (pth (0, 0) (0, 0) 1 n) n := by
    refine ⟨⟨by omega, ?_, by simp⟩, hn, rfl, pth_last _ _ _ (by omega)⟩
    intro i j hi hj h1 h2 e
    rw [pth_inner _ _ _ h1 h2] at e
    rcases (by omega : j = 0 ∨ j = n ∨ (0 < j ∧ j < n)) with rfl | rfl | ⟨h3, h4⟩
    · rw [pth_zero] at e; simp at e
    · rw [pth_last _ _ _ (by omega)] at e; simp at e
    · rw [pth_inner _ _ _ h3 h4] at e; exact congrArg Prod.snd e
  have fg : ∀ {i j}, 0 < i → i < M → 0 < j → j < n →
      rim N s i ≠ pth (0, 0) (0, 0) 1 n j := by
    intro i j _ i1 j0 j1 e
    rw [rlt i1, pth_inner _ _ _ j0 j1] at e
    simp at e
  have hE' : Ends ([] : List (Pt × Pt)) (0, 0) (rim N s) (pth (0, 0) (0, 0) 1 n)
    (pth (0, 0) (0, 0) 1 n 1) (rim N s 1) := .inr ⟨rfl, rfl, rfl⟩
  have new := @cyc_torus Pt [] (rim N s) (pth (0, 0) (0, 0) 1 n) M n (0, 0) _ _ (by omega)
    (by omega) hf.zero hf.last hg.zero hg.last hE'
  have ng : ∀ {i}, 0 < i → i < n → ¬ Hub N s (pth (0, 0) (0, 0) 1 n i) := by
    intro i i0 i1 hi
    have := hid hi
    rw [pth_inner _ _ _ i0 i1] at this
    simp at this
  have nf : ∀ {i}, i % s ≠ 0 → ¬ Hub N s (rim N s i) :=
    fun h h' => h ((hub_rim (by omega)).1 h')
  have hW := torus_fst hf hg
  have jm : ∀ {j i : ℕ}, j ≤ N → i < s → j * s + i < M := by
    intro j i hj hi
    have : (j + 1) * s ≤ (N + 1) * s := Nat.mul_le_mul_right s (by omega)
    rw [Nat.succ_mul] at this
    omega
  have C0 : Chains r (Hub N s) {c | ∃ j ≤ N, c = (fun i => rim N s (j * s + i), s)} := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro _ ⟨j, _, rfl⟩
      exact ⟨(hub_rim (by omega)).2 (by simp), (hub_rim (by omega)).2 (by simp)⟩
    · rintro _ ⟨j, _, rfl⟩ i i0 i1
      refine nf ?_
      rw [mul_add_mod i1]; omega
    · rintro _ _ ⟨j, hj, rfl⟩ ⟨j', hj', rfl⟩ i i' i0 i1 i2 i3 e
      simp only at i1 i3 e
      rw [rlt (jm hj i1), rlt (jm hj' i3)] at e
      have e := congrArg Prod.snd e
      simp only at e
      have : j = j' := by
        have h1 : (j * s + i) / s = j := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt i1, add_zero]
        have h2 : (j' * s + i') / s = j' := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt i3, add_zero]
        rw [← h1, ← h2, e]
      subst this
      exact ⟨rfl, by omega⟩
    · rintro _ ⟨j, _, rfl⟩; exact hr
  have id0 : ∀ {c}, c ∈ {c : (ℕ → Pt) × ℕ | ∃ j ≤ N, c = (fun i => rim N s (j * s + i), s)} →
      ∀ {i}, 0 < i → i < c.2 → (c.1 i).1 < 1 := by
    rintro _ ⟨j, _, rfl⟩ i _ _; exact Nat.zero_lt_one
  rw [← hM]
  refine ⟨hE.torus hf hg fg hE', C0.insert (by omega) hid id0 hb hb rn (by omega), ?_, ?_,
    by omega, hid, ?_, hb, ?_, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · rintro c (rfl | ⟨j, _, rfl⟩)
    · exact hn
    · change 3 ≤ s; omega
  · rintro c (rfl | ⟨j, _, rfl⟩) hz
    · exact (hz.elim (fun k => k hg.zero) fun k => k hg.last).elim
    · exact hs
  · rintro c (rfl | hc) i i0 i1
    · simp only [pth_inner _ _ _ i0 i1]; omega
    · exact (id0 hc i0 i1).trans (by omega)
  · have key : ∀ {i}, i < M → ∃ j ≤ N, ∃ l < s, i = j * s + l := by
      intro i hi
      refine ⟨i / s, ?_, i % s, Nat.mod_lt _ (by omega), (Nat.div_add_mod' i s).symm⟩
      have := (Nat.div_lt_iff_lt_mul (show 0 < s by omega)).2 (hM ▸ hi)
      omega
    intro a b hd
    rcases mem_torus.1 hd with hd | (⟨i, hi, e⟩ | ⟨i, hi, e⟩) | ⟨i, hi, e⟩ | ⟨i, hi, e⟩
    · cases hd
    · obtain ⟨j, hj, l, hl, rfl⟩ := key hi
      exact .inr ⟨_, .inr ⟨j, hj, rfl⟩, l, hl, .inl ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩⟩
    · obtain ⟨j, hj, l, hl, rfl⟩ := key hi
      exact .inr ⟨_, .inr ⟨j, hj, rfl⟩, l, hl, .inr ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩⟩
    · exact .inr ⟨_, .inl rfl, i, hi, .inl ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩⟩
    · exact .inr ⟨_, .inl rfl, i, hi, .inr ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩⟩
  · have hI : (inn (rim N s) M ++ inn (pth (0, 0) (0, 0) 1 n) n).Nodup := by
      rw [List.nodup_append]
      refine ⟨nodup_inn hf.toFresh, nodup_inn hg.toFresh, ?_⟩
      intro a ha b hb e
      obtain ⟨i, i0, i1, rfl⟩ := mem_inn.1 ha
      obtain ⟨j, j0, j1, rfl⟩ := mem_inn.1 hb
      exact fg i0 i1 j0 j1 e
    have c1 := card_new hI (O := [((0, 0) : Pt)]) (R := (torus [] (rim N s) M
      (pth (0, 0) (0, 0) 1 n) n).map Prod.fst) (by
        intro w hw hw'
        rw [List.mem_singleton] at hw'
        subst hw'
        rcases List.mem_append.1 hw with hw | hw
        · exact loop_ne hf hw
        · exact loop_ne hg hw) (by
        intro w
        rw [hW.mem_iff]
        simp only [List.map_nil, List.nil_append, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false]
        tauto)
    rw [c1, length_torus, List.length_append, length_inn, length_inn]
    simp only [List.length_nil, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.card_singleton]
    omega
  · rintro u ⟨j, hj, rfl⟩ uz
    have j0 : 0 < j := by
      rcases Nat.eq_zero_or_pos j with rfl | h
      · simp at uz
      · exact h
    have h1 := jm hj (show 1 < s by omega)
    have h2 : 1 * s ≤ j * s := Nat.mul_le_mul_right s j0
    obtain ⟨l, hl⟩ : ∃ l, j * s = l + 1 := ⟨j * s - 1, by omega⟩
    refine ⟨rim N s l, rim N s (l + 2), new.2 (.inr (.inl (.inl ⟨l, by omega, ?_, ?_⟩))), ?_, ?_⟩
    · rw [← hl, rlt (by omega : j * s < M)]
    · rw [← hl, rlt (by omega : j * s < M)]
    · refine nf fun h => ?_
      have a1 : (l + 1) % s = 0 := by rw [← hl]; exact Nat.mul_mod_left j s
      rw [Nat.add_mod, h, Nat.mod_eq_of_lt (by omega : 1 < s), Nat.zero_add,
        Nat.mod_eq_of_lt (by omega)] at a1
      omega
    · refine nf ?_
      rw [show l + 2 = j * s + 1 by omega, mul_add_mod (by omega)]; omega
  · have two : ∀ i, ¬ (Hub N s (rim N s i) ∧ Hub N s (rim N s (i + 2))) := by
      rintro i ⟨h1, h2⟩
      rw [hub_rim (by omega)] at h1 h2
      rw [Nat.add_mod, h1, Nat.mod_eq_of_lt (by omega : 2 < s), Nat.zero_add,
        Nat.mod_eq_of_lt (by omega)] at h2
      omega
    have r1 : ¬ Hub N s (rim N s 1) := nf (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    have r2 : ¬ Hub N s (rim N s (M - 1)) := by
      refine nf fun h => ?_
      have a1 : (M - 1 + 1) % s = 0 := by
        rw [Nat.sub_add_cancel (by omega), hM]; exact Nat.mul_mod_left _ s
      rw [Nat.add_mod, h, Nat.mod_eq_of_lt (by omega : 1 < s), Nat.zero_add,
        Nat.mod_eq_of_lt (by omega)] at a1
      omega
    intro a w b hc
    rcases new.1 hc with hc | (⟨i, hi, e, e'⟩ | ⟨i, hi, e, e'⟩) |
      (⟨i, hi, e, e'⟩ | ⟨i, hi, e, e'⟩) | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩
    · exact hc.elim
    all_goals cases e; cases e'; rintro ⟨e1, e2⟩
    · exact two i ⟨e1, e2⟩
    · exact two i ⟨e2, e1⟩
    · rcases Nat.eq_zero_or_pos i with rfl | i0
      · exact ng (i := 2) (by omega) (by omega) e2
      · exact ng i0 (by omega) e1
    · rcases Nat.eq_zero_or_pos i with rfl | i0
      · exact ng (i := 2) (by omega) (by omega) e1
      · exact ng i0 (by omega) e2
    · exact r2 e1
    · exact r2 e2
    · exact r1 e1
    · exact r1 e2
    · exact r1 e2
  · intro w wz
    have hc := hW.count_eq w
    simp only [List.map_nil, List.nil_append, List.count_append, List.count_cons, beq_iff_eq,
      ite_eq_right wz.symm] at hc
    rw [hc]
    have a1 := List.nodup_iff_count_le_one.1 (nodup_inn hf.toFresh) w
    have a2 := List.nodup_iff_count_le_one.1 (nodup_inn hg.toFresh) w
    refine ⟨?_, ?_⟩
    · rw [Nat.even_iff]; omega
    · by_cases i1 : w ∈ inn (rim N s) M
      · have i2 : w ∉ inn (pth (0, 0) (0, 0) 1 n) n := by
          intro i2
          obtain ⟨p, p0, p1, rfl⟩ := mem_inn.1 i1
          obtain ⟨q, q0, q1, e⟩ := mem_inn.1 i2
          exact fg p0 p1 q0 q1 e
        rw [List.count_eq_zero_of_not_mem i2]
        omega
      · rw [List.count_eq_zero_of_not_mem i1]
        omega
  · have hc := hW.count_eq (0, 0)
    simp only [List.map_nil, List.nil_append, List.count_append, List.count_cons,
      beq_self_eq_true, ite_true, List.count_eq_zero_of_not_mem (loop_ne hf),
      List.count_eq_zero_of_not_mem (loop_ne hg)] at hc
    rw [hc]

end WidthSurface

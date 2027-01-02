import Conjectures.ChenPrescribedParityMarker.Linking

/-!
# Routing with prescribed parities through handles

Given arms from the terminals to ports and one handle of odd label for each demand, all disjoint and
with clean unused rows, every demand gets a path of the prescribed parity, at most two through each
vertex.
-/

namespace ChenPrescribedParityMarker

variable {V : Type}

lemma proj_union {G : SimpleGraph V} {K K' : Set (V × Bool)} (hK : Conn (Hg G) K)
    (hK' : Conn (Hg G) K') (h : ∃ x ∈ K, ∃ y ∈ K', (Hg G).Adj x y) :
    Conn G (Prod.fst '' K ∪ Prod.fst '' K') := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  rw [← Set.image_union]
  exact proj_conn (conn_union_adj hK hK' hx hy hxy)

theorem route_handles [Fintype V] [DecidableEq V] {ι : Type} {G : SimpleGraph V} {c : V → Bool}
    {M N : ℕ} {m : Mesh (Bic G c) M} (p : Ports m N) (e : ι × Bool ↪ V) (ev : ι → Bool)
    (I : Finset ι) (hM : 2 * (4 * I.card) + (2 * (4 * I.card) + 1) * (2 * (4 * I.card) + 1) ≤ M)
    (hN : 6 * (4 * I.card) + 1 ≤ N) (L : ({i // i ∈ I} × Bool) ⊕ {i // i ∈ I} → List V)
    (hA : ∀ k, Arm G (portSet p) (e (k.1.1, k.2)) (L (.inl k)))
    (hH : ∀ k, Handle G c (portSet p) (L (.inr k)))
    (hd : ∀ x y, x ≠ y → ∀ v ∈ L x, v ∉ L y)
    (hclean : ∀ u < M, (∀ x, p.a u ∉ L x) → ∀ v ∈ m.A u, ∀ x, v ∉ L x) : HP G e ev I := by
  classical
  let τ := {i // i ∈ I}
  let Sy : τ → V → Prop := fun k v => (∃ b, v ∈ L (.inl (k, b))) ∨ v ∈ L (.inr k)
  have Sydisj : ∀ k k' v, Sy k v → Sy k' v → k = k' := by
    intro k k' v h h'
    by_contra hne
    rcases h with ⟨b, h⟩ | h <;> rcases h' with ⟨b', h'⟩ | h'
    · exact hd _ _ (by simp [hne]) v h h'
    · exact hd _ _ (by simp) v h h'
    · exact hd _ _ (by simp) v h h'
    · exact hd _ _ (by simpa using hne) v h h'
  have harm : ∀ k : τ × Bool, ∃ u < M, LP G (L (.inl k)) (e (k.1.1, k.2)) (p.a u) ∧
      ∀ v ∈ L (.inl k), v ∈ portSet p → v = p.a u := by
    intro k
    obtain ⟨q, h1, h2, h3⟩ := hA k
    obtain ⟨u, hu, rfl⟩ := mem_portSet.mp h2
    exact ⟨u, hu, h1, h3⟩
  choose q hq1 hq2 hq3 using harm
  have hhan : ∀ k : τ, ∃ w : Bool → ℕ, (∀ b, w b < M) ∧ LP G (L (.inr k)) (p.a (w false)) (p.a (w true)) ∧
      lab c (L (.inr k)) (p.a (w false)) (p.a (w true)) = 1 ∧ w false ≠ w true ∧
      ∀ v ∈ L (.inr k), v ∈ portSet p → v = p.a (w false) ∨ v = p.a (w true) := by
    intro k
    obtain ⟨a, b, ha, hb, hab, h1, h2, h3⟩ := hH k
    obtain ⟨u, hu, rfl⟩ := mem_portSet.mp ha
    obtain ⟨u', hu', rfl⟩ := mem_portSet.mp hb
    refine ⟨fun b => if b then u' else u, by intro b; cases b <;> simp [hu, hu'], h1, h2, ?_, h3⟩
    rintro h; exact hab (by simpa using congrArg p.a h)
  choose w hw1 hw2 hw3 hw4 hw5 using hhan
  have hwmem : ∀ k b, p.a (w k b) ∈ L (.inr k) := by
    intro k b; cases b
    · exact (hw2 k).start_mem
    · exact (hw2 k).end_mem
  let Us : Finset ℕ := (Finset.range M).filter (fun u => ∃ k, Sy k (p.a u))
  have memU : ∀ u, u ∈ Us ↔ u < M ∧ ∃ k, Sy k (p.a u) := by simp [Us]
  have hUc : Us.card ≤ 4 * I.card := by
    let X : Finset V := (Finset.univ : Finset (τ × Bool)).image (fun k => p.a (q k)) ∪
      (Finset.univ : Finset (τ × Bool)).image (fun k => p.a (w k.1 k.2))
    have h1 : X.card ≤ 4 * I.card := by
      have c0 : (Finset.univ : Finset (τ × Bool)).card = I.card * 2 := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe]
      have c1 := Finset.card_union_le ((Finset.univ : Finset (τ × Bool)).image (fun k => p.a (q k)))
        ((Finset.univ : Finset (τ × Bool)).image (fun k => p.a (w k.1 k.2)))
      have c2 : ((Finset.univ : Finset (τ × Bool)).image (fun k => p.a (q k))).card ≤ _ :=
        Finset.card_image_le
      have c3 : ((Finset.univ : Finset (τ × Bool)).image (fun k => p.a (w k.1 k.2))).card ≤ _ :=
        Finset.card_image_le
      change (_ ∪ _ : Finset V).card ≤ _
      omega
    refine le_trans (card_hit X (fun u => {p.a u}) Us ?_ ?_) h1
    · intro u hu u' hu' hne
      rw [Set.disjoint_singleton]
      exact fun h => hne (p.inj ((memU u).mp hu).1 ((memU u').mp hu').1 h)
    · intro u hu
      obtain ⟨hu, k, h⟩ := (memU u).mp hu
      have hP : p.a u ∈ portSet p := mem_portSet.mpr ⟨u, hu, rfl⟩
      refine ⟨p.a u, ?_, rfl⟩
      rcases h with ⟨b, h⟩ | h
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨(k, b), Finset.mem_univ _, (hq3 (k, b) _ h hP).symm⟩)
      · rcases hw5 k _ h hP with h1 | h1
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(k, false), Finset.mem_univ _, h1.symm⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(k, true), Finset.mem_univ _, h1.symm⟩)
  have hsz : (2 * Us.card + 1) * (2 * Us.card + 1) ≤
      (2 * (4 * I.card) + 1) * (2 * (4 * I.card) + 1) := Nat.mul_le_mul (by omega) (by omega)
  let Nn : Set V := {v | (∃ k, Sy k v) ∧ v ∉ portSet p}
  obtain ⟨C, hC, hCd, hCa⟩ := link p Us (fun u hu => ((memU u).mp hu).1) Nn (by
      rintro u hu hun v hv ⟨⟨k, hk⟩, _⟩
      have := hclean u hu (by
        rintro (x | x) hx
        · exact hun ((memU u).mpr ⟨hu, x.1, Or.inl ⟨x.2, hx⟩⟩)
        · exact hun ((memU u).mpr ⟨hu, x, Or.inr hx⟩)) v hv
      rcases hk with ⟨b, hk⟩ | hk
      · exact this _ hk
      · exact this _ hk) (fun u hu h => h.2 (mem_portSet.mpr ⟨u, hu, rfl⟩)) (by omega) (by omega)
  have hqU : ∀ k : τ × Bool, q k ∈ Us := fun k =>
    (memU _).mpr ⟨hq1 k, k.1, Or.inl ⟨k.2, (hq2 k).end_mem⟩⟩
  have hwU : ∀ k b, w k b ∈ Us := fun k b => (memU _).mpr ⟨hw1 k b, k, Or.inr (hwmem k b)⟩
  -- a first copy of a system vertex lies only in the set of that vertex
  have own0 : ∀ k v, Sy k v → ∀ r : ℕ × Bool, r.1 ∈ Us → (v, false) ∈ C r → v = p.a r.1 := by
    intro k v hk r hr hv
    have hvP : v ∈ portSet p := by
      by_contra h
      exact (hC r hr).2.2 v hv ⟨⟨k, hk⟩, h⟩
    obtain ⟨u, hu, rfl⟩ := mem_portSet.mp hvP
    have huU : u ∈ Us := (memU u).mpr ⟨hu, k, hk⟩
    by_contra hne
    have hru : r ≠ (u, false) := fun h => hne (by rw [h])
    exact Set.disjoint_left.mp (hCd r (u, false) hr huU hru) hv (hC (u, false) huU).1
  have twice : ∀ v r, r ∈ Us → (∀ b, v ∈ Prod.fst '' C (r, b)) → ∃ b, (v, false) ∈ C (r, b) := by
    intro v r hr h
    obtain ⟨⟨_, b0⟩, h0, rfl⟩ := h false
    obtain ⟨⟨v, b1⟩, h1, h1'⟩ := h true
    simp only at h1'
    subst h1'
    cases b0
    · exact ⟨_, h0⟩
    · cases b1
      · exact ⟨_, h1⟩
      · exact absurd h1 (Set.disjoint_left.mp (hCd (r, false) (r, true) hr hr (by simp)) h0)
  have fact2 : ∀ k v r, Sy k v → r ∈ Us → v ≠ p.a r → ∃ b, v ∉ Prod.fst '' C (r, b) := by
    intro k v r hk hr hne
    by_contra hcon
    push Not at hcon
    obtain ⟨b, hb⟩ := twice v r hr hcon
    exact hne (own0 k v hk (r, b) hr hb)
  have fact1 : ∀ v r r', r ∈ Us → r' ∈ Us → r ≠ r' →
      (∃ b, v ∉ Prod.fst '' C (r, b)) ∨ ∃ b, v ∉ Prod.fst '' C (r', b) := by
    intro v r r' hr hr' hne
    by_contra hcon
    push Not at hcon
    obtain ⟨b, hb⟩ := twice v r hr hcon.1
    obtain ⟨b', hb'⟩ := twice v r' hr' hcon.2
    exact Set.disjoint_left.mp (hCd (r, b) (r', b') hr hr' (by simp [hne])) hb hb'
  let Rw : τ → ℕ → Prop := fun k r => r ∈ Us ∧ Sy k (p.a r)
  let U : τ → Set V := fun k => {v | Sy k v ∨ ∃ r, Rw k r.1 ∧ v ∈ Prod.fst '' C r}
  have hRq : ∀ k b, Rw k (q (k, b)) := fun k b => ⟨hqU _, Or.inl ⟨b, (hq2 (k, b)).end_mem⟩⟩
  have hRw : ∀ k b, Rw k (w k b) := fun k b => ⟨hwU k b, Or.inr (hwmem k b)⟩
  have hCU : ∀ k r, Rw k r.1 → Prod.fst '' C r ⊆ U k := fun k r hr v hv => Or.inr ⟨r, hr, hv⟩
  have cong : ∀ v, ∃ o : τ → Bool, ∀ k k', v ∈ U k → v ∈ U k' → o k = o k' → k = k' := by
    intro v
    let Ow : τ → Bool → Prop := fun k b => (b = false ∧ Sy k v) ∨ ∃ r, Rw k r.1 ∧ (v, b) ∈ C r
    have hOw : ∀ k, ∃ b, v ∈ U k → Ow k b := by
      intro k
      by_cases h : v ∈ U k
      · rcases h with h | ⟨r, hr, ⟨⟨_, b⟩, hx, rfl⟩⟩
        · exact ⟨false, fun _ => Or.inl ⟨rfl, h⟩⟩
        · exact ⟨b, fun _ => Or.inr ⟨r, hr, hx⟩⟩
      · exact ⟨false, fun h' => absurd h' h⟩
    choose o ho using hOw
    have hh : ∀ k k' b, Sy k v → b = false → (∃ r, Rw k' r.1 ∧ (v, b) ∈ C r) → k = k' := by
      rintro k k' b hk rfl ⟨r, hr, hv⟩
      have := own0 k v hk r hr.1 hv
      exact Sydisj k k' v hk (this ▸ hr.2)
    refine ⟨o, fun k k' h h' hoo => ?_⟩
    have a1 := ho k h
    have a2 := ho k' h'
    rw [← hoo] at a2
    rcases a1 with ⟨b1, b2⟩ | a1 <;> rcases a2 with ⟨c1, c2⟩ | a2
    · exact Sydisj k k' v b2 c2
    · exact hh k k' _ b2 b1 a2
    · exact (hh k' k _ c2 c1 a1).symm
    · obtain ⟨r, hr, hv⟩ := a1
      obtain ⟨r', hr', hv'⟩ := a2
      have : r = r' := by
        by_contra hne
        exact Set.disjoint_left.mp (hCd r r' hr.1 hr'.1 hne) hv hv'
      subst this
      exact Sydisj k k' _ hr.2 hr'.2
  have main : ∀ k : τ, ∃ l, PEl G e ev k.1 l ∧ ∀ v ∈ l, v ∈ U k := by
    intro k
    have hwne : ∀ b b' : Bool, (w k false, b) ≠ (w k true, b') := fun b b' h =>
      hw4 k (Prod.ext_iff.mp h).1
    have hqw : ∀ z b, q (k, z) ≠ w k b := by
      intro z b h
      exact hd (.inl (k, z)) (.inr k) (by simp) _ (hq2 (k, z)).end_mem (h ▸ hwmem k b)
    obtain ⟨Q, hQ, hQs⟩ := conn_lp (proj_union (hC (w k false, false) (hwU k false)).2.1
      (hC (w k true, false) (hwU k true)).2.1 (hCa _ _ (hwU k false) (hwU k true) (hwne _ _)))
      (Or.inl ⟨_, (hC (w k false, false) (hwU k false)).1, rfl⟩)
      (Or.inr ⟨_, (hC (w k true, false) (hwU k true)).1, rfl⟩)
    have hQU : ∀ v ∈ Q, v ∈ U k := by
      intro v hv
      rcases hQs v hv with h | h
      · exact hCU k (w k false, false) (hRw k false) h
      · exact hCU k (w k true, false) (hRw k true) h
    have hQ0 := bic_lab _ _ _ hQ
    have hP1 := hw3 k
    obtain ⟨O, A, B, hO, hAc, hBc, haA, hbB, hAB, hOA, hOB, hsub⟩ :=
      odd_core _ _ _ _ _ le_rfl (hw2 k) (bic_lp hQ) (by simp only [lab] at hQ0 hP1; omega)
    have hsubU : ∀ v, v ∈ O ∨ v ∈ A ∨ v ∈ B → v ∈ U k := by
      intro v hv
      rcases hsub v hv with h | h
      · exact Or.inl (Or.inr h)
      · exact hQU v h
    have hxy : e (k.1, false) ≠ e (k.1, true) := by
      intro h; have := e.injective h; simp at this
    obtain ⟨l1, l2, a1, a2, a3, a4, a5⟩ := flex hxy (U := U k)
      (Or.inl (Or.inl ⟨false, (hq2 (k, false)).start_mem⟩))
      (Or.inl (Or.inl ⟨true, (hq2 (k, true)).start_mem⟩)) hO (fun v hv => hsubU v (Or.inl hv)) (by
        intro v
        -- one terminal reaches the hub
        obtain ⟨z, hz, b, hb⟩ : ∃ z, v ∉ L (.inl (k, z)) ∧ ∃ b, v ∉ Prod.fst '' C (q (k, z), b) := by
          have hqq : q (k, false) ≠ q (k, true) := by
            intro h
            exact hd (.inl (k, false)) (.inl (k, true)) (by simp) _ (hq2 (k, false)).end_mem
              (h ▸ (hq2 (k, true)).end_mem)
          have one : ∀ z z', z ≠ z' → v ∈ L (.inl (k, z)) →
              v ∉ L (.inl (k, z')) ∧ ∃ b, v ∉ Prod.fst '' C (q (k, z'), b) := by
            intro z z' hzz h
            have h1 := hd (.inl (k, z)) (.inl (k, z')) (by simp [hzz]) v h
            exact ⟨h1, fact2 k v _ (Or.inl ⟨z, h⟩) (hqU _) (fun h' => h1 (h' ▸ (hq2 (k, z')).end_mem))⟩
          by_cases h0 : v ∈ L (.inl (k, false))
          · exact ⟨true, one false true (by simp) h0⟩
          · by_cases h1 : v ∈ L (.inl (k, true))
            · exact ⟨false, one true false (by simp) h1⟩
            · rcases fact1 v _ _ (hqU (k, false)) (hqU (k, true)) hqq with h | h
              · exact ⟨false, h0, h⟩
              · exact ⟨true, h1, h⟩
        -- one end of the handle reaches the hub and the odd cycle
        obtain ⟨J, hJ, hvJ, hJU, hJO, y, hyJ, b', hb'⟩ : ∃ J : Set V, Conn G J ∧ v ∉ J ∧ J ⊆ U k ∧
            (∃ o ∈ O, o ∈ J) ∧ ∃ y, p.a (w k y) ∈ J ∧ ∃ b, v ∉ Prod.fst '' C (w k y, b) := by
          obtain ⟨E, y, hE, hvE, hEU, hEO, hyE⟩ : ∃ (E : Set V) (y : Bool), Conn G E ∧ v ∉ E ∧
              E ⊆ U k ∧ (∃ o ∈ O, o ∈ E) ∧ p.a (w k y) ∈ E := by
            by_cases hvA : v ∈ A
            · exact ⟨B, true, hBc, Set.disjoint_left.mp hAB hvA, fun x hx => hsubU x (Or.inr (Or.inr hx)),
                hOB, hbB⟩
            · exact ⟨A, false, hAc, hvA, fun x hx => hsubU x (Or.inr (Or.inl hx)), hOA, haA⟩
          by_cases hvH : v ∈ L (.inr k)
          · exact ⟨E, hE, hvE, hEU, hEO, y, hyE,
              fact2 k v _ (Or.inr hvH) (hwU k y) (fun h => hvE (h ▸ hyE))⟩
          · obtain ⟨y', hy'⟩ : ∃ y', ∃ b, v ∉ Prod.fst '' C (w k y', b) := by
              rcases fact1 v _ _ (hwU k false) (hwU k true) (hw4 k) with h | h
              · exact ⟨false, h⟩
              · exact ⟨true, h⟩
            obtain ⟨o, ho, hoE⟩ := hEO
            refine ⟨E ∪ {v | v ∈ L (.inr k)}, conn_union hE (hw2 k).conn hyE (hwmem k y), ?_, ?_,
              ⟨o, ho, Or.inl hoE⟩, y', Or.inr (hwmem k y'), hy'⟩
            · rintro (h | h)
              · exact hvE h
              · exact hvH h
            · rintro x (h | h)
              · exact hEU h
              · exact Or.inl (Or.inr h)
        have hhub := bic_conn (proj_union (hC (q (k, z), b) (hqU _)).2.1 (hC (w k y, b') (hwU k y)).2.1
          (hCa _ _ (hqU _) (hwU k y) (fun h => hqw z y (Prod.ext_iff.mp h).1)))
        have h1 := conn_union hhub hJ (c := p.a (w k y))
          (Or.inr ⟨_, (hC (w k y, b') (hwU k y)).1, rfl⟩) hyJ
        have h2 := conn_union (hq2 (k, z)).conn h1 (c := p.a (q (k, z))) (hq2 (k, z)).end_mem
          (Or.inl (Or.inl ⟨_, (hC (q (k, z), b) (hqU _)).1, rfl⟩))
        obtain ⟨o, ho, hoJ⟩ := hJO
        refine ⟨_, h2, ?_, ?_, ?_, o, ho, Or.inr (Or.inr hoJ)⟩
        · rintro x (h | (h | h) | h)
          · exact Or.inl (Or.inl ⟨z, h⟩)
          · exact hCU k (q (k, z), b) (hRq k z) h
          · exact hCU k (w k y, b') (hRw k y) h
          · exact hJU h
        · rintro (h | (h | h) | h)
          · exact hz h
          · exact hb h
          · exact hb' h
          · exact hvJ h
        · cases z
          · exact Or.inl (Or.inl (hq2 (k, false)).start_mem)
          · exact Or.inr (Or.inl (hq2 (k, true)).start_mem))
    by_cases h1 : l1.length % 2 = 1 ↔ ev k.1 = true
    · exact ⟨l1, ⟨a1, h1⟩, a3⟩
    · refine ⟨l2, ⟨a2, ?_⟩, a4⟩
      have h3 : l2.length % 2 = 1 ↔ ¬ l1.length % 2 = 1 := by omega
      rw [h3]; tauto
  choose l hl hlU using main
  let P : ι → List V := fun i => if h : i ∈ I then l ⟨i, h⟩ else []
  have hP : ∀ k : τ, P k.1 = l k := fun k => dite_eq_left k.2
  refine ⟨P, fun i hi => by rw [hP ⟨i, hi⟩]; exact hl ⟨i, hi⟩, ?_⟩
  intro v a ha b hb d hd' hva hvb hvd
  rw [hP ⟨a, ha⟩] at hva
  rw [hP ⟨b, hb⟩] at hvb
  rw [hP ⟨d, hd'⟩] at hvd
  obtain ⟨o, ho⟩ := cong v
  have h1 := ho _ _ (hlU _ v hva) (hlU _ v hvb)
  have h2 := ho _ _ (hlU _ v hva) (hlU _ v hvd)
  have h3 := ho _ _ (hlU _ v hvb) (hlU _ v hvd)
  by_cases e1 : o ⟨a, ha⟩ = o ⟨b, hb⟩
  · exact Or.inl (congrArg Subtype.val (h1 e1))
  · by_cases e2 : o ⟨a, ha⟩ = o ⟨d, hd'⟩
    · exact Or.inr (Or.inl (congrArg Subtype.val (h2 e2)))
    · exact Or.inr (Or.inr (congrArg Subtype.val (h3 (bool3 _ _ _ e1 e2))))

end ChenPrescribedParityMarker

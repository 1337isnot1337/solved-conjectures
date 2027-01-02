import Conjectures.ChenPrescribedParityMarker.Routing

/-!
# Free demands

If the terminals of `t` demands are independent in the haven, then there is a half-integral packing
of `t` paths of the prescribed parities or a small cover.
-/

namespace ChenPrescribedParityMarker

variable {V : Type}

/-- A port whose row avoids `Z` is robust. -/
lemma port_robust [DecidableEq V] {G : SimpleGraph V} {c : V → Bool} {θ θ' M N q : ℕ}
    (h : Haven G θ) (h' : Haven (Bic G c) θ') (hsub : ∀ S : Finset V, S.card ≤ θ' → h'.β S ⊆ h.β S)
    {m : Mesh (Bic G c) M} (hm : m.Compat h' q) (p : Ports m N) (Z : Finset V)
    (hq : Z.card + 1 < q) (hθ : Z.card + 1 ≤ θ') (hN : 3 * (Z.card + 1) < N) {u : ℕ} (hu : u < M)
    (huZ : ∀ v ∈ m.A u, v ∉ Z) : Robust h Z (p.a u) := by
  classical
  refine ⟨huZ _ (p.mem hu), fun v hv => ?_⟩
  have hS := Finset.card_insert_le v Z
  set S := insert v Z with hSd
  have hSθ : S.card ≤ θ' := by omega
  refine hsub S hSθ ?_
  obtain ⟨b, hb⟩ : ∃ b, v ∉ p.side u b := by
    by_cases h0 : v ∈ p.side u false
    · exact ⟨true, fun h1 => p.side_disj hu h0 h1⟩
    · exact ⟨false, h0⟩
  have hlS : ∀ w ∈ p.a u :: p.side u b, w ∉ S := by
    intro w hw hwS
    have hwr : w ∈ m.A u := by
      rcases List.mem_cons.mp hw with rfl | hw
      · exact p.mem hu
      · exact p.side_sub hu hw
    rcases Finset.mem_insert.mp hwS with rfl | hwZ
    · rcases List.mem_cons.mp hw with h1 | h1
      · exact hv h1
      · exact hb h1
    · exact huZ w hwr hwZ
  obtain ⟨F, hFc, hF⟩ := p.many u hu b
  have c1 : (F.filter (fun f => ∃ w ∈ S, w ∈ m.A f)).card ≤ S.card :=
    card_hit S (fun f => {w | w ∈ m.A f}) _ (fun i hi j hj hij => Set.disjoint_left.mpr
      (m.rowDisj i (hF i (Finset.mem_filter.mp hi).1).1 j (hF j (Finset.mem_filter.mp hj).1).1 hij))
      (fun j hj => (Finset.mem_filter.mp hj).2)
  have c2 : (F.filter (fun f => ∃ w ∈ S, w ∈ m.B (m.key u f))).card ≤ S.card := by
    refine card_hit S (fun f => {w | w ∈ m.B (m.key u f)}) _ ?_
      (fun j hj => (Finset.mem_filter.mp hj).2)
    intro f hf f' hf' hne
    obtain ⟨a1, a2, _⟩ := hF f (Finset.mem_filter.mp hf).1
    obtain ⟨b1, b2, _⟩ := hF f' (Finset.mem_filter.mp hf').1
    exact Set.disjoint_left.mpr (m.gateDisj u hu f a1 a2 u hu f' b1 b2
      (fun e => hne (m.inj u hu f a1 a2 f' b1 b2 e)))
  have c3 : (F.filter (fun f => ∀ w ∈ m.A f, w ∉ h'.β S)).card ≤ S.card :=
    hm S (by omega) _ (fun f hf => ⟨(hF f (Finset.mem_filter.mp hf).1).1, (Finset.mem_filter.mp hf).2⟩)
  obtain ⟨f, hf, f1, f2, f3⟩ : ∃ f ∈ F, (∀ w ∈ m.A f, w ∉ S) ∧ (∀ w ∈ m.B (m.key u f), w ∉ S) ∧
      ∃ w ∈ m.A f, w ∈ h'.β S := by
    by_contra hcon
    push Not at hcon
    have hs : F ⊆ F.filter (fun f => ∃ w ∈ S, w ∈ m.A f) ∪
        (F.filter (fun f => ∃ w ∈ S, w ∈ m.B (m.key u f)) ∪
          F.filter (fun f => ∀ w ∈ m.A f, w ∉ h'.β S)) := by
      intro f hf
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases h1 : ∃ w ∈ S, w ∈ m.A f
      · exact Or.inl ⟨hf, h1⟩
      · by_cases h2 : ∃ w ∈ S, w ∈ m.B (m.key u f)
        · exact Or.inr (Or.inl ⟨hf, h2⟩)
        · exact Or.inr (Or.inr ⟨hf, hcon f hf (fun w hw hwS => h1 ⟨w, hwS, hw⟩)
            (fun w hw hwS => h2 ⟨w, hwS, hw⟩)⟩)
    have h1 := Finset.card_le_card hs
    have h2 := Finset.card_union_le (F.filter (fun f => ∃ w ∈ S, w ∈ m.A f))
      (F.filter (fun f => ∃ w ∈ S, w ∈ m.B (m.key u f)) ∪
        F.filter (fun f => ∀ w ∈ m.A f, w ∉ h'.β S))
    have h3 := Finset.card_union_le (F.filter (fun f => ∃ w ∈ S, w ∈ m.B (m.key u f)))
      (F.filter (fun f => ∀ w ∈ m.A f, w ∉ h'.β S))
    omega
  obtain ⟨hfM, huf, s, hs, hsB⟩ := hF f hf
  obtain ⟨w, hw, hwβ⟩ := f3
  obtain ⟨z, hz, hzA⟩ := m.meet2 u hu f hfM huf
  have e1 := haven_list S hSθ (m.rowPath f hfM).2 f1 hw hwβ z hzA
  have e2 := haven_list S hSθ (m.gatePath u hu f hfM huf).2 f2 hz e1 s hsB
  exact haven_list S hSθ (p.side_path hu b).2 hlS (List.mem_cons_of_mem _ hs) e2 _ (by simp)

/-- If the terminals of `t` demands are independent in a large haven that contains all eligible
paths, then there are eligible paths for `t` demands with at most two through each vertex or a
bounded set that meets all eligible paths. -/
theorem free_case (t : ℕ) (ht : 1 ≤ t) : ∃ θ0 f : ℕ, ∀ (V ι : Type) [Fintype V] [Fintype ι]
    (G : SimpleGraph V) (e : ι × Bool ↪ V) (ev : ι → Bool) (θ : ℕ) (h : Haven G θ) (I : Finset ι),
    θ0 ≤ θ → I.card = t → Ind h (ends e I) →
    (∀ i l, PEl G e ev i l → ∀ S : Finset V, S.card ≤ θ → (∀ v ∈ l, v ∉ S) → ∀ v ∈ l, v ∈ h.β S) →
    (∃ I : Finset ι, I.card = t ∧ HP G e ev I) ∨ ∃ S : Finset V, S.card ≤ f ∧ PHit G e ev S := by
  classical
  obtain ⟨N, hN⟩ : ∃ N, N = 24 * t + 3 * (6 * t + 1) + 2 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * N + 2 + 2 * (4 * t) + (2 * (4 * t) + 1) * (2 * (4 * t) + 1) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = 6 * t + 2 := ⟨_, rfl⟩
  obtain ⟨θ1, hθ1⟩ := mesh M q (by omega)
  obtain ⟨θ2, hθ2⟩ := colour_haven (θ1 + q)
  obtain ⟨f, hf⟩ := hitting_case t
  refine ⟨θ2 + q + 2 * t, 6 * t + f, fun V ι _ _ G e ev θ h I hθ hI hInd hH => ?_⟩
  obtain ⟨c, h', hsub⟩ := hθ2 V G θ h (by omega)
  obtain ⟨m, hm⟩ := hθ1 V (Bic G c) (θ1 + q) h' (by omega)
  obtain ⟨p⟩ := exists_ports m N (by omega)
  -- few rows are hit by a small set
  have hit : ∀ S : Finset V, ((Finset.range M).filter (fun u => ∃ v ∈ S, v ∈ m.A u)).card ≤ S.card :=
    fun S => card_hit S (fun f => {w | w ∈ m.A f}) _ (fun i hi j hj hij => Set.disjoint_left.mpr
      (m.rowDisj i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) j
        (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) hij))
      (fun j hj => (Finset.mem_filter.mp hj).2)
  have hportc : (portSet p).card = M := by
    rw [portSet, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    exact p.inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
  rcases odd_paths G c (portSet p) (3 * t) with ⟨F, hF, hFc⟩ | ⟨Z, hZc, hZ⟩
  · left
    -- arms from the terminals to the ports
    have hbig : ∀ S : Finset V, S.card < 2 * t → ∃ v ∈ {v | v ∈ portSet p}, v ∈ h.β S := by
      intro S hS
      have hSθ : S.card ≤ θ1 + q := by omega
      have c1 := hit S
      have c2 := hm S (by omega) ((Finset.range M).filter (fun u => ∀ v ∈ m.A u, v ∉ h'.β S))
        (fun i hi => ⟨Finset.mem_range.mp (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩)
      obtain ⟨u, hu, u1, u2⟩ : ∃ u < M, (∀ v ∈ m.A u, v ∉ S) ∧ ∃ v ∈ m.A u, v ∈ h'.β S := by
        by_contra hcon
        push Not at hcon
        have hs : Finset.range M ⊆ (Finset.range M).filter (fun u => ∃ v ∈ S, v ∈ m.A u) ∪
            (Finset.range M).filter (fun u => ∀ v ∈ m.A u, v ∉ h'.β S) := by
          intro u hu
          simp only [Finset.mem_union, Finset.mem_filter]
          by_cases h1 : ∃ v ∈ S, v ∈ m.A u
          · exact Or.inl ⟨hu, h1⟩
          · exact Or.inr ⟨hu, hcon u (Finset.mem_range.mp hu) (fun v hv hvS => h1 ⟨v, hvS, hv⟩)⟩
        have h1 := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
        rw [Finset.card_range] at h1
        omega
      obtain ⟨v, hv, hvβ⟩ := u2
      exact ⟨p.a u, mem_portSet.mpr ⟨u, hu, rfl⟩,
        hsub S hSθ (haven_list S hSθ (m.rowPath u hu).2 u1 hv hvβ _ (p.mem hu))⟩
    obtain ⟨C, hC, hCd⟩ := linkage h (2 * t) (ends e I) hInd (by rw [card_ends, hI])
      {v | v ∈ portSet p} (by omega) hbig
    have hendm : ∀ k : {i // i ∈ I} × Bool, e (k.1.1, k.2) ∈ ends e I := fun k =>
      mem_ends.mpr ⟨k.1.1, k.1.2, k.2, rfl⟩
    have harm : ∀ k : {i // i ∈ I} × Bool, ∃ l, Arm G (portSet p) (e (k.1.1, k.2)) l ∧
        ∀ v ∈ l, v ∈ C (e (k.1.1, k.2)) := by
      intro k
      obtain ⟨c1, c2, z, hz, hzC⟩ := hC _ (hendm k)
      obtain ⟨l, w, l1, l2, l3, l4⟩ := conn_first (S := {v | v ∈ portSet p}) c2 c1 ⟨z, hzC, hz⟩
      exact ⟨l, ⟨w, l1, l2, l4⟩, l3⟩
    choose L0 hL0 hL0C using harm
    obtain ⟨L1, hL1, hL1d, F', hF', hF'c, hF'd⟩ := arms_and_handles (c := c)
      (fun k : {i // i ∈ I} × Bool => e (k.1.1, k.2)) ⟨L0, hL0, by
        intro k k' hne v hv hv'
        refine Set.disjoint_left.mp (hCd _ (hendm k) _ (hendm k') ?_) (hL0C k v hv) (hL0C k' v hv')
        intro h
        have := e.injective h
        exact hne (Prod.ext (Subtype.ext (Prod.ext_iff.mp this).1) (Prod.ext_iff.mp this).2)⟩
      Finset.univ F hF t (by
        rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, hI, hFc]; omega)
    let φ : {i // i ∈ I} ≃ {l // l ∈ F'} := Finset.equivOfCardEq (hI.trans hF'c.symm)
    have hφ : ∀ k, (φ k).1 ∈ F := fun k => hF' (φ k).2
    obtain ⟨L, hA, hHa, hd, hclean⟩ := clean_rows p (fun k : {i // i ∈ I} × Bool => e (k.1.1, k.2))
      (τ := {i // i ∈ I}) ⟨fun x => match x with
        | .inl k => L1 k
        | .inr k => (φ k).1, hL1, by
          intro k
          obtain ⟨a, b, h1, h2, h3, h4, h5, _, h6⟩ := hF.1 _ (hφ k)
          exact ⟨a, b, h1, h2, h3, h4, h5, h6⟩, by
          rintro (k | k) (k' | k') hne v hv hv'
          · exact hL1d k k' (fun h => hne (by rw [h])) v hv hv'
          · exact hF'd _ (φ k').2 v hv' k hv
          · exact hF'd _ (φ k).2 v hv k' hv'
          · refine hF.2 _ (hφ k) _ (hφ k') ?_ v hv hv'
            intro h
            exact hne (by rw [φ.injective (Subtype.ext h)])⟩
    exact ⟨I, hI, route_handles p e ev I (by rw [hI]; omega) (by rw [hI]; omega) L hA hHa hd hclean⟩
  · have hrob : ∀ u < M, (∀ v ∈ m.A u, v ∉ Z) → Robust h Z (p.a u) := fun u hu huZ =>
      port_robust h h' hsub hm p Z (by omega) (by omega) (by omega) hu huZ
    have hgood : 1 < ((Finset.range M).filter (fun u => ¬ ∃ v ∈ Z, v ∈ m.A u)).card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := Finset.range M)
        (fun u => ∃ v ∈ Z, v ∈ m.A u)
      rw [Finset.card_range] at h1
      have h2 := hit Z
      omega
    obtain ⟨u, hu, u', hu', hne⟩ := Finset.one_lt_card.mp hgood
    obtain ⟨hu, h1⟩ := Finset.mem_filter.mp hu
    obtain ⟨hu', h1'⟩ := Finset.mem_filter.mp hu'
    have hu := Finset.mem_range.mp hu
    have hu' := Finset.mem_range.mp hu'
    rcases hf V ι G e ev θ h c Z (p.a u) (p.a u') (by omega) (fun h => hne (p.inj hu hu' h))
      (hrob u hu (fun v hv hvZ => h1 ⟨v, hvZ, hv⟩)) (hrob u' hu' (fun v hv hvZ => h1' ⟨v, hvZ, hv⟩))
      (fun l hl hlab => hZ l _ _ (mem_portSet.mpr ⟨u, hu, rfl⟩) (mem_portSet.mpr ⟨u', hu', rfl⟩)
        (fun h => hne (p.inj hu hu' h)) hl hlab) hH with h2 | ⟨S, hS, h2⟩
    · exact Or.inl h2
    · exact Or.inr ⟨S, by omega, h2⟩

end ChenPrescribedParityMarker

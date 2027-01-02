import Conjectures.ChenPrescribedParityMarker.Exchange
import Conjectures.ChenPrescribedParityMarker.Hitting

/-!
# Linking the system through the clean rows

The two copies of every used port are joined to clean rows by disjoint connected sets of the doubled
graph.  The copies of the system in the first layer are not used.  Inside the vertices that belong to
one demand there are then paths of both parities between its terminals.
-/

namespace ChenPrescribedParityMarker

variable {V : Type}

lemma bd_closed {H : SimpleGraph V} [Fintype V] {A : Finset V} {q q' : V} (hq : q ∈ A)
    (hb : q ∉ bd H ∅ Finset.univ A) (h : H.Adj q q') : q' ∈ A := by
  by_contra hq'
  exact hb (mem_bd.mpr ⟨hq, Or.inr ⟨q', Finset.mem_univ _, hq', h⟩⟩)

/-- The doubled graph without the first copies of the vertices in `N`. -/
abbrev Free (G : SimpleGraph V) (N : Set V) : SimpleGraph (V × Bool) :=
  Restr (Hg G) {q | q.2 = true ∨ q.1 ∉ N}

lemma walk_side [Fintype V] {G : SimpleGraph V} {N : Set V} {A : Finset (V × Bool)} :
    ∀ (l : List V) (x : V) (r : Bool), (x :: l).IsChain G.Adj → (x, r) ∈ A →
      (x, r) ∉ bd (Free G N) ∅ Finset.univ A → (r = true ∨ x ∉ N) →
      (∀ v ∈ l, (v, true) ∉ bd (Free G N) ∅ Finset.univ A) → ∀ v ∈ l, (v, true) ∈ A := by
  intro l
  induction l with
  | nil => simp
  | cons y l ih =>
    intro x r hc hx hxb hr hl v hv
    have h := List.isChain_cons_cons.mp hc
    have hy : (y, true) ∈ A := bd_closed hx hxb ⟨Or.inl h.1, hr, Or.inl rfl⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hy
    · exact ih y true h.2 hy (hl y (by simp)) (Or.inl rfl)
        (fun w hw => hl w (List.mem_cons_of_mem _ hw)) v hv

theorem link [Fintype V] [DecidableEq V] {G : SimpleGraph V} {M L : ℕ} {m : Mesh G M}
    (p : Ports m L) (Us : Finset ℕ) (hU : ∀ u ∈ Us, u < M) (N : Set V)
    (hN : ∀ u < M, u ∉ Us → ∀ v ∈ m.A u, v ∉ N) (hp : ∀ u < M, p.a u ∉ N)
    (hM : 2 * Us.card + (2 * Us.card + 1) * (2 * Us.card + 1) ≤ M) (hL : 6 * Us.card + 1 ≤ L) :
    ∃ C : ℕ × Bool → Set (V × Bool), (∀ r, r.1 ∈ Us → (p.a r.1, r.2) ∈ C r ∧ Conn (Hg G) (C r) ∧
        ∀ v, (v, false) ∈ C r → v ∉ N) ∧
      (∀ r r', r.1 ∈ Us → r'.1 ∈ Us → r ≠ r' → Disjoint (C r) (C r')) ∧
      ∀ r r', r.1 ∈ Us → r'.1 ∈ Us → r ≠ r' → ∃ x ∈ C r, ∃ y ∈ C r', (Hg G).Adj x y := by
  classical
  set n := Us.card with hn
  let R : Set (V × Bool) := {q | q.2 = true ∨ q.1 ∉ N}
  let X : Finset (V × Bool) := (Us ×ˢ (Finset.univ : Finset Bool)).image (fun r => (p.a r.1, r.2))
  have memX : ∀ r : ℕ × Bool, r.1 ∈ Us → (p.a r.1, r.2) ∈ X := fun r hr =>
    Finset.mem_image.mpr ⟨r, Finset.mem_product.mpr ⟨hr, Finset.mem_univ _⟩, rfl⟩
  have rootinj : ∀ r r' : ℕ × Bool, r.1 ∈ Us → r'.1 ∈ Us → (p.a r.1, r.2) = (p.a r'.1, r'.2) →
      r = r' := by
    intro r r' hr hr' e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.mp e
    exact Prod.ext (p.inj (hU _ hr) (hU _ hr') e1) e2
  have hXc : X.card = 2 * n := by
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_univ, Fintype.card_bool]
    · omega
    · intro r hr r' hr' e
      exact rootinj r r' (Finset.mem_product.mp hr).1 (Finset.mem_product.mp hr').1 e
  let J0 : Finset ℕ := (Finset.range M).filter (fun j => j ∉ Us ∧ ∀ u ∈ Us, p.a u ∉ m.Q j)
  have memJ : ∀ j, j ∈ J0 ↔ j < M ∧ j ∉ Us ∧ ∀ u ∈ Us, p.a u ∉ m.Q j := by simp [J0]
  have hbadJ : ∀ F : Finset ℕ, (∀ j ∈ F, j < M) → (F.filter (fun j => j ∉ J0)).card ≤ 2 * n := by
    intro F hF
    have h1 : (F.filter (fun j => ∃ v ∈ Us.image p.a, v ∈ m.Q j)).card ≤ n :=
      (card_hit (Us.image p.a) m.Q _ (fun i _ j _ hij =>
        Set.disjoint_left.mpr fun v h => m.Q_disj hij h)
        (fun j hj => (Finset.mem_filter.mp hj).2)).trans Finset.card_image_le
    have h2 : F.filter (fun j => j ∉ J0) ⊆
        Us ∪ F.filter (fun j => ∃ v ∈ Us.image p.a, v ∈ m.Q j) := by
      intro j hj
      obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
      rw [memJ] at hj2
      by_cases hjU : j ∈ Us
      · exact Finset.mem_union_left _ hjU
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj1, ?_⟩)
        by_contra hcon
        push Not at hcon
        exact hj2 ⟨hF j hj1, hjU, fun u hu => hcon _ (Finset.mem_image_of_mem _ hu)⟩
    have h3 := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
    omega
  have hDR : ∀ j ∈ J0, m.D j ⊆ R := by
    intro j hj q hq
    obtain ⟨h1, h2, _⟩ := (memJ j).mp hj
    rcases hq with ⟨h3, _⟩ | ⟨_, h3⟩
    · exact Or.inr (hN j h1 h2 _ h3)
    · exact Or.inl h3
  have hJc : (X.card + 1) * (X.card + 1) ≤ J0.card := by
    have h1 := hbadJ (Finset.range M) (fun j hj => Finset.mem_range.mp hj)
    have h2 := Finset.card_filter_add_card_filter_not (s := Finset.range M) (fun j => j ∈ J0)
    have h3 : (Finset.range M).filter (fun j => j ∈ J0) = J0 := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, memJ]; tauto
    rw [h3, Finset.card_range] at h2
    rw [hXc]; omega
  have hDne : ∀ j < M, (m.D j).Nonempty := by
    intro j hj
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (m.rowNe j hj)
    exact ⟨(v, false), Or.inl ⟨hv, rfl⟩⟩
  have hXD : ∀ x ∈ X, ∀ j ∈ J0, x ∉ m.D j := by
    intro x hx j hj hxD
    obtain ⟨⟨u, b⟩, hr, rfl⟩ := Finset.mem_image.mp hx
    have hu := (Finset.mem_product.mp hr).1
    obtain ⟨h1, h2, h3⟩ := (memJ j).mp hj
    rcases hxD with ⟨h4, _⟩ | ⟨h4, _⟩
    · exact m.rowDisj u (hU u hu) j h1 (fun e => h2 (e ▸ hu)) _ (p.mem (hU u hu)) h4
    · exact h3 u hu h4
  have hDadj : ∀ i ∈ J0, ∀ j ∈ J0, i ≠ j → ∃ a ∈ m.D i, ∃ b ∈ m.D j, (Free G N).Adj a b := by
    intro i hi j hj hij
    obtain ⟨a, ha, b, hb, hab⟩ := m.D_adj ((memJ i).mp hi).1 ((memJ j).mp hj).1 hij
    exact ⟨a, ha, b, hb, hab, hDR i hi ha, hDR j hj hb⟩
  have hreal : ∀ A : Finset (V × Bool), X ⊆ A → (bd (Free G N) ∅ Finset.univ A).card < X.card →
      ∀ j ∈ J0, ∃ v ∈ m.D j, v ∈ A := by
    intro A hXA hA
    rw [hXc] at hA
    set Bd := bd (Free G N) ∅ Finset.univ A with hBd
    obtain ⟨u, hu, hone⟩ : ∃ u ∈ Us, (Bd.filter (fun q => q.1 ∈ m.A u)).card ≤ 1 := by
      by_contra hcon
      push Not at hcon
      have h1 : Us.card • 2 ≤ ∑ u ∈ Us, (Bd.filter (fun q => q.1 ∈ m.A u)).card :=
        Finset.card_nsmul_le_sum _ _ _ (fun u hu => hcon u hu)
      rw [← Finset.card_biUnion] at h1
      · have h2 : (Us.biUnion (fun u => Bd.filter (fun q => q.1 ∈ m.A u))).card ≤ Bd.card := by
          apply Finset.card_le_card
          intro q hq
          obtain ⟨u, _, h⟩ := Finset.mem_biUnion.mp hq
          exact (Finset.mem_filter.mp h).1
        rw [smul_eq_mul] at h1; omega
      · intro u hu u' hu' hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro q hq hq'
        exact m.rowDisj u (hU u hu) u' (hU u' hu') hne _ (Finset.mem_filter.mp hq).2
          (Finset.mem_filter.mp hq').2
    have huM := hU u hu
    have two : ∀ q ∈ Bd, ∀ q' ∈ Bd, q.1 ∈ m.A u → q'.1 ∈ m.A u → q = q' := fun q hq q' hq' h h' =>
      Finset.card_le_one.mp hone q (Finset.mem_filter.mpr ⟨hq, h⟩) q' (Finset.mem_filter.mpr ⟨hq', h'⟩)
    obtain ⟨b, r, hr, hside⟩ : ∃ b r, (p.a u, r) ∉ Bd ∧ ∀ v ∈ p.side u b, (v, true) ∉ Bd := by
      by_cases h0 : (p.a u, true) ∈ Bd
      · refine ⟨true, false, fun h => ?_, fun v hv h => ?_⟩
        · have := two _ h0 _ h (p.mem huM) (p.mem huM)
          simp at this
        · have := two _ h0 _ h (p.mem huM) (p.side_sub huM hv)
          have h1 : p.a u = v := (Prod.ext_iff.mp this).1
          exact (List.nodup_cons.mp (p.side_path huM true).1).1 (h1 ▸ hv)
      · by_cases h1 : ∃ v ∈ p.side u false, (v, true) ∈ Bd
        · obtain ⟨v, hv, hvB⟩ := h1
          refine ⟨true, true, h0, fun w hw hwB => ?_⟩
          have := two _ hvB _ hwB (p.side_sub huM hv) (p.side_sub huM hw)
          have h2 : v = w := (Prod.ext_iff.mp this).1
          exact p.side_disj huM hv (h2 ▸ hw)
        · push Not at h1
          exact ⟨false, true, h0, h1⟩
    have hsideA := walk_side (p.side u b) (p.a u) r (p.side_path huM b).2
      (hXA (memX (u, r) hu)) hr (Or.inr (hp u huM)) hside
    obtain ⟨F, hFc, hF⟩ := p.many u huM b
    have c1 := hbadJ F (fun f hf => (hF f hf).1)
    have c2 : (F.filter (fun f => ∃ q ∈ Bd, q ∈ m.D f)).card ≤ Bd.card :=
      card_hit Bd m.D _ (fun i hi j hj hij => m.D_disj (hF i (Finset.mem_filter.mp hi).1).1
        (hF j (Finset.mem_filter.mp hj).1).1 hij) (fun j hj => (Finset.mem_filter.mp hj).2)
    have c3 : (F.filter (fun f => ∃ q ∈ Bd, q ∈ lay {v | v ∈ m.B (m.key u f)} true)).card ≤
        Bd.card := by
      refine card_hit Bd (fun f => lay {v | v ∈ m.B (m.key u f)} true) _ ?_
        (fun j hj => (Finset.mem_filter.mp hj).2)
      intro f hf f' hf' hne
      obtain ⟨a1, a2, _⟩ := hF f (Finset.mem_filter.mp hf).1
      obtain ⟨b1, b2, _⟩ := hF f' (Finset.mem_filter.mp hf').1
      exact Set.disjoint_left.mpr fun q h h' => m.gateDisj u huM f a1 a2 u huM f' b1 b2
        (fun e => hne (m.inj u huM f a1 a2 f' b1 b2 e)) _ h.1 h'.1
    obtain ⟨f, hfF, hfJ, hfD, hfB⟩ : ∃ f ∈ F, f ∈ J0 ∧ (∀ q ∈ m.D f, q ∉ Bd) ∧
        ∀ v ∈ m.B (m.key u f), (v, true) ∉ Bd := by
      by_contra hcon
      push Not at hcon
      have hsub : F ⊆ F.filter (fun j => j ∉ J0) ∪ (F.filter (fun f => ∃ q ∈ Bd, q ∈ m.D f) ∪
          F.filter (fun f => ∃ q ∈ Bd, q ∈ lay {v | v ∈ m.B (m.key u f)} true)) := by
        intro f hf
        simp only [Finset.mem_union, Finset.mem_filter]
        by_cases h1 : f ∈ J0
        · by_cases h2 : ∃ q ∈ Bd, q ∈ m.D f
          · exact Or.inr (Or.inl ⟨hf, h2⟩)
          · push Not at h2
            obtain ⟨v, hv, hvB⟩ := hcon f hf h1 (fun q hq hqB => h2 q hqB hq)
            exact Or.inr (Or.inr ⟨hf, _, hvB, hv, rfl⟩)
        · exact Or.inl ⟨hf, h1⟩
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le (F.filter (fun j => j ∉ J0))
        (F.filter (fun f => ∃ q ∈ Bd, q ∈ m.D f) ∪
          F.filter (fun f => ∃ q ∈ Bd, q ∈ lay {v | v ∈ m.B (m.key u f)} true))
      have h3 := Finset.card_union_le (F.filter (fun f => ∃ q ∈ Bd, q ∈ m.D f))
        (F.filter (fun f => ∃ q ∈ Bd, q ∈ lay {v | v ∈ m.B (m.key u f)} true))
      omega
    obtain ⟨hfM, huf, s, hs, hsB⟩ := hF f hfF
    have hgate : lay {v | v ∈ m.B (m.key u f)} true ⊆ (A : Set (V × Bool)) := by
      refine conn_sub (G := Free G N) (conn_restr (lay_conn (list_conn _
        (m.gatePath u huM f hfM huf).2) true) ?_) _ (a := (s, true)) ⟨hsB, rfl⟩ (hsideA s hs) ?_
      · rintro q ⟨_, h⟩; exact Or.inl h
      · rintro ⟨v, _⟩ ⟨hv, rfl⟩ hvA w _ hw
        exact bd_closed hvA (hfB v hv) hw
    obtain ⟨z, hz, hzA⟩ := m.meet2 u huM f hfM huf
    have hzf : (z, false) ∈ m.D f := Or.inl ⟨hzA, rfl⟩
    have hz1 : (z, false) ∈ A :=
      bd_closed (q := (z, true)) (hgate ⟨hz, rfl⟩) (hfB z hz) ⟨Or.inr ⟨rfl, by simp⟩, Or.inl rfl, hDR f hfJ hzf⟩
    have hDA : m.D f ⊆ (A : Set (V × Bool)) :=
      conn_sub (conn_restr (m.D_conn hfM) (hDR f hfJ)) _ hzf hz1
        (fun q hq hqA w _ hw => bd_closed hqA (hfD q hq) hw)
    intro j hj
    by_cases hjf : j = f
    · subst hjf; exact ⟨_, hzf, hz1⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := hDadj f hfJ j hj (Ne.symm hjf)
      exact ⟨b, hb, bd_closed (hDA ha) (hfD a ha) hab⟩
  obtain ⟨C, hC, hCd⟩ := rooted (Free G N) X m.D J0 (fun j hj => hDne j ((memJ j).mp hj).1)
    (fun j hj => conn_restr (m.D_conn ((memJ j).mp hj).1) (hDR j hj))
    (fun i hi j hj hij => m.D_disj ((memJ i).mp hi).1 ((memJ j).mp hj).1 hij) hDadj hXD hreal hJc
  refine ⟨fun r => C (p.a r.1, r.2), ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨c1, c2, j, hj, c3⟩ := hC _ (memX r hr)
    refine ⟨c1, restr_conn c2, fun v hv => ?_⟩
    obtain ⟨d, hd⟩ := hDne j ((memJ j).mp hj).1
    have hsub : C (p.a r.1, r.2) ⊆ R := restr_sub c2 c1 (c3 hd)
      (fun e => hXD _ (memX r hr) j hj (e ▸ hd))
    rcases hsub hv with h | h
    · simp at h
    · exact h
  · intro r r' hr hr' hne
    exact hCd _ (memX r hr) _ (memX r' hr') (fun e => hne (rootinj r r' hr hr' e))
  · intro r r' hr hr' hne
    obtain ⟨_, _, j, hj, c3⟩ := hC _ (memX r hr)
    obtain ⟨_, _, j', hj', c3'⟩ := hC _ (memX r' hr')
    have hd := hCd _ (memX r hr) _ (memX r' hr') (fun e => hne (rootinj r r' hr hr' e))
    have hjj : j ≠ j' := by
      rintro rfl
      obtain ⟨d, hd1⟩ := hDne j ((memJ j).mp hj).1
      exact Set.disjoint_left.mp hd (c3 hd1) (c3' hd1)
    obtain ⟨a, ha, b, hb, hab⟩ := m.D_adj ((memJ j).mp hj).1 ((memJ j').mp hj').1 hjj
    exact ⟨a, c3 ha, b, c3' hb, hab⟩

end ChenPrescribedParityMarker

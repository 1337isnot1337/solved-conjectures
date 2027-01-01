import Conjectures.KrillTreeErdosPosa.Tame
import Conjectures.KrillTreeErdosPosa.Unroot

/-!
# Theorems A and C

The equivalence of the six statements of Theorem A (`theoremA`), its supplement for cardinals above
the first `ω`-Erdős cardinal (`kappaEPP_of_arrow`, `properSelf_of_erdos`), and Theorem C
(`theoremC`).
-/

universe u

namespace KrillTreeErdosPosa

open Set Cardinal Order SimpleGraph Forest

/-- Theorem 5.2 in terms of the `κ`-EPP. -/
theorem kappaEPP_of_tame {V : Type u} {T : Forest V} {lam κ : Cardinal.{u}} (hlam : lam.IsRegular)
    (hlam' : ℵ₀ < lam) {r : V} (hr : ∀ v, T.lev v = 0 ↔ v = r) (hT : Tame T lam) (hκ : lam ≤ κ) :
    KappaEPP κ T.graph := by
  induction κ using Cardinal.inductionOn with
  | _ K =>
    refine kappaEPP_iff.2 fun W Γ hΓ => ?_
    obtain ⟨f, hf⟩ := exists_disjoint_copies hlam hlam' hr hT hκ Γ hΓ
    refine ⟨f, fun i j hij => Set.disjoint_left.2 ?_⟩
    rintro _ ⟨v, rfl⟩ ⟨w, hw⟩
    exact hf i j hij v w hw.symm

/-- If the partition relation holds for `κ`, every tree, of any size, has the `κ`-EPP. -/
theorem kappaEPP_of_arrow {κ : Cardinal.{u}} (h : Arrow κ) {V : Type u} {G : SimpleGraph V}
    (hG : G.IsTree) : KappaEPP κ G := by
  obtain ⟨lam, hlam, hκ⟩ := exists_isErdosCardinal h
  obtain ⟨r⟩ := hG.connected.nonempty
  obtain ⟨T, rfl, hT⟩ := ofTree hG r
  exact kappaEPP_of_tame hlam.isRegular hlam.aleph0_lt hT (tame_of_erdos hlam T) hκ

/-! ### Shifting branches -/

/-- If infinitely many branches at children of one vertex form an increasing sequence, the tree is a
proper subgraph of itself. -/
theorem properSelf_of_branches {V : Type u} {T : Forest V} {v : V} {c : ℕ → V}
    (hc : ∀ n, T.Child v (c n)) (hinj : Function.Injective c)
    (hle : ∀ n, BLe T (c n) T (c (n + 1))) : ProperSelf T.graph := by
  classical
  choose g hg using hle
  have huniq : ∀ {m n x}, T.Desc (c m) x → T.Desc (c n) x → m = n := fun h1 h2 =>
    hinj (disjoint_children (hc _) (hc _) h1 h2)
  let F : V → V := fun x => if h : ∃ n, T.Desc (c n) x then g h.choose x else x
  have hF : ∀ n x, T.Desc (c n) x → F x = g n x := fun n x h => by
    have h' : ∃ n, T.Desc (c n) x := ⟨n, h⟩
    simp only [F, h', ↓reduceDIte]
    rw [huniq h'.choose_spec h]
  have hF' : ∀ x, (¬ ∃ n, T.Desc (c n) x) → F x = x := fun x h => by simp only [F, h, ↓reduceDIte]
  have hv : ¬ ∃ n, T.Desc (c n) v := fun ⟨n, h⟩ => by
    have h1 := h.lev_le
    have h2 := (hc n).lev
    omega
  have hadj : ∀ a b, T.Child a b → T.Child (F a) (F b) := by
    rintro a b ⟨hb, rfl⟩
    by_cases h : ∃ n, T.Desc (c n) b
    · obtain ⟨n, hn⟩ := h
      by_cases hbn : b = c n
      · rw [hbn, (hc n).2, hF' v hv, hF n _ (T.desc_refl _), (hg n).root]
        exact hc (n + 1)
      · rw [hF n b hn, hF n _ (hn.of_ne hbn).2]
        exact (hg n).child b hn hbn
    · rw [hF' b h, hF' _ fun ⟨n, hn⟩ => h ⟨n, hn.trans (T.desc_par b)⟩]
      exact ⟨hb, rfl⟩
  have hinjF : Function.Injective F := by
    intro a b hab
    by_cases ha : ∃ n, T.Desc (c n) a <;> by_cases hb : ∃ n, T.Desc (c n) b
    · obtain ⟨m, hm⟩ := ha
      obtain ⟨n, hn⟩ := hb
      rw [hF m a hm, hF n b hn] at hab
      have h1 := (hg m).desc a hm
      rw [hab] at h1
      obtain rfl : m = n := by simpa using huniq h1 ((hg n).desc b hn)
      exact (hg m).inj hm hn hab
    · obtain ⟨m, hm⟩ := ha
      rw [hF m a hm, hF' b hb] at hab
      exact absurd ⟨m + 1, hab ▸ (hg m).desc a hm⟩ hb
    · obtain ⟨n, hn⟩ := hb
      rw [hF' a ha, hF n b hn] at hab
      exact absurd ⟨n + 1, hab ▸ (hg n).desc b hn⟩ ha
    · rwa [hF' a ha, hF' b hb] at hab
  refine ⟨⟨⟨F, fun {a b} h => h.imp (hadj a b) (hadj b a)⟩, hinjF⟩, fun hs => ?_⟩
  obtain ⟨a, ha⟩ := hs (c 0)
  change F a = c 0 at ha
  by_cases h : ∃ n, T.Desc (c n) a
  · obtain ⟨n, hn⟩ := h
    rw [hF n a hn] at ha
    have h1 := (hg n).desc a hn
    rw [ha] at h1
    exact absurd (huniq h1 (T.desc_refl (c 0))) (Nat.succ_ne_zero n)
  · rw [hF' a h] at ha
    exact h ⟨0, ha ▸ T.desc_refl _⟩

/-- A large tree has a vertex with many children. -/
theorem exists_many_children {V : Type u} {T : Forest V} {r : V} (hr : ∀ v, T.lev v = 0 → v = r)
    {lam : Cardinal.{u}} (hlam : lam.IsRegular) (hlam' : ℵ₀ < lam) (hV : lam ≤ #V) :
    ∃ v, lam ≤ #{c | T.Child v c} := by
  by_contra h
  push Not at h
  have h1 : #(Cl (fun v => {c | T.Child v c}) {r}) < lam :=
    card_Cl_lt hlam hlam' h (by rw [mk_singleton]; exact one_lt_aleph0.trans hlam')
  have h2 : Cl (fun v => {c | T.Child v c}) {r} = Set.univ := eq_univ_of_forall fun v => by
    refine Desc.rec_child (v := r) (P := fun x => x ∈ Cl (fun v => {c | T.Child v c}) {r})
      (subset_Cl _ _ rfl) (fun x hx hne ih => ?_) v (desc_of_root hr v)
    exact Cl_closed _ _ _ ih (hx.child hne)
  rw [h2, mk_univ] at h1
  exact h1.not_ge hV

/-- Every tree whose size is at least the first `ω`-Erdős cardinal is a proper subgraph of itself. -/
theorem properSelf_of_erdos {lam : Cardinal.{u}} (hlam : IsErdosCardinal lam) {V : Type u}
    {G : SimpleGraph V} (hG : G.IsTree) (hV : lam ≤ #V) : ProperSelf G := by
  obtain ⟨r⟩ := hG.connected.nonempty
  obtain ⟨T, rfl, hT⟩ := ofTree hG r
  obtain ⟨v, hv⟩ := exists_many_children (fun v h => (hT v).1 h) hlam.isRegular hlam.aleph0_lt hV
  rw [← mk_ord_toType lam] at hv
  obtain ⟨e⟩ := hv
  have hα : ErdosProp lam.ord.ToType := arrow_mk.1 (by rw [mk_ord_toType]; exact hlam.1)
  obtain ⟨x, hx, h⟩ := exists_increasing_branches hα T fun i => (e i).1
  exact properSelf_of_branches (fun n => (e (x n)).2)
    (fun a b h => hx.injective (e.injective (Subtype.ext h))) fun n => h n (n + 1) n.lt_succ_self

/-- If the partition relation holds, one of `κ` trees embeds in another. -/
theorem not_antichain_of_arrow {κ : Cardinal.{u}} (h : Arrow κ) {V : κ.out → Type u}
    {G : ∀ i, SimpleGraph (V i)} (hG : ∀ i, (G i).IsTree) : ¬ Antichain G := by
  intro hA
  have hne : ∀ i, Nonempty (V i) := fun i => (hG i).connected.nonempty
  choose T hT hT' using fun i => ofTree (hG i) (hne i).some
  have hα : ErdosProp κ.ord.ToType := arrow_mk.1 (by rwa [mk_ord_toType])
  obtain ⟨e⟩ := Cardinal.eq.1 ((mk_ord_toType κ).trans (mk_out κ).symm)
  obtain ⟨x, hx, h⟩ := exists_increasing_branches hα (Forest.sigma T) fun i =>
    ⟨e i, (hne (e i)).some⟩
  obtain ⟨f, -⟩ := BLe.copy (fun v h => (hT' _ v).1 h) (h 0 1 Nat.zero_lt_one).of_sigma
  rw [hT, hT] at f
  exact hA _ _ (e.injective.ne (hx Nat.zero_lt_one).ne) ⟨f⟩

/-- **Theorem A.** For every infinite cardinal `κ` the six statements are equivalent: the partition
relation fails for `κ`; there is a subgraph-antichain of `κ` rayless trees of size `κ`; there is a
subgraph-antichain of `κ` trees; some rayless tree does not have the `κ`-EPP; some tree does not
have the `κ`-EPP; some tree of size `κ` is not a proper subgraph of itself. -/
theorem theoremA {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    List.TFAE [¬ Arrow κ,
      ∃ (V : κ.out → Type u) (G : ∀ i, SimpleGraph (V i)), (∀ i, #(V i) = κ) ∧
        (∀ i, (G i).IsTree) ∧ (∀ i, Rayless (G i)) ∧ Antichain G,
      ∃ (V : κ.out → Type u) (G : ∀ i, SimpleGraph (V i)), (∀ i, (G i).IsTree) ∧ Antichain G,
      ∃ (V : Type u) (G : SimpleGraph V), G.IsTree ∧ Rayless G ∧ ¬ KappaEPP κ G,
      ∃ (V : Type u) (G : SimpleGraph V), G.IsTree ∧ ¬ KappaEPP κ G,
      ∃ (V : Type u) (G : SimpleGraph V), G.IsTree ∧ #V = κ ∧ ¬ ProperSelf G] := by
  have : Infinite κ.out := infinite_iff.2 (by rwa [mk_out])
  tfae_have 1 → 2 := exists_antichain hκ
  tfae_have 2 → 3 := fun ⟨V, G, _, h1, _, h2⟩ => ⟨V, G, h1, h2⟩
  tfae_have 3 → 1 := fun ⟨_, _, h1, h2⟩ h => not_antichain_of_arrow h h1 h2
  tfae_have 2 → 4 := by
    rintro ⟨V, G, -, h1, h2, h3⟩
    obtain ⟨T, hT, hT', hT'', -⟩ := exists_tree_not_epp (K := κ.out) h1 h3
    rw [mk_out] at hT''
    exact ⟨_, T, hT, hT' h2, hT''⟩
  tfae_have 4 → 5 := fun ⟨V, G, h1, _, h2⟩ => ⟨V, G, h1, h2⟩
  tfae_have 5 → 1 := fun ⟨_, _, h1, h2⟩ h => h2 (kappaEPP_of_arrow h h1)
  tfae_have 2 → 6 := by
    rintro ⟨V, G, h1, h2, -, h3⟩
    obtain ⟨T, hT, hT'⟩ := exists_tree_not_properSelf (K := κ.out) rfl
      (fun i => (h1 i).trans (mk_out κ).symm) h2 h3
    exact ⟨_, T, hT, card_chain.trans (mk_out κ), hT'⟩
  tfae_have 6 → 1 := by
    rintro ⟨V, G, h1, h2, h3⟩ h
    obtain ⟨lam, hlam, hκ⟩ := exists_isErdosCardinal h
    exact h3 (properSelf_of_erdos hlam h1 (hκ.trans h2.ge))
  tfae_finish

/-! ### Theorem C -/

theorem join_tame {ι K : Type u} [Infinite ι] {V : ι → Type u} {F : ∀ i, Forest (V i)}
    (hV : ∀ i, #(V i) ≤ #ι) : Tame (joinForest K F) (succ #ι) := by
  intro μ hμ hμr v
  have hι : #ι < μ := succ_le_iff.1 hμ
  let A : Set (JV V K) := range JV.m ∪ range fun x : Σ i, V i => JV.t x.1 x.2
  let B : Set (JV V K) := {c | (joinForest K F).Child v c ∧ Poor (joinForest K F) μ c} ∩
    {c | ∃ i x k, v = .t i x ∧ c = .l i x k}
  have hsub : {c | (joinForest K F).Child v c ∧ Poor (joinForest K F) μ c} ⊆ A ∪ B := by
    intro c hc
    rcases joinForest_child.1 hc.1 with ⟨i, -, rfl⟩ | ⟨i, x, -, -, rfl⟩ | ⟨i, x, y, -, -, rfl⟩ |
      ⟨i, x, k, h1, h2⟩
    · exact Or.inl (Or.inl ⟨i, rfl⟩)
    · exact Or.inl (Or.inr ⟨⟨i, x⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨⟨i, y⟩, rfl⟩)
    · exact Or.inr ⟨hc, i, x, k, h1, h2⟩
  have hA : #A < μ := by
    refine (mk_union_le _ _).trans_lt (add_lt_of_lt hμr.aleph0_le (mk_range_le.trans_lt hι)
      (mk_range_le.trans_lt ?_))
    rw [mk_sigma]
    refine ((sum_le_mk_mul_iSup _).trans ?_).trans_lt hι
    exact mul_le_of_le (aleph0_le_mk ι) le_rfl (ciSup_le' hV)
  have hB : #B < μ := by
    rcases B.eq_empty_or_nonempty with h | ⟨_, ⟨hc, hpoor⟩, i, x, k, rfl, rfl⟩
    · rw [h, mk_set_eq_zero_iff.2 rfl]; exact hμr.pos
    have hleaf : ∀ k' : K, BLe (joinForest K F) (.l i x k) (joinForest K F) (.l i x k') := by
      intro k'
      have hd : ∀ y, (joinForest K F).Desc (.l i x k) y → y = .l i x k := by
        refine Desc.rec_child rfl fun y hy hne ih => ?_
        have h1 := hy.child hne
        rw [ih] at h1
        rcases joinForest_child.1 h1 with ⟨_, h, -⟩ | ⟨_, _, -, h, -⟩ | ⟨_, _, _, -, h, -⟩ |
          ⟨_, _, _, h, -⟩ <;> cases h
      exact ⟨fun _ => .l i x k', rfl, fun y hy hne => absurd (hd y hy) hne, fun y hy z hz _ =>
        (hd y hy).trans (hd z hz).symm⟩
    have hK : #K < μ := by
      refine lt_of_le_of_lt ?_ hpoor
      refine mk_le_of_injective (f := fun k' => ⟨.l i x k', ?_, hleaf k'⟩) fun a b h => ?_
      · rw [hc.2]
        exact joinForest_child.2 (Or.inr (Or.inr (Or.inr ⟨i, x, k', rfl, rfl⟩)))
      · cases congrArg Subtype.val h; rfl
    refine lt_of_le_of_lt ?_ hK
    refine (mk_le_mk_of_subset (t := range (JV.l i x)) ?_).trans mk_range_le
    rintro _ ⟨-, i', x', k', h, rfl⟩
    cases h
    exact ⟨k', rfl⟩
  exact (mk_le_mk_of_subset hsub).trans_lt ((mk_union_le _ _).trans_lt
    (add_lt_of_lt hμr.aleph0_le hA hB))

/-- **Theorem C.** Let `μ < κ` be infinite cardinals such that the partition relation fails for `μ`.
There is a rayless tree of size `κ` that has the `κ`-EPP but neither the `μ`-EPP nor the EPP. -/
theorem theoremC {μ κ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hμκ : μ < κ) (h : ¬ Arrow μ) :
    ∃ (V : Type u) (G : SimpleGraph V), G.IsTree ∧ Rayless G ∧ #V = κ ∧ KappaEPP κ G ∧
      ¬ KappaEPP μ G ∧ ¬ EPP G := by
  obtain ⟨V, G, hV, hG, hr, hA⟩ := exists_antichain hμ h
  have h1 : Infinite μ.out := infinite_iff.2 (by rwa [mk_out])
  have h2 : Infinite κ.out := infinite_iff.2 (by rw [mk_out]; exact hμ.trans hμκ.le)
  have hne : ∀ i, Nonempty (V i) := fun i => (hG i).connected.nonempty
  choose F hF hF' using fun i => ofTree (hG i) (hne i).some
  have hr' : ∀ v, (joinForest κ.out F).lev v = 0 ↔ v = .r := fun v => by
    rcases v <;> simp [joinForest]
  have h3 := join_not_epp (K := κ.out) (t := fun i => (hne i).some) (fun i => (hG i).connected) hA
  have h4 := joinForest_graph (K := κ.out) hF'
  simp_rw [hF] at h4
  rw [← h4, mk_out] at h3
  refine ⟨_, (joinForest κ.out F).graph, isTree _ .r fun v => (hr' v).1,
    joinForest_rayless fun i => by rw [hF]; exact hr i, ?_, ?_, h3⟩
  · refine le_antisymm ?_ ?_
    · have h5 : #(JV V κ.out) ≤ #(JV (fun _ : κ.out => κ.out) κ.out) := by
        have hι : #μ.out ≤ #κ.out := by rw [mk_out, mk_out]; exact hμκ.le
        obtain ⟨e⟩ := hι
        have hx : ∀ i, Nonempty (V i ↪ κ.out) := fun i => by
          change #(V i) ≤ #κ.out
          rw [hV, mk_out]; exact hμκ.le
        let g := fun i => (hx i).some
        refine mk_le_of_injective (f := fun
          | .r => .r
          | .m i => .m (e i)
          | .t i x => .t (e i) (g i x)
          | .l i x k => .l (e i) (g i x) k) ?_
        rintro (_ | i | ⟨i, x⟩ | ⟨i, x, k⟩) (_ | j | ⟨j, y⟩ | ⟨j, y, k'⟩) h
        all_goals simp only [reduceCtorEq, JV.m.injEq, JV.t.injEq, JV.l.injEq,
          EmbeddingLike.apply_eq_iff_eq] at h
        · rfl
        · rw [h]
        · obtain ⟨rfl, h⟩ := h
          rw [(g i).injective (eq_of_heq h)]
        · obtain ⟨rfl, h, rfl⟩ := h
          rw [(g i).injective (eq_of_heq h)]
      exact h5.trans_eq (card_join (hμ.trans hμκ.le) (mk_out κ) (mk_out κ).le
        fun _ => (mk_out κ).le)
    · obtain ⟨i⟩ : Nonempty μ.out := inferInstance
      calc κ = #κ.out := (mk_out κ).symm
        _ ≤ _ := mk_le_of_injective (f := fun k => JV.l i (hne i).some k) fun a b h => by
            cases h; rfl
  · have h5 := join_tame (K := κ.out) (F := F) fun i => by rw [hV, mk_out]
    rw [mk_out] at h5
    exact kappaEPP_of_tame (isRegular_succ hμ) (lt_succ_of_le hμ) hr' h5 (succ_le_of_lt hμκ)

end KrillTreeErdosPosa

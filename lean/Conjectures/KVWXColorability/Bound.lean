import Conjectures.KVWXColorability.Glue

/-!
# The bound for one edge set

`signed_bound`: the sum of the weights of all valid configurations on a test graph with `t`
vertices and `m` edges is at most `n^(-b t) exp (K (t log (2+t) + m))`.
-/

open Finset SimpleGraph
open scoped BigOperators

namespace KVWXColorability

variable {n q T : ℕ}

/-! ### Separated configurations -/

lemma exists_mem_sym2 (e : Sym2 (Fin n)) : ∃ v, v ∈ e := by
  induction e using Sym2.ind with
  | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩

lemma maxBlocks_sep (C : Finset (Fin n)) {S₁ S₂ : Finset (Sym2 (Fin n))}
    (h₁ : ∀ e ∈ S₁, ∀ v ∈ e, v ∉ C) (h₂ : ∀ e ∈ S₂, ∀ v ∈ e, v ∈ C) :
    maxBlocks (S₁ ∪ S₂) = maxBlocks S₁ ∪ maxBlocks S₂ := by
  have split : ∀ B ⊆ S₁ ∪ S₂, IsBlock B → B ⊆ S₁ ∨ B ⊆ S₂ := by
    intro B hB hb
    by_cases h : ∃ e ∈ B, ∃ v ∈ e, v ∈ C
    swap
    · refine Or.inl fun e he => (mem_union.1 (hB he)).resolve_right fun h2 => ?_
      obtain ⟨v, hv⟩ := exists_mem_sym2 e
      exact h ⟨e, he, v, hv, h₂ e h2 v hv⟩
    refine Or.inr ?_
    obtain ⟨e₀, he₀, v, hv, hvC⟩ := h
    have key : ∀ a b, (fromEdgeSet (B : Set (Sym2 (Fin n)))).Walk a b → a ∈ C → b ∈ C := by
      intro a b p
      induction p with
      | nil => exact id
      | @cons a c b hadj p ih =>
        intro ha
        rw [fromEdgeSet_adj] at hadj
        refine ih ?_
        rcases mem_union.1 (hB (mem_coe.1 hadj.1)) with h | h
        · exact absurd ha (h₁ _ h a (Sym2.mem_mk_left _ _))
        · exact h₂ _ h c (Sym2.mem_mk_right _ _)
    intro e he
    obtain ⟨w, hw⟩ := exists_mem_sym2 e
    obtain ⟨p⟩ := hb.conn v (mem_verts.2 ⟨_, he₀, hv⟩) w (mem_verts.2 ⟨_, he, hw⟩)
    have hwC := key v w p hvC
    exact (mem_union.1 (hB he)).resolve_left fun h => h₁ e h w hw hwC
  have cross : ∀ B : Finset (Sym2 (Fin n)), IsBlock B → B ⊆ S₁ → B ⊆ S₂ → False := by
    intro B hb ha hc
    obtain ⟨e, he⟩ := hb.nonempty
    obtain ⟨v, hv⟩ := exists_mem_sym2 e
    exact h₁ e (ha he) v hv (h₂ e (hc he) v hv)
  ext M
  rw [mem_union, mem_maxBlocks, mem_maxBlocks, mem_maxBlocks]
  constructor
  · rintro ⟨hM, hb, hm⟩
    rcases split M hM hb with h | h
    · exact Or.inl ⟨h, hb, fun N hN => hm N (hN.trans subset_union_left)⟩
    · exact Or.inr ⟨h, hb, fun N hN => hm N (hN.trans subset_union_right)⟩
  · rintro (⟨hM, hb, hm⟩ | ⟨hM, hb, hm⟩)
    · refine ⟨hM.trans subset_union_left, hb, fun N hN hNb hMN => ?_⟩
      rcases split N hN hNb with h | h
      · exact hm N h hNb hMN
      · exact (cross M hb hM (hMN.trans h)).elim
    · refine ⟨hM.trans subset_union_right, hb, fun N hN hNb hMN => ?_⟩
      rcases split N hN hNb with h | h
      · exact (cross M hb (hMN.trans h) hM).elim
      · exact hm N h hNb hMN

lemma pieces_glue {C : Finset (Fin n)} {κ l : Config n} (h : Sep C κ l) :
    pieces (glue κ l) = pieces κ ∪ pieces l := by
  have h1 : maxBlocks (glue κ l).1 = maxBlocks κ.1 ∪ maxBlocks l.1 :=
    maxBlocks_sep C h.outS h.inS
  unfold pieces
  rw [h1, occ_glue, image_union, image_union, union_union_union_comm]

lemma glue_inj {C : Finset (Fin n)} {κ l κ' l' : Config n} (h : Sep C κ l) (h' : Sep C κ' l')
    (e : glue κ l = glue κ' l') : κ = κ' ∧ l = l' := by
  have e1 : κ.1 ∪ l.1 = κ'.1 ∪ l'.1 := congrArg Prod.fst e
  have e2 : ∀ i, (glue κ l).2 i = (glue κ' l').2 i := fun i => by rw [e]
  have S : ∀ {κ₁ l₁ κ₂ l₂ : Config n}, Sep C κ₁ l₁ → Sep C κ₂ l₂ → κ₁.1 ∪ l₁.1 = κ₂.1 ∪ l₂.1 →
      κ₁.1 ⊆ κ₂.1 ∧ l₁.1 ⊆ l₂.1 := by
    intro κ₁ l₁ κ₂ l₂ a b hu
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> obtain ⟨v, hv⟩ := exists_mem_sym2 x
    · have : x ∈ κ₂.1 ∪ l₂.1 := hu ▸ mem_union_left _ hx
      exact (mem_union.1 this).resolve_right fun c => a.outS x hx v hv (b.inS x c v hv)
    · have : x ∈ κ₂.1 ∪ l₂.1 := hu ▸ mem_union_right _ hx
      exact (mem_union.1 this).resolve_left fun c => b.outS x c v hv (a.inS x hx v hv)
  refine ⟨Prod.ext (Subset.antisymm (S h h' e1).1 (S h' h e1.symm).1) (funext fun i => ?_),
    Prod.ext (Subset.antisymm (S h h' e1).2 (S h' h e1.symm).2) (funext fun i => ?_)⟩
  · by_cases hi : i ∈ C
    · rw [h.outi i hi, h'.outi i hi]
    · rw [← h.glue_out hi, ← h'.glue_out hi, e2]
  · by_cases hi : i ∈ C
    · rw [← h.glue_in hi, ← h'.glue_in hi, e2]
    · rw [h.ini i hi, h'.ini i hi]

/-! ### Configurations with prescribed tree classes -/

/-- No selected block meets `X`. -/
def Avoids (κ : Config n) (X : Finset (Fin n)) : Prop := ∀ i, ∀ B ∈ κ.2 i, Disjoint (verts B) X

/-- Valid configurations avoiding `X` whose tree classes are exactly `Z`. -/
noncomputable def fib (T : ℕ) (F : Finset (Sym2 (Fin n))) (X : Finset (Fin n))
    (Z : Finset (Finset (Fin n))) : Finset (Config n) := by
  classical exact (valids T F).filter (fun κ => Avoids κ X ∧ trees T F κ = Z)

lemma mem_fib {F : Finset (Sym2 (Fin n))} {X : Finset (Fin n)} {Z : Finset (Finset (Fin n))}
    {κ : Config n} : κ ∈ fib T F X Z ↔ Valid T F κ ∧ Avoids κ X ∧ trees T F κ = Z := by
  classical rw [fib, mem_filter, mem_valids]

section Component

variable {F : Finset (Sym2 (Fin n))} {C : Finset (Fin n)} (hF : ∀ e ∈ F, ¬ e.IsDiag)
  (hC : IsComp F C) (hCs : C.card ≤ T + 1)
include hF hC

omit hF in
lemma sep_loc {κ : Config n} (hκ : Valid T (outE F C) κ) (hav : Avoids κ C)
    (a : Finset (Sym2 (Fin n)) → Option (Fin n)) (ha : a ∈ assigns (inE F C)) :
    Sep C κ (loc (inE F C) a) := by
  have hv : ∀ M ∈ maxBlocks (inE F C), verts M ⊆ C := fun M hM =>
    (verts_mono (mem_maxBlocks.1 hM).1).trans hC.verts_in.subset
  refine ⟨fun e he => (mem_filter.1 (hκ.S_sub he)).2, hav, fun i hi => ?_,
    fun e he => (mem_filter.1 (loc_S_sub he)).2, fun i B hB => hv B (mem_filter.1 hB).1,
    fun i hi => eq_empty_of_forall_notMem fun M hM => hi ?_⟩
  · refine eq_empty_of_forall_notMem fun B hB => ?_
    exact disjoint_left.1 (hav i B hB) ((hκ.coll i).root B hB) hi
  · obtain ⟨hM, hMa⟩ := mem_filter.1 hM
    have := (mem_assigns.1 ha).1 M hM
    rw [hMa] at this
    exact hv M hM (some_mem_insertNone.1 this)

include hCs in
/-- Gluing a local configuration adds exactly the tree class `C`. -/
lemma trees_glue {κ : Config n} (hκ : Valid T (outE F C) κ) (hav : Avoids κ C)
    {a : Finset (Sym2 (Fin n)) → Option (Fin n)} (ha : a ∈ assigns (inE F C)) :
    trees T F (glue κ (loc (inE F C) a)) = insert C (trees T (outE F C) κ) := by
  set G := inE F C with hG
  set F' := outE F C with hF'
  set l := loc G a with hl
  have hsep : Sep C κ l := sep_loc hC hκ hav a ha
  have hGd : ∀ e ∈ G, ¬ e.IsDiag := fun e he => hF e (mem_filter.1 he).1
  have hF'd : ∀ e ∈ F', ¬ e.IsDiag := fun e he => hF e (mem_filter.1 he).1
  have hvG : verts G = C := hC.verts_in
  have hvF' : verts F' = verts F \ C := hC.verts_out
  have hlv : Valid T G l := loc_valid hGd (hvG ▸ hCs) ha
  have hvisk : ∀ p ∈ pieces κ, vis F p = vis F' p := by
    intro p hp
    have hd : Disjoint (verts p.2) C := by
      obtain ⟨o, B⟩ := p
      cases o with
      | none =>
        rw [mem_pieces_none, mem_maxBlocks] at hp
        refine disjoint_left.2 fun v hv => ?_
        obtain ⟨e, he, hve⟩ := mem_verts.1 hv
        exact hsep.outS e (hp.1 he) v hve
      | some i => exact hav i B (mem_pieces_some.1 hp)
    unfold vis
    rw [hvF']
    ext v
    simp only [mem_inter, mem_sdiff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, disjoint_left.1 hd h1⟩, fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩
  have hpl : ∀ p ∈ pieces l, p.2 ∈ maxBlocks G := by
    intro p hp
    rw [hl, pieces_loc] at hp
    obtain ⟨M, hM, rfl⟩ := mem_image.1 hp
    exact hM
  have hvisl : ∀ p ∈ pieces l, vis F p = verts p.2 ∧ vis G p = verts p.2 ∧ verts p.2 ⊆ C := by
    intro p hp
    have h1 : verts p.2 ⊆ C := (verts_mono (mem_maxBlocks.1 (hpl p hp)).1).trans hvG.subset
    exact ⟨inter_eq_left.2 (h1.trans hC.sub), inter_eq_left.2 (hvG ▸ h1), h1⟩
  have hadj : ∀ x y, (link F (glue κ l)).Adj x y ↔ (link F' κ).Adj x y ∨ (link G l).Adj x y := by
    intro x y
    change (x ≠ y ∧ ∃ p ∈ pieces (glue κ l), x ∈ vis F p ∧ y ∈ vis F p) ↔
      (x ≠ y ∧ ∃ p ∈ pieces κ, x ∈ vis F' p ∧ y ∈ vis F' p) ∨
        (x ≠ y ∧ ∃ p ∈ pieces l, x ∈ vis G p ∧ y ∈ vis G p)
    rw [← and_or_left, pieces_glue hsep]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨p, hp, h⟩
      rcases mem_union.1 hp with hp | hp
      · exact Or.inl ⟨p, hp, hvisk p hp ▸ h⟩
      · refine Or.inr ⟨p, hp, ?_⟩
        rwa [(hvisl p hp).2.1, ← (hvisl p hp).1]
    · rintro (⟨p, hp, h⟩ | ⟨p, hp, h⟩)
      · exact ⟨p, mem_union_left _ hp, (hvisk p hp).symm ▸ h⟩
      · refine ⟨p, mem_union_right _ hp, ?_⟩
        rwa [(hvisl p hp).1, ← (hvisl p hp).2.1]
  have hout : ∀ x y, (link F' κ).Adj x y → x ∉ C ∧ y ∉ C := by
    rintro x y ⟨_, p, _, hx, hy⟩
    have h1 := (mem_inter.1 hx).2
    have h2 := (mem_inter.1 hy).2
    rw [hvF', mem_sdiff] at h1 h2
    exact ⟨h1.2, h2.2⟩
  have hin : ∀ x y, (link G l).Adj x y → x ∈ C ∧ y ∈ C := by
    rintro x y ⟨_, p, _, hx, hy⟩
    exact ⟨hvG ▸ (mem_inter.1 hx).2, hvG ▸ (mem_inter.1 hy).2⟩
  have hGreach : ∀ x ∈ C, ∀ y ∈ C, (link G l).Reachable x y := by
    intro x hx y hy
    obtain ⟨p⟩ := hC.conn x hx y hy
    clear hx hy
    induction p with
    | nil => exact .refl _
    | @cons a c b h p ih =>
      rw [fromEdgeSet_adj] at h
      refine Reachable.trans (Adj.reachable ?_) ih
      obtain ⟨pc, hpc, he⟩ := hlv.cover hGd (mem_coe.1 h.1)
      refine ⟨h.2, pc, hpc, mem_inter.2 ⟨?_, ?_⟩, mem_inter.2 ⟨?_, ?_⟩⟩
      exacts [mem_verts.2 ⟨_, he, Sym2.mem_mk_left _ _⟩,
        mem_verts.2 ⟨_, mem_coe.1 h.1, Sym2.mem_mk_left _ _⟩,
        mem_verts.2 ⟨_, he, Sym2.mem_mk_right _ _⟩,
        mem_verts.2 ⟨_, mem_coe.1 h.1, Sym2.mem_mk_right _ _⟩]
  have hclsC : ∀ v ∈ C, cls F (glue κ l) v = C := by
    intro v hv
    have key : ∀ x y, (link F (glue κ l)).Walk x y → x ∈ C → y ∈ C := by
      intro x y p
      induction p with
      | nil => exact id
      | @cons x z y h p ih =>
        intro hx
        rcases (hadj x z).1 h with h | h
        exacts [absurd hx (hout _ _ h).1, ih (hin _ _ h).2]
    ext w
    rw [mem_cls]
    constructor
    · rintro ⟨_, ⟨p⟩⟩
      exact key v w p hv
    · intro hw
      exact ⟨hC.sub hw, (hGreach v hv w hw).mono fun x y h => (hadj x y).2 (Or.inr h)⟩
  have hclsO : ∀ v ∈ verts F', cls F (glue κ l) v = cls F' κ v := by
    intro v hv
    have hvC : v ∉ C := by rw [hvF', mem_sdiff] at hv; exact hv.2
    have key : ∀ x y, (link F (glue κ l)).Walk x y → x ∉ C →
        y ∉ C ∧ (link F' κ).Reachable x y := by
      intro x y p
      induction p with
      | nil => exact fun h => ⟨h, .refl _⟩
      | @cons x z y h p ih =>
        intro hx
        rcases (hadj x z).1 h with h | h
        · obtain ⟨h1, h2⟩ := ih (hout _ _ h).2
          exact ⟨h1, h.reachable.trans h2⟩
        · exact absurd (hin _ _ h).1 hx
    ext w
    rw [mem_cls, mem_cls, hvF']
    constructor
    · rintro ⟨hw, ⟨p⟩⟩
      obtain ⟨h1, h2⟩ := key v w p hvC
      exact ⟨mem_sdiff.2 ⟨hw, h1⟩, h2⟩
    · rintro ⟨hw, h⟩
      exact ⟨(mem_sdiff.1 hw).1, h.mono fun x y h => (hadj x y).2 (Or.inl h)⟩
  have hpcsC : pcs F (glue κ l) C = pieces l := by
    ext p
    rw [pcs, mem_filter, pieces_glue hsep, mem_union]
    constructor
    · rintro ⟨hp | hp, h⟩
      · have h2 := (hκ.piece_block hF'd hp).2
        rw [← hvisk p hp] at h2
        obtain ⟨v, hv⟩ := card_pos.1 (Nat.zero_lt_two.trans_le h2)
        have hvC := h hv
        rw [hvisk p hp] at hv
        have := (mem_inter.1 hv).2
        rw [hvF', mem_sdiff] at this
        exact absurd hvC this.2
      · exact hp
    · intro hp
      exact ⟨Or.inr hp, (hvisl p hp).1 ▸ (hvisl p hp).2.2⟩
  have hpcsO : ∀ J, Disjoint J C → pcs F (glue κ l) J = pcs F' κ J := by
    intro J hJ
    ext p
    rw [pcs, pcs, mem_filter, mem_filter, pieces_glue hsep, mem_union]
    constructor
    · rintro ⟨hp | hp, h⟩
      · exact ⟨hp, hvisk p hp ▸ h⟩
      · have h2 := (hlv.piece_block hGd hp).2
        rw [(hvisl p hp).2.1] at h2
        obtain ⟨v, hv⟩ := card_pos.1 (Nat.zero_lt_two.trans_le h2)
        exact absurd ((hvisl p hp).2.2 hv) (disjoint_left.1 hJ (h ((hvisl p hp).1.symm ▸ hv)))
    · rintro ⟨hp, h⟩
      exact ⟨Or.inl hp, (hvisk p hp).symm ▸ h⟩
  have hsumC : ∑ p ∈ pcs F (glue κ l) C, ((vis F p).card - 1) + 1 ≤ C.card := by
    rw [hpcsC, sum_congr rfl (g := fun p => (verts p.2).card - 1)
      (fun p hp => by rw [(hvisl p hp).1]), hl, pieces_loc, sum_image
      (f := fun p : Piece n => (verts p.2).card - 1)
      (fun x _ y _ h => (Prod.mk.inj h).2)]
    obtain ⟨v, hv⟩ := hC.nonempty
    obtain ⟨e, he, hve⟩ := mem_verts.1 (hvG.symm ▸ hv : v ∈ verts G)
    have hb : IsBlock ({e} : Finset (Sym2 (Fin n))) := by
      have hd := hGd e he
      clear hve
      induction e using Sym2.ind with
      | _ x y => exact isBlock_singleton (by simpa using hd)
    obtain ⟨M0, hM0, _⟩ := exists_maxBlock (singleton_subset_iff.2 he) hb
    have h1 := maxBlocks_forest G (maxBlocks G) (Subset.refl _) ⟨M0, hM0⟩
    have h2 : ((maxBlocks G).biUnion verts).card ≤ C.card :=
      card_le_card (biUnion_subset.2 fun M hM =>
        (verts_mono (mem_maxBlocks.1 hM).1).trans hvG.subset)
    exact h1.trans h2
  have hdisjO : ∀ v ∈ verts F', Disjoint (cls F' κ v) C := by
    intro v _
    refine disjoint_left.2 fun w hw => ?_
    have := cls_subset F' κ v hw
    rw [hvF', mem_sdiff] at this
    exact this.2
  ext J
  rw [mem_insert, mem_trees, mem_trees]
  constructor
  · rintro ⟨⟨v, hv, rfl⟩, htree, hsmall⟩
    by_cases hvC : v ∈ C
    · exact Or.inl (hclsC v hvC)
    have hv' : v ∈ verts F' := hvF' ▸ mem_sdiff.2 ⟨hv, hvC⟩
    rw [hclsO v hv'] at htree hsmall ⊢
    refine Or.inr ⟨⟨v, hv', rfl⟩, ?_, hsmall⟩
    rw [hpcsO _ (hdisjO v hv')] at htree
    refine le_trans (le_of_eq ?_) htree
    congr 1
    exact sum_congr rfl fun p hp => by rw [hvisk p (mem_filter.1 hp).1]
  · rintro (rfl | ⟨⟨v, hv, rfl⟩, htree, hsmall⟩)
    · obtain ⟨v, hv⟩ := hC.nonempty
      exact ⟨⟨v, hC.sub hv, hclsC v hv⟩, hsumC, hCs⟩
    · have hvF : v ∈ verts F := by rw [hvF', mem_sdiff] at hv; exact hv.1
      refine ⟨⟨v, hvF, hclsO v hv⟩, ?_, hsmall⟩
      rw [hpcsO _ (hdisjO v hv)]
      refine le_trans (le_of_eq ?_) htree
      congr 1
      exact sum_congr rfl fun p hp => by rw [hvisk p (mem_filter.1 hp).1]

include hCs in
/-- A configuration with a tree on `C` splits into a local one and one on the rest. -/
lemma exists_split {X : Finset (Fin n)} {Z : Finset (Finset (Fin n))} (hCZ : C ∈ Z)
    {κ : Config n} (hκm : κ ∈ fib T F X Z) :
    ∃ a ∈ assigns (inE F C), ∃ κ' ∈ fib T (outE F C) (X ∪ C) (Z.erase C),
      glue κ' (loc (inE F C) a) = κ := by
  classical
  obtain ⟨hκ, hav, htr⟩ := mem_fib.1 hκm
  have htc : IsTreeCls T F κ C := mem_trees.1 (htr.symm ▸ hCZ)
  obtain ⟨v, hv, hvC⟩ := htc.cls
  have htree : ∑ p ∈ pcs F κ (cls F κ v), ((vis F p).card - 1) + 1 ≤ (cls F κ v).card := by
    rw [hvC]; exact htc.tree
  obtain ⟨hex, hmem, hinj⟩ := hκ.pieces_eq_blocks hF htree
  have hsub : ∀ p ∈ pcs F κ (cls F κ v), p.2 ⊆ inE F (cls F κ v) ∧ vis F p = verts p.2 :=
    fun p hp => hκ.piece_sub hF htree hp
  rw [hvC] at hex hmem hinj hsub
  set G := inE F C with hG
  have hch : ∀ M : Finset (Sym2 (Fin n)), ∃ o : Option (Fin n),
      (M ∈ maxBlocks G → (o, M) ∈ pcs F κ C) ∧ (M ∉ maxBlocks G → o = none) := by
    intro M
    by_cases hM : M ∈ maxBlocks G
    · obtain ⟨p, hp, hpM⟩ := hex M hM
      exact ⟨p.1, fun _ => by rw [← hpM]; exact hp, fun h => absurd hM h⟩
    · exact ⟨none, fun h => absurd h hM, fun _ => rfl⟩
  choose a ha1 ha2 using hch
  have huniq : ∀ o M, (o, M) ∈ pcs F κ C → M ∈ maxBlocks G ∧ a M = o := by
    intro o M h
    have hM : M ∈ maxBlocks G := hmem _ h
    exact ⟨hM, (Prod.mk.inj (hinj (ha1 M hM) h rfl)).1⟩
  have haA : a ∈ assigns G := by
    refine mem_assigns.2 ⟨fun M hM => ?_, ha2⟩
    rcases h : a M with _ | i
    · exact none_mem_insertNone
    · have h1 := ha1 M hM
      rw [h] at h1
      have h2 := mem_pieces_some.1 (mem_filter.1 h1).1
      exact some_mem_insertNone.2 ((hκ.coll i).root M h2)
  have hhid : ∀ i B, (some i, B) ∈ pcs F κ C → i ∈ C := by
    intro i B h
    have h1 := (mem_filter.1 h).2
    rw [(hsub _ h).2] at h1
    exact h1 ((hκ.coll i).root B (mem_pieces_some.1 (mem_filter.1 h).1))
  have hmeet : ∀ p ∈ pieces κ, ∀ w ∈ vis F p, w ∈ C → p ∈ pcs F κ C := by
    intro p hp w hw hwC
    rw [← hvC] at hwC ⊢
    exact mem_pcs_of_meet hp hw hwC
  set κ' : Config n := (κ.1.filter (fun e => e ∉ G), fun i => if i ∈ C then ∅ else κ.2 i) with hκ'
  set l := loc G a with hl
  have hlB : ∀ i, l.2 i = if i ∈ C then κ.2 i else ∅ := by
    intro i
    ext M
    change M ∈ (maxBlocks G).filter (fun M => a M = some i) ↔ _
    rw [mem_filter]
    constructor
    · rintro ⟨hM, h⟩
      have h1 := ha1 M hM
      rw [h] at h1
      rw [ite_eq_left (hhid i M h1)]
      exact mem_pieces_some.1 (mem_filter.1 h1).1
    · intro h
      split at h
      swap
      · exact absurd h (notMem_empty _)
      next hi =>
      have hiv : i ∈ vis F (some i, M) :=
        mem_inter.2 ⟨(hκ.coll i).root M h, hC.sub hi⟩
      exact huniq _ _ (hmeet _ (mem_pieces_some.2 h) i hiv hi)
  have hnotC : ∀ e ∈ κ.1, e ∉ G → ∀ w ∈ e, w ∉ C := by
    intro e he heG w hw hwC
    exact heG (mem_filter.2 ⟨hκ.S_sub he, hC.closed e (hκ.S_sub he) w hw hwC⟩)
  have hlS : l.1 = κ.1.filter (fun e => e ∈ G) := by
    ext e
    change e ∈ (locE G a).biUnion id ↔ _
    rw [mem_biUnion, mem_filter]
    constructor
    · rintro ⟨M, hM, he⟩
      obtain ⟨hMm, hMa⟩ := mem_filter.1 hM
      have h1 := ha1 M hMm
      rw [hMa] at h1
      have h2 := mem_maxBlocks.1 (mem_pieces_none.1 (mem_filter.1 h1).1)
      exact ⟨h2.1 he, (mem_maxBlocks.1 hMm).1 he⟩
    · rintro ⟨he, heG⟩
      have hb : IsBlock ({e} : Finset (Sym2 (Fin n))) := by
        have hd := hF e (hκ.S_sub he)
        clear heG
        induction e using Sym2.ind with
        | _ x y => exact isBlock_singleton (by simpa using hd)
      obtain ⟨M, hM, hsubM⟩ := exists_maxBlock (singleton_subset_iff.2 he) hb
      have heM := hsubM (mem_singleton_self _)
      obtain ⟨w, hw⟩ := exists_mem_sym2 e
      have hwC : w ∈ C := (mem_filter.1 heG).2 w hw
      have hwv : w ∈ vis F (none, M) :=
        mem_inter.2 ⟨mem_verts.2 ⟨e, heM, hw⟩, hC.sub hwC⟩
      have h1 := huniq _ _ (hmeet _ (mem_pieces_none.2 hM) w hwv hwC)
      exact ⟨M, mem_filter.2 ⟨h1.1, h1.2⟩, heM⟩
  have hglue : glue κ' l = κ := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · change κ'.1 ∪ l.1 = κ.1
      rw [hlS, union_comm]
      exact filter_union_filter_not_eq _ κ.1
    · change (if i ∈ C then ∅ else κ.2 i) ∪ l.2 i = κ.2 i
      rw [hlB]
      split <;> simp
  have hav' : ∀ i, ∀ B ∈ κ'.2 i, Disjoint (verts B) C := by
    intro i B hB
    change B ∈ (if i ∈ C then ∅ else κ.2 i) at hB
    split at hB
    · exact absurd hB (notMem_empty _)
    next hi =>
    refine disjoint_left.2 fun w hw hwC => hi ?_
    have hwv : w ∈ vis F (some i, B) := mem_inter.2 ⟨hw, hC.sub hwC⟩
    exact hhid i B (hmeet _ (mem_pieces_some.2 hB) w hwv hwC)
  have hBsub : ∀ i, κ'.2 i ⊆ κ.2 i := by
    intro i
    change (if i ∈ C then ∅ else κ.2 i) ⊆ κ.2 i
    split
    exacts [empty_subset _, Subset.refl _]
  have hsep : Sep C κ' l := by
    refine ⟨fun e he => ?_, hav', fun i hi => ite_eq_left hi,
      fun e he => (mem_filter.1 (loc_S_sub he)).2,
      fun i B hB => (verts_mono (mem_maxBlocks.1 (mem_filter.1 hB).1).1).trans hC.verts_in.subset,
      fun i hi => by rw [hlB, ite_eq_right hi]⟩
    obtain ⟨h1, h2⟩ := mem_filter.1 he
    exact hnotC e h1 h2
  have hlv : Valid T G l := loc_valid (fun e he => hF e (mem_filter.1 he).1)
    (hC.verts_in.symm ▸ hCs) haA
  have hκv : Valid T (outE F C) κ' := by
    refine ⟨fun e he => ?_, fun i => ?_, fun i e he hie => ?_,
      fun i j hij e he he' hie hje => ?_, fun e => ?_⟩
    · obtain ⟨h1, h2⟩ := mem_filter.1 he
      exact mem_filter.2 ⟨hκ.S_sub h1, hnotC e h1 h2⟩
    · have h1 := hBsub i
      exact ⟨fun B h => (hκ.coll i).block B (h1 h), fun B h => (hκ.coll i).root B (h1 h),
        fun B h B' h' => (hκ.coll i).inter B (h1 h) B' (h1 h'),
        (sum_le_sum_of_subset h1).trans (hκ.coll i).size⟩
    · have h1 := hκ.root_mem i e (biUnion_subset_biUnion_of_subset_left _ (hBsub i) he) hie
      refine ⟨mem_filter.2 ⟨h1.1, hsep.out_edge he⟩, fun h => h1.2 (mem_filter.1 h).1⟩
    · exact hκ.root_uniq i j hij e (biUnion_subset_biUnion_of_subset_left _ (hBsub i) he)
        (biUnion_subset_biUnion_of_subset_left _ (hBsub j) he') hie hje
    · have h1 := hsep.parity_glue (F := outE F C) (G := G)
        (fun e he => (mem_filter.1 he).2) (fun e he => (mem_filter.1 he).2) e
      rw [hglue, hC.union] at h1
      have h2 := hκ.even e
      rw [h1] at h2
      exact (Nat.even_add.1 h2).2 (hlv.even e)
  have hκa : Avoids κ' (X ∪ C) := fun i B hB =>
    disjoint_union_right.2 ⟨hav i B (hBsub i hB), hav' i B hB⟩
  have htr' : trees T (outE F C) κ' = Z.erase C := by
    have h1 := trees_glue hF hC hCs hκv hav' haA
    rw [← hG, ← hl, hglue, htr] at h1
    have h2 : C ∉ trees T (outE F C) κ' := by
      intro h
      obtain ⟨w, hw⟩ := hC.nonempty
      obtain ⟨u, _, hu⟩ := (mem_trees.1 h).cls
      have := cls_subset (outE F C) κ' u (hu.symm ▸ hw)
      rw [hC.verts_out, mem_sdiff] at this
      exact this.2 hw
    rw [h1, erase_insert h2]
  exact ⟨a, haA, κ', mem_fib.2 ⟨hκv, hκa, htr'⟩, hglue⟩

include hCs in
/-- The sum over configurations with a tree on `C` factors. -/
lemma sum_fib_split (hq : 0 < q) {X : Finset (Fin n)} {Z : Finset (Finset (Fin n))}
    (hCZ : C ∈ Z) (hX : Disjoint X (verts F)) :
    ∑ κ ∈ fib T F X Z, wt q F κ
      = (∑ a ∈ assigns (inE F C), wt q (inE F C) (loc (inE F C) a)) *
        ∑ κ' ∈ fib T (outE F C) (X ∪ C) (Z.erase C), wt q (outE F C) κ' := by
  rw [sum_mul_sum, ← sum_product']
  symm
  have hav : ∀ κ' ∈ fib T (outE F C) (X ∪ C) (Z.erase C), Avoids κ' C := fun κ' h i B hB =>
    ((mem_fib.1 h).2.1 i B hB).mono_right subset_union_right
  refine sum_bij (fun p _ => glue p.2 (loc (inE F C) p.1)) (fun p hp => ?_)
    (fun p hp p' hp' h => ?_) (fun κ hκ => ?_) (fun p hp => ?_)
  · obtain ⟨ha, hk⟩ := mem_product.1 hp
    have hk' := mem_fib.1 hk
    have hsep := sep_loc hC hk'.1 (hav _ hk) p.1 ha
    have hlv : Valid T (inE F C) (loc (inE F C) p.1) :=
      loc_valid (fun e he => hF e (mem_filter.1 he).1) (hC.verts_in.symm ▸ hCs) ha
    refine mem_fib.2 ⟨⟨?_, fun i => ?_, fun i e he hie => ?_,
      fun i j hij e he he' hie hje => ?_, fun e => ?_⟩, fun i B hB => ?_, ?_⟩
    · exact union_subset (hk'.1.S_sub.trans (filter_subset _ _))
        (hlv.S_sub.trans (filter_subset _ _))
    · by_cases hi : i ∈ C
      · rw [hsep.glue_in hi]; exact hlv.coll i
      · rw [hsep.glue_out hi]; exact hk'.1.coll i
    · by_cases hi : i ∈ C
      · rw [hsep.glue_in hi] at he
        have h1 := hlv.root_mem i e he hie
        refine ⟨(mem_filter.1 h1.1).1, fun h => (mem_union.1 h).elim (fun c => ?_) h1.2⟩
        exact hsep.outS e c i hie hi
      · rw [hsep.glue_out hi] at he
        have h1 := hk'.1.root_mem i e he hie
        refine ⟨(mem_filter.1 h1.1).1, fun h => (mem_union.1 h).elim h1.2 (fun c => ?_)⟩
        exact hi (hsep.inS e c i hie)
    · by_cases hi : i ∈ C <;> by_cases hj : j ∈ C
      · rw [hsep.glue_in hi] at he
        rw [hsep.glue_in hj] at he'
        exact hlv.root_uniq i j hij e he he' hie hje
      · rw [hsep.glue_in hi] at he
        exact hj (hsep.in_edge he j hje)
      · rw [hsep.glue_in hj] at he'
        exact hi (hsep.in_edge he' i hie)
      · rw [hsep.glue_out hi] at he
        rw [hsep.glue_out hj] at he'
        exact hk'.1.root_uniq i j hij e he he' hie hje
    · have h1 := hsep.parity_glue (F := outE F C) (G := inE F C)
        (fun e he => (mem_filter.1 he).2) (fun e he => (mem_filter.1 he).2) e
      rw [hC.union] at h1
      rw [h1]
      exact (hk'.1.even e).add (hlv.even e)
    · rcases mem_union.1 hB with h | h
      · exact (hk'.2.1 i B h).mono_right subset_union_left
      · exact disjoint_of_subset_left ((hsep.inB i B h).trans hC.sub) hX.symm
    · rw [trees_glue hF hC hCs hk'.1 (hav _ hk) ha, hk'.2.2, insert_erase hCZ]
  · obtain ⟨ha, hk⟩ := mem_product.1 hp
    obtain ⟨ha', hk2⟩ := mem_product.1 hp'
    have h1 := glue_inj (sep_loc hC (mem_fib.1 hk).1 (hav _ hk) p.1 ha)
      (sep_loc hC (mem_fib.1 hk2).1 (hav _ hk2) p'.1 ha') h
    exact Prod.ext (loc_injOn ha ha' h1.2) h1.1
  · obtain ⟨a, ha, κ', hk, h⟩ := exists_split hF hC hCs hCZ hκ
    exact ⟨(a, κ'), mem_product.2 ⟨ha, hk⟩, h⟩
  · obtain ⟨ha, hk⟩ := mem_product.1 hp
    have hsep := sep_loc hC (mem_fib.1 hk).1 (hav _ hk) p.1 ha
    have h1 := hsep.wt_glue hq (F := outE F C) (G := inE F C)
      (fun e he => (mem_filter.1 he).2) (fun e he => (mem_filter.1 he).2)
      (mem_fib.1 hk).1.S_sub loc_S_sub
    rw [hC.union] at h1
    exact h1.symm

end Component

end KVWXColorability

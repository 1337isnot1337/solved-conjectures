import Conjectures.TutteGrowth.Seq.Cycles
import Conjectures.TutteGrowth.Split

/-!
# Two classes of vertices

For `c ≥ 1` the sum over edge subsets is compared with a sum over vertex subsets `S`: edges inside `S`
have weight `1 + w / c`, edges outside `S` have weight `1 + w`.  A component of an edge subset costs
nothing in this comparison if it is a tree.
-/

namespace TutteGrowth

open Finset

open scoped Classical

universe u

variable {V : Type u} [Fintype V] {E F : Finset (Sym2 V)} {S X : Finset V} {x y v : V}
  {w c a b ρ z : ℝ} {d K : ℕ}

/-- The edges of `F` with both ends in `X`. -/
noncomputable def ins (F : Finset (Sym2 V)) (X : Finset V) : Finset (Sym2 V) :=
  F.filter fun e => ∀ v ∈ e, v ∈ X

theorem mem_ins : s(x, y) ∈ ins F X ↔ s(x, y) ∈ F ∧ x ∈ X ∧ y ∈ X := by simp [ins]

theorem ins_mono (h : F ⊆ E) : ins F X ⊆ ins E X := Finset.filter_subset_filter _ h

/-- `S` is a union of components of `F`. -/
def Closed (F : Finset (Sym2 V)) (S : Finset V) : Prop := ∀ x y, s(x, y) ∈ F → (x ∈ S ↔ y ∈ S)

omit [Fintype V] in
theorem Closed.rel (h : Closed F S) (hxy : join ⊥ F x y) : x ∈ S ↔ y ∈ S := by
  let t : Setoid V := ⟨fun x y => (x ∈ S ↔ y ∈ S),
    ⟨fun _ => Iff.rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩⟩
  exact (join_le.2 ⟨bot_le, h⟩ : join ⊥ F ≤ t) hxy

theorem Closed.cls_subset (h : Closed F S) (hv : v ∈ S) : cls (join ⊥ F) v ⊆ S := fun _ hx =>
  (h.rel (mem_cls.1 hx)).1 hv

/-- The product over the classes is a sum over unions of classes. -/
theorem prod_classes (f : Finset V → ℝ) : ∏ X ∈ classes (join ⊥ F), (1 + f X) =
    ∑ S ∈ univ.filter (Closed F), ∏ X ∈ (classes (join ⊥ F)).filter (· ⊆ S), f X := by
  rw [Finset.prod_one_add]
  have h₁ : ∀ t ∈ (classes (join ⊥ F)).powerset,
      (classes (join ⊥ F)).filter (· ⊆ t.biUnion id) = t := fun t ht => by
    have ht := Finset.mem_powerset.1 ht
    ext X
    refine ⟨fun hX => ?_, fun hX => Finset.mem_filter.2 ⟨ht hX, Finset.subset_biUnion_of_mem id hX⟩⟩
    obtain ⟨hX, hs⟩ := Finset.mem_filter.1 hX
    obtain ⟨v, rfl⟩ := mem_classes.1 hX
    obtain ⟨Y, hY, hv⟩ := Finset.mem_biUnion.1 (hs self_mem_cls)
    rwa [← cls_eq_of_mem (ht hY) hv]
  have h₂ : ∀ S ∈ univ.filter (Closed F),
      ((classes (join ⊥ F)).filter (· ⊆ S)).biUnion id = S := fun S hS => by
    have hS := (Finset.mem_filter.1 hS).2
    ext v
    refine ⟨fun hv => ?_, fun hv => Finset.mem_biUnion.2 ⟨cls (join ⊥ F) v,
      Finset.mem_filter.2 ⟨cls_mem_classes, hS.cls_subset hv⟩, self_mem_cls⟩⟩
    obtain ⟨X, hX, hv⟩ := Finset.mem_biUnion.1 hv
    exact (Finset.mem_filter.1 hX).2 hv
  refine Finset.sum_bij' (fun t _ => t.biUnion id) (fun S _ => (classes (join ⊥ F)).filter (· ⊆ S))
    (fun t ht => ?_) (fun S _ => Finset.mem_powerset.2 (Finset.filter_subset _ _)) h₁ h₂
    fun t ht => by rw [h₁ t ht]
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x y hxy => ?_⟩
  have key : ∀ x y, join ⊥ F x y → x ∈ t.biUnion id → y ∈ t.biUnion id := fun x y h hx => by
    obtain ⟨X, hX, hx⟩ := Finset.mem_biUnion.1 hx
    refine Finset.mem_biUnion.2 ⟨X, hX, ?_⟩
    have := cls_eq_of_mem (Finset.mem_powerset.1 ht hX) hx
    rw [id, this]
    exact mem_cls.2 h
  exact ⟨key x y (join_edge hxy), key y x ((join ⊥ F).symm' (join_edge hxy))⟩

theorem Closed.card_eq (h : Closed F S) :
    S.card = ∑ X ∈ (classes (join ⊥ F)).filter (· ⊆ S), X.card ∧
      (ins F S).card = ∑ X ∈ (classes (join ⊥ F)).filter (· ⊆ S), (ins F X).card := by
  have hd : ∀ X ∈ (classes (join ⊥ F)).filter (· ⊆ S), ∀ Y ∈ (classes (join ⊥ F)).filter (· ⊆ S),
      ∀ v, v ∈ X → v ∈ Y → X = Y := fun X hX Y hY v h₁ h₂ =>
    (cls_eq_of_mem (Finset.mem_filter.1 hX).1 h₁).trans
      (cls_eq_of_mem (Finset.mem_filter.1 hY).1 h₂).symm
  constructor
  · rw [← Finset.card_biUnion fun X hX Y hY hne => Finset.disjoint_left.2 fun v h₁ h₂ =>
      hne (hd X hX Y hY v h₁ h₂)]
    congr 1
    ext v
    refine ⟨fun hv => Finset.mem_biUnion.2 ⟨cls (join ⊥ F) v, Finset.mem_filter.2
      ⟨cls_mem_classes, h.cls_subset hv⟩, self_mem_cls⟩, fun hv => ?_⟩
    obtain ⟨X, hX, hv⟩ := Finset.mem_biUnion.1 hv
    exact (Finset.mem_filter.1 hX).2 hv
  · rw [← Finset.card_biUnion fun X hX Y hY hne => Finset.disjoint_left.2 fun e => ?_]
    · congr 1
      ext e
      induction e with
      | h x y =>
        simp only [Finset.mem_biUnion, mem_ins]
        constructor
        · rintro ⟨he, hx, -⟩
          exact ⟨_, Finset.mem_filter.2 ⟨cls_mem_classes, h.cls_subset hx⟩, he, self_mem_cls,
            mem_cls.2 (join_edge he)⟩
        · rintro ⟨X, hX, he, hx, hy⟩
          have := (Finset.mem_filter.1 hX).2
          exact ⟨he, this hx, this hy⟩
    · induction e with
      | h x y =>
        rw [mem_ins, mem_ins]
        exact fun h₁ h₂ => hne (hd X hX Y hY x h₁.2.1 h₂.2.1)

/-- The sum over vertex subsets. -/
noncomputable def Tw (E : Finset (Sym2 V)) (z a b : ℝ) : ℝ :=
  ∑ S : Finset V, z ^ S.card * (a ^ (ins E Sᶜ).card * b ^ (ins E S).card)

omit [Fintype V] in
theorem sum_pow_card (A : Finset (Sym2 V)) (t : ℝ) : ∑ F ∈ A.powerset, t ^ F.card = (1 + t) ^ A.card := by
  have h := Finset.sum_pow_mul_eq_add_pow t 1 A
  simpa [add_comm] using h

/-- **The exchange of the two sums.** -/
theorem sum_eq_Tw (E : Finset (Sym2 V)) (w z ρ : ℝ) :
    ∑ F ∈ E.powerset, w ^ F.card * ∏ X ∈ classes (join ⊥ F), (1 + z ^ X.card * ρ ^ (ins F X).card) =
      Tw E z (1 + w) (1 + w * ρ) := by
  have h₁ : ∀ F ∈ E.powerset, w ^ F.card * ∏ X ∈ classes (join ⊥ F),
      (1 + z ^ X.card * ρ ^ (ins F X).card) =
        ∑ S : Finset V, if Closed F S then w ^ F.card * (z ^ S.card * ρ ^ (ins F S).card) else 0 := by
    intro F _
    rw [prod_classes, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs with hS
    · rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
        ← hS.card_eq.1, ← hS.card_eq.2]
    · rfl
  rw [Finset.sum_congr rfl h₁, Finset.sum_comm, Tw]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hd : Disjoint (ins E Sᶜ) (ins E S) := Finset.disjoint_left.2 fun e => by
    induction e with
    | h x y =>
      rw [mem_ins, mem_ins]
      exact fun h₁ h₂ => Finset.mem_compl.1 h₁.2.1 h₂.2.1
  have hf : E.powerset.filter (fun F => Closed F S) = (ins E Sᶜ ∪ ins E S).powerset := by
    ext F
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset]
    constructor
    · rintro ⟨hF, hS⟩ e he
      induction e with
      | h x y =>
        have := hS x y he
        rw [Finset.mem_union, mem_ins, mem_ins, Finset.mem_compl, Finset.mem_compl]
        have := hF he
        tauto
    · intro hF
      refine ⟨hF.trans (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        fun x y he => ?_⟩
      have := hF he
      rw [Finset.mem_union, mem_ins, mem_ins, Finset.mem_compl, Finset.mem_compl] at this
      tauto
  rw [← Finset.sum_filter, hf, sum_powerset_union hd]
  have h₂ : ∀ F₁ ∈ (ins E Sᶜ).powerset, ∀ F₂ ∈ (ins E S).powerset,
      w ^ (F₁ ∪ F₂).card * (z ^ S.card * ρ ^ (ins (F₁ ∪ F₂) S).card) =
        z ^ S.card * (w ^ F₁.card * (w * ρ) ^ F₂.card) := by
    intro F₁ hF₁ F₂ hF₂
    have hF₁ := Finset.mem_powerset.1 hF₁
    have hF₂ := Finset.mem_powerset.1 hF₂
    have h₃ : ins (F₁ ∪ F₂) S = F₂ := by
      ext e
      induction e with
      | h x y =>
        rw [mem_ins, Finset.mem_union]
        constructor
        · rintro ⟨h | h, hx, -⟩
          · exact absurd hx (Finset.mem_compl.1 (mem_ins.1 (hF₁ h)).2.1)
          · exact h
        · exact fun h => ⟨.inr h, (mem_ins.1 (hF₂ h)).2⟩
    rw [h₃, Finset.card_union_of_disjoint (hd.mono hF₁ hF₂), pow_add, mul_pow]
    ring
  rw [Finset.sum_congr rfl fun F₁ h => Finset.sum_congr rfl fun F₂ h' => h₂ F₁ h F₂ h',
    ← sum_pow_card (ins E Sᶜ), ← sum_pow_card (ins E S), Finset.sum_mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun F₁ _ => (Finset.mul_sum _ _ _).symm

/-! ### Edges of one component -/

/-- A component has at most one vertex more than edges, with equality unless it contains a cycle. -/
theorem class_edges (F : Finset (Sym2 V)) (v : V) :
    (cls (join ⊥ F) v).card ≤ (ins F (cls (join ⊥ F) v)).card + 1 ∧
      ((ins F (cls (join ⊥ F) v)).card + 1 ≤ (cls (join ⊥ F) v).card ∨
        ∃ x y, s(x, y) ∈ ins F (cls (join ⊥ F) v) ∧ join ⊥ (F.erase s(x, y)) x y) := by
  induction F using Finset.induction_on generalizing v with
  | empty =>
    have h₁ : cls (join ⊥ (∅ : Finset (Sym2 V))) v = {v} := by
      ext x; rw [join_empty, mem_cls, Finset.mem_singleton]; exact eq_comm
    have h₂ : ∀ X : Finset V, ins ∅ X = ∅ := fun X => Finset.filter_empty _
    rw [h₁, h₂]
    simp
  | insert e F he ih =>
    induction e with
    | h x y =>
      have hins : ∀ X : Finset V, x ∉ X → ins (insert s(x, y) F) X = ins F X := fun X hx => by
        ext e
        induction e with
        | h a b =>
          rw [mem_ins, mem_ins, Finset.mem_insert]
          refine ⟨fun h => ⟨h.1.resolve_left fun h' => ?_, h.2⟩, fun h => ⟨.inr h.1, h.2⟩⟩
          rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hx h.2.1
          · exact hx h.2.2
      have hold : ∀ X : Finset V, x ∉ X → ((ins F X).card + 1 ≤ X.card ∨
          ∃ x y, s(x, y) ∈ ins F X ∧ join ⊥ (F.erase s(x, y)) x y) →
          ((ins (insert s(x, y) F) X).card + 1 ≤ X.card ∨ ∃ a b, s(a, b) ∈ ins (insert s(x, y) F) X ∧
            join ⊥ ((insert s(x, y) F).erase s(a, b)) a b) := fun X hx h => by
        rw [hins X hx]
        exact h.imp_right fun ⟨a, b, h₁, h₂⟩ => ⟨a, b, h₁,
          join_mono_right (Finset.erase_subset_erase _ (Finset.subset_insert _ _)) h₂⟩
      by_cases hj : join ⊥ F x y
      · have hJ : join ⊥ (insert s(x, y) F) = join ⊥ F := by rw [join_insert', glue_eq hj]
        rw [hJ]
        obtain ⟨h₁, h₂⟩ := ih v
        refine ⟨h₁.trans (Nat.succ_le_succ (Finset.card_le_card (ins_mono (Finset.subset_insert _ _)))),
          ?_⟩
        by_cases hx : x ∈ cls (join ⊥ F) v
        · refine .inr ⟨x, y, mem_ins.2 ⟨Finset.mem_insert_self _ _, hx,
            mem_cls.2 ((join ⊥ F).trans' (mem_cls.1 hx) hj)⟩, ?_⟩
          rwa [Finset.erase_insert he]
        · exact hold _ hx h₂
      · have hJ : join ⊥ (insert s(x, y) F) = glue (join ⊥ F) x y := join_insert'
        rw [hJ]
        by_cases hv : join ⊥ F x v ∨ join ⊥ F y v
        · rw [cls_glue hv]
          obtain ⟨h₁, h₂⟩ := ih x
          obtain ⟨h₃, h₄⟩ := ih y
          have hdis : ∀ a, a ∈ cls (join ⊥ F) x → a ∉ cls (join ⊥ F) y := fun a ha hb =>
            hj ((join ⊥ F).trans' (mem_cls.1 ha) ((join ⊥ F).symm' (mem_cls.1 hb)))
          have hI : ins (insert s(x, y) F) (cls (join ⊥ F) x ∪ cls (join ⊥ F) y) =
              insert s(x, y) (ins F (cls (join ⊥ F) x) ∪ ins F (cls (join ⊥ F) y)) := by
            ext e
            induction e with
            | h a b =>
              simp only [mem_ins, Finset.mem_insert, Finset.mem_union, mem_cls]
              constructor
              · rintro ⟨h | h, ha, -⟩
                · exact .inl h
                · refine .inr (ha.imp (fun ha => ⟨h, ha, ?_⟩) fun ha => ⟨h, ha, ?_⟩) <;>
                    exact (join ⊥ F).trans' ha (join_edge h)
              · rintro (h | h | h)
                · refine ⟨.inl h, ?_⟩
                  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact ⟨.inl ((join ⊥ F).refl' _), .inr ((join ⊥ F).refl' _)⟩
                  · exact ⟨.inr ((join ⊥ F).refl' _), .inl ((join ⊥ F).refl' _)⟩
                · exact ⟨.inr h.1, .inl h.2.1, .inl h.2.2⟩
                · exact ⟨.inr h.1, .inr h.2.1, .inr h.2.2⟩
          have hc₁ : (cls (join ⊥ F) x ∪ cls (join ⊥ F) y).card =
              (cls (join ⊥ F) x).card + (cls (join ⊥ F) y).card :=
            Finset.card_union_of_disjoint (Finset.disjoint_left.2 hdis)
          have hc₂ : (ins (insert s(x, y) F) (cls (join ⊥ F) x ∪ cls (join ⊥ F) y)).card =
              (ins F (cls (join ⊥ F) x)).card + (ins F (cls (join ⊥ F) y)).card + 1 := by
            rw [hI, Finset.card_insert_of_notMem, Finset.card_union_of_disjoint]
            · refine Finset.disjoint_left.2 fun e => ?_
              induction e with
              | h a b =>
                rw [mem_ins, mem_ins]
                exact fun h₁ h₂ => hdis a h₁.2.1 h₂.2.1
            · rw [Finset.mem_union, mem_ins, mem_ins]
              rintro (h | h) <;> exact he h.1
          refine ⟨by omega, ?_⟩
          have hr : ∀ z, (∃ a b, s(a, b) ∈ ins F (cls (join ⊥ F) z) ∧ join ⊥ (F.erase s(a, b)) a b) →
              cls (join ⊥ F) z ⊆ cls (join ⊥ F) x ∪ cls (join ⊥ F) y →
              ∃ a b, s(a, b) ∈ ins (insert s(x, y) F) (cls (join ⊥ F) x ∪ cls (join ⊥ F) y) ∧
                join ⊥ ((insert s(x, y) F).erase s(a, b)) a b := by
            rintro z ⟨a, b, h₁, h₂⟩ hz
            obtain ⟨h₁, ha, hb⟩ := mem_ins.1 h₁
            exact ⟨a, b, mem_ins.2 ⟨Finset.mem_insert_of_mem h₁, hz ha, hz hb⟩,
              join_mono_right (Finset.erase_subset_erase _ (Finset.subset_insert _ _)) h₂⟩
          rcases h₂ with h₂ | h₂
          · rcases h₄ with h₄ | h₄
            · exact .inl (by omega)
            · exact .inr (hr y h₄ Finset.subset_union_right)
          · exact .inr (hr x h₂ Finset.subset_union_left)
        · push Not at hv
          rw [cls_glue_of_not hv.1 hv.2]
          have hx : x ∉ cls (join ⊥ F) v := fun h => hv.1 ((join ⊥ F).symm' (mem_cls.1 h))
          obtain ⟨h₁, h₂⟩ := ih v
          exact ⟨by rw [hins _ hx]; exact h₁, hold _ hx h₂⟩

/-- The components with at least as many edges as vertices. -/
noncomputable def cyc (F : Finset (Sym2 V)) : Finset (Finset V) :=
  (classes (join ⊥ F)).filter fun X => X.card ≤ (ins F X).card

/-- Few components contain a cycle. -/
theorem card_cyc_le (G : SimpleGraph V) (hF : F ⊆ G.edgeFinset) (K : ℕ) :
    K * (cyc F).card ≤ Fintype.card V + K * ((shortCycles G (K + 1)).ncard * (K + 1)) := by
  let Cs : Finset (Set (Sym2 V)) :=
    (Set.toFinite (shortCycles G (K + 1))).toFinset.filter fun C => C.ncard ≤ K + 1
  have hCs : Cs.card ≤ (shortCycles G (K + 1)).ncard := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    exact Finset.card_filter_le _ _
  let D : Finset (Sym2 V) := Cs.biUnion fun C => (Set.toFinite C).toFinset
  have hD : D.card ≤ (shortCycles G (K + 1)).ncard * (K + 1) := by
    refine (Finset.card_biUnion_le_card_mul _ _ (K + 1) fun C hC => ?_).trans
      (Nat.mul_le_mul_right _ hCs)
    rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite C)]
    exact (Finset.mem_filter.1 hC).2
  have hsmall : ((cyc F).filter fun X => X.card ≤ K).card ≤ D.card := by
    refine Finset.card_le_card_of_forall_subsingleton (fun X e => e ∈ ins F X) (fun X hX => ?_)
      fun e _ X hX Y hY => ?_
    · obtain ⟨hX, hK⟩ := Finset.mem_filter.1 hX
      obtain ⟨hX, hc⟩ := Finset.mem_filter.1 hX
      obtain ⟨v, rfl⟩ := mem_classes.1 hX
      rcases (class_edges F v).2 with h | ⟨x, y, he, hj⟩
      · omega
      have he' := mem_ins.1 he
      have hnear : Near (F.erase s(x, y)) K x y := by
        by_contra hn
        have h₁ := lt_card_cls subset_rfl hj hn
        have h₂ : cls (join ⊥ (F.erase s(x, y))) x ⊆ cls (join ⊥ F) v := fun a ha =>
          mem_cls.2 ((join ⊥ F).trans' (mem_cls.1 he'.2.1)
            (join_mono_right (Finset.erase_subset _ _) (mem_cls.1 ha)))
        have := Finset.card_le_card h₂
        omega
      obtain ⟨C, hC, heC, hcard⟩ := exists_shortCycle G (hF he'.1)
        (hnear.mono (Finset.erase_subset_erase _ hF))
      exact ⟨s(x, y), Finset.mem_biUnion.2 ⟨C, Finset.mem_filter.2
        ⟨(Set.Finite.mem_toFinset _).2 hC, hcard⟩, (Set.Finite.mem_toFinset _).2 heC⟩, he⟩
    · obtain ⟨hX, hXe⟩ := hX
      obtain ⟨hY, hYe⟩ := hY
      have hX := (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hX)).1).1
      have hY := (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hY)).1).1
      induction e with
      | h x y =>
        exact (cls_eq_of_mem hX (mem_ins.1 hXe).2.1).trans (cls_eq_of_mem hY (mem_ins.1 hYe).2.1).symm
  have hbig : K * ((cyc F).filter fun X => ¬ X.card ≤ K).card ≤ Fintype.card V := by
    calc _ = ∑ X ∈ (cyc F).filter (fun X => ¬ X.card ≤ K), K := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ X ∈ (cyc F).filter (fun X => ¬ X.card ≤ K), X.card :=
          Finset.sum_le_sum fun X hX => (not_le.1 (Finset.mem_filter.1 hX).2).le
      _ ≤ ∑ X ∈ classes (join ⊥ F), X.card :=
          Finset.sum_le_sum_of_subset ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
      _ = Fintype.card V := classes_size _
  have h := Finset.card_filter_add_card_filter_not (s := cyc F) fun X => X.card ≤ K
  have h₁ := Nat.mul_le_mul_left K (hsmall.trans hD)
  calc K * (cyc F).card = K * ((cyc F).filter fun X => X.card ≤ K).card +
        K * ((cyc F).filter fun X => ¬ X.card ≤ K).card := by rw [← h, mul_add]
    _ ≤ _ := by omega

/-! ### The two bounds -/

theorem ratio_le (hc : 1 ≤ c) (hX : X ∈ classes (join ⊥ F)) :
    c ^ X.card * c⁻¹ ^ (ins F X).card ≤ c ∧ (X ∉ cyc F → c ^ X.card * c⁻¹ ^ (ins F X).card = c) := by
  have hc0 : 0 < c := by linarith
  obtain ⟨v, rfl⟩ := mem_classes.1 hX
  have h₁ := (class_edges F v).1
  have h₂ : c * c ^ (ins F (cls (join ⊥ F) v)).card * c⁻¹ ^ (ins F (cls (join ⊥ F) v)).card = c := by
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hc0.ne', one_pow, mul_one]
  constructor
  · calc _ ≤ c ^ ((ins F (cls (join ⊥ F) v)).card + 1) * c⁻¹ ^ (ins F (cls (join ⊥ F) v)).card :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc h₁) (by positivity)
      _ = c := by rw [pow_succ', h₂]
  · intro h
    have h₃ : ¬ (cls (join ⊥ F) v).card ≤ (ins F (cls (join ⊥ F) v)).card := fun h' =>
      h (Finset.mem_filter.2 ⟨hX, h'⟩)
    rw [show (cls (join ⊥ F) v).card = (ins F (cls (join ⊥ F) v)).card + 1 by omega, pow_succ', h₂]

theorem Tw_le_Z (hw : 0 ≤ w) (hc : 1 ≤ c) (E : Finset (Sym2 V)) :
    Tw E c (1 + w) (1 + w * c⁻¹) ≤ Z w c ⊥ E fun _ => 1 := by
  have hc0 : 0 < c := by linarith
  rw [← sum_eq_Tw, Z, cs]
  refine Finset.sum_le_sum fun F _ => mul_le_mul_of_nonneg_left ?_ (pow_nonneg hw _)
  rw [full]
  refine Finset.prod_le_prod₀ (fun X _ => by positivity) fun X hX => ?_
  rw [fac, mono, Finset.prod_const_one, mul_one]
  linarith [(ratio_le hc hX).1]

theorem Z_le_Tw (hw : 0 ≤ w) (hc : 1 ≤ c) (E : Finset (Sym2 V)) {m : ℕ}
    (hm : ∀ F ⊆ E, (cyc F).card ≤ m) :
    Z w c ⊥ E (fun _ => 1) ≤ (1 + c) ^ m * Tw E c (1 + w) (1 + w * c⁻¹) := by
  have hc0 : 0 < c := by linarith
  rw [← sum_eq_Tw, Z, cs, Finset.mul_sum]
  refine Finset.sum_le_sum fun F hF => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hw _)
  have h₁ : full c (fun _ => 1) (join ⊥ F) ≤ ∏ X ∈ classes (join ⊥ F),
      ((if X ∈ cyc F then 1 + c else 1) * (1 + c ^ X.card * c⁻¹ ^ (ins F X).card)) := by
    rw [full]
    refine Finset.prod_le_prod₀ (fun X _ => ?_) fun X hX => ?_
    · rw [fac, mono, Finset.prod_const_one, mul_one]; positivity
    · rw [fac, mono, Finset.prod_const_one, mul_one]
      split_ifs with h
      · exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
      · rw [(ratio_le hc hX).2 h, one_mul]
  refine h₁.trans ?_
  rw [Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun X _ => by positivity)
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have h₂ : (classes (join ⊥ F)).filter (· ∈ cyc F) = cyc F :=
    Finset.ext fun X => by
      rw [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.1 h).1, h⟩⟩
  rw [h₂]
  exact pow_le_pow_right₀ (by linarith) (hm F (Finset.mem_powerset.1 hF))

end TutteGrowth

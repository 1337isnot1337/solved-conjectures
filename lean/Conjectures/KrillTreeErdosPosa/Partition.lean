import Conjectures.KrillTreeErdosPosa.Shift
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

/-!
# The first `ω`-Erdős cardinal

The partition relation for cardinals, and the standard fact that the least cardinal with this
relation is strongly inaccessible.
-/

universe u v

namespace KrillTreeErdosPosa

open Set Cardinal Order

theorem ErdosProp.of_embedding {α : Type u} {β : Type v} (e : α ↪ β) (h : ErdosProp α) :
    ErdosProp β := by
  classical
  intro F
  obtain ⟨H, hH, hF⟩ := h fun s => F (s.map e)
  refine ⟨e '' H, hH.image e.injective.injOn, fun s t hs ht hst => ?_⟩
  have key : ∀ s : Finset β, (s : Set β) ⊆ e '' H → ∃ s' : Finset α, (s' : Set α) ⊆ H ∧
      s'.map e = s := by
    intro s hs
    obtain ⟨s', hs', rfl⟩ := Finset.subset_set_image_iff.1 hs
    exact ⟨s', hs', Finset.map_eq_image _ _⟩
  obtain ⟨s', hs', rfl⟩ := key s hs
  obtain ⟨t', ht', rfl⟩ := key t ht
  exact hF s' t' hs' ht' (by simpa using hst)

/-- The partition relation `κ → (ω)^{<ω}_2` for a cardinal `κ`. -/
def Arrow (κ : Cardinal.{u}) : Prop := ErdosProp κ.out

theorem arrow_mk {α : Type u} : Arrow #α ↔ ErdosProp α := by
  obtain ⟨e⟩ := Cardinal.eq.1 (mk_out #α)
  exact ⟨fun h => h.of_embedding e.toEmbedding, fun h => h.of_embedding e.symm.toEmbedding⟩

theorem Arrow.mono {κ lam : Cardinal.{u}} (h : κ ≤ lam) (hκ : Arrow κ) : Arrow lam := by
  induction κ using Cardinal.inductionOn with
  | _ α => induction lam using Cardinal.inductionOn with
    | _ β =>
      obtain ⟨e⟩ := h
      exact arrow_mk.2 ((arrow_mk.1 hκ).of_embedding e)

/-- A coloring that witnesses the failure of the relation for a set. -/
theorem exists_coloring_of_not {α : Type u} {B : Set α} (h : ¬ ErdosProp B) :
    ∃ F : Finset α → Bool, ∀ H : Set α, H ⊆ B → H.Infinite →
      ∃ s t : Finset α, (s : Set α) ⊆ H ∧ (t : Set α) ⊆ H ∧ s.card = t.card ∧ F s ≠ F t := by
  classical
  unfold ErdosProp at h
  push Not at h
  obtain ⟨F, hF⟩ := h
  refine ⟨fun s => F (s.subtype (· ∈ B)), fun H hHB hH => ?_⟩
  obtain ⟨s, t, hs, ht, hst, hne⟩ := hF (Subtype.val ⁻¹' H)
    (hH.preimage (by simpa using hHB))
  refine ⟨s.map (Function.Embedding.subtype _), t.map (Function.Embedding.subtype _), ?_, ?_,
    by simpa using hst, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hx)
    exact hs hy
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hx)
    exact ht hy
  · have key : ∀ s : Finset B, (s.map (Function.Embedding.subtype _)).subtype (· ∈ B) = s :=
      fun s => by ext x; simp
    change F _ ≠ F _
    rwa [key, key]

theorem exists_strictMono_of_finset (t : Finset ℕ) :
    ∀ m, (∀ i ∈ t, m ≤ i) → ∃ a : ℕ → ℕ, StrictMono a ∧ m ≤ a 0 ∧ (Finset.range t.card).image a = t := by
  induction t using Finset.induction_on_min with
  | empty => exact fun m _ => ⟨fun k => m + k, fun a b h => Nat.add_lt_add_left h m, by simp, by simp⟩
  | insert b t hb ih =>
    intro m hm
    obtain ⟨a, ha, hba, hat⟩ := ih (b + 1) fun i hi => hb i hi
    refine ⟨fun k => if k = 0 then b else a (k - 1), ?_, by simpa using hm b (by simp), ?_⟩
    · intro k l hkl
      dsimp only
      split_ifs with h1 h2 h2
      · omega
      · have := ha.monotone (Nat.zero_le (l - 1)); omega
      · omega
      · exact ha (by omega)
    · rw [Finset.card_insert_of_notMem fun h => (hb b h).false]
      have hmem : ∀ i, i ∈ t ↔ ∃ k < t.card, a k = i := fun i => by
        conv_lhs => rw [← hat]
        simp
      ext i
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert, hmem]
      constructor
      · rintro ⟨k, hk, rfl⟩
        by_cases h : k = 0
        · simp [h]
        · exact Or.inr ⟨k - 1, by omega, by simp [h]⟩
      · rintro (rfl | ⟨k, hk, rfl⟩)
        · exact ⟨0, by omega, by simp⟩
        · exact ⟨k + 1, by omega, by simp⟩

/-- A sequence is homogeneous if the coloring of its initial segments does not change under passing
to subsequences. -/
theorem homogeneous_of_reindex {β : Type u} [DecidableEq β] (G : Finset β → Bool) {y : ℕ → β}
    (hy : Function.Injective y)
    (h : ∀ n, ∀ a : ℕ → ℕ, StrictMono a → G (blk (y ∘ a) n) = G (blk y n)) :
    ∀ s t : Finset β, (s : Set β) ⊆ range y → (t : Set β) ⊆ range y → s.card = t.card →
      G s = G t := by
  have key : ∀ s : Finset β, (s : Set β) ⊆ range y → G s = G (blk y s.card) := by
    intro s hs
    obtain ⟨t, -, rfl⟩ := Finset.subset_set_image_iff.1
      (by rwa [image_univ] : (s : Set β) ⊆ y '' univ)
    obtain ⟨a, ha, -, hat⟩ := exists_strictMono_of_finset t 0 fun _ _ => Nat.zero_le _
    rw [Finset.card_image_of_injective _ hy, ← h _ a ha]
    congr 1
    rw [blk, ← Finset.image_image, hat]
  intro s t hs ht hst
  rw [key s hs, key t ht, hst]

theorem not_erdosProp_nat : ¬ ErdosProp ℕ := by
  intro h
  obtain ⟨H, hH, hF⟩ := h fun s => decide (∃ m ∈ s, m < s.card)
  obtain ⟨m, hm⟩ := hH.nonempty
  obtain ⟨s, hs, hsc⟩ := (hH.sdiff (finite_Iic m)).exists_subset_card_eq (m + 1)
  obtain ⟨t, ht, htc⟩ := (hH.sdiff (finite_Iic (m + 1))).exists_subset_card_eq m
  have hmt : m ∉ t := fun h => by simpa using (ht (Finset.mem_coe.2 h)).2
  have h1 := hF (insert m t) s (by
    intro x hx
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hx) with rfl | hx
    · exact hm
    · exact (ht hx).1) (fun x hx => (hs hx).1) (by
      rw [Finset.card_insert_of_notMem hmt, htc, hsc])
  have h2 : ∃ k ∈ insert m t, k < (insert m t).card :=
    ⟨m, Finset.mem_insert_self _ _, by rw [Finset.card_insert_of_notMem hmt, htc]; omega⟩
  have h3 : ¬ ∃ k ∈ s, k < s.card := by
    rintro ⟨k, hk, hk'⟩
    have := (hs (Finset.mem_coe.2 hk)).2
    simp only [mem_Iic, not_le] at this
    omega
  rw [decide_eq_true h2, decide_eq_false h3] at h1
  cases h1

theorem not_arrow_aleph0 : ¬ Arrow (ℵ₀ : Cardinal.{u}) := by
  have h : #(ULift.{u} ℕ) = ℵ₀ := by simp
  rw [← h, arrow_mk]
  exact fun h => not_erdosProp_nat (h.of_embedding Equiv.ulift.toEmbedding)

/-- The cardinal `κ(ω)`: the least cardinal with the partition relation. -/
def IsErdosCardinal (lam : Cardinal.{u}) : Prop := IsLeast {κ | Arrow κ} lam

theorem exists_isErdosCardinal {κ : Cardinal.{u}} (h : Arrow κ) :
    ∃ lam, IsErdosCardinal lam ∧ lam ≤ κ :=
  ⟨sInf {κ | Arrow κ}, ⟨csInf_mem ⟨κ, h⟩, fun _ h => csInf_le' h⟩, csInf_le' h⟩

theorem IsErdosCardinal.aleph0_lt {lam : Cardinal.{u}} (h : IsErdosCardinal lam) : ℵ₀ < lam :=
  not_le.1 fun h' => not_arrow_aleph0 (h.1.mono h')

theorem IsErdosCardinal.not_arrow {lam κ : Cardinal.{u}} (h : IsErdosCardinal lam) (hκ : κ < lam) :
    ¬ Arrow κ := fun h' => (h.2 h').not_gt hκ

/-- If all blocks of a partition and the set of blocks fail the relation, so does the union. -/
theorem not_erdosProp_of_blocks {α β : Type u} [LinearOrder α] [WellFoundedLT α] (b : α → β)
    (hb : ∀ s, ¬ ErdosProp (b ⁻¹' {s})) (hβ : ¬ ErdosProp β) : ¬ ErdosProp α := by
  classical
  intro hα
  choose F hF using fun s => exists_coloring_of_not (hb s)
  unfold ErdosProp at hβ
  push Not at hβ
  obtain ⟨G, hG⟩ := hβ
  let P : Option (Bool × ℕ) → (ℕ → α) → Prop
    | none => fun x => b (x 0) = b (x 1)
    | some (true, n) => fun x => F (b (x 0)) (blk x n) = true
    | some (false, n) => fun x => G (blk (b ∘ x) n) = true
  have hP : ∀ i, FinDep (P i)
    | none => (finDep_eval 0).map₂ (finDep_eval 1) fun a c => b a = b c
    | some (true, n) => (finDep_eval 0).map₂ (finDep_blk n) fun a s => F (b a) s = true
    | some (false, n) => by
        have h1 : FinDep fun x : ℕ → β => G (blk x n) = true :=
          (finDep_blk n).comp fun s => G s = true
        exact h1.subst (G := fun x : ℕ → α => b ∘ x) fun k => (finDep_eval k).comp b
  obtain ⟨x, hx, hxP⟩ := exists_indiscernible hα P hP
  have heq : ∀ m n, m < n → (b (x m) = b (x n) ↔ b (x 0) = b (x 1)) := by
    intro m n hmn
    have := hxP none (fun k => if k = 0 then m else n + k - 1) fun a c hac => by
      dsimp only
      split_ifs <;> omega
    simpa [P] using this
  by_cases h01 : b (x 0) = b (x 1)
  · have hall : ∀ n, b (x n) = b (x 0) := fun n => by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rfl
      · exact ((heq 0 n hn).2 h01).symm
    obtain ⟨s, t, hs, ht, hst, hne⟩ := hF (b (x 0)) (range x) (by
      rintro _ ⟨n, rfl⟩; exact hall n) (infinite_range_of_injective hx.injective)
    refine hne (homogeneous_of_reindex (F (b (x 0))) hx.injective (fun n a ha => ?_) s t hs ht hst)
    have := hxP (some (true, n)) a ha
    simp only [P, Function.comp_apply, hall] at this
    exact Bool.eq_iff_iff.2 this
  · have hinj : Function.Injective (b ∘ x) := by
      intro m n hmn
      rcases lt_trichotomy m n with h | h | h
      · exact absurd ((heq m n h).1 hmn) h01
      · exact h
      · exact absurd ((heq n m h).1 hmn.symm) h01
    obtain ⟨s, t, hs, ht, hst, hne⟩ := hG (range (b ∘ x)) (infinite_range_of_injective hinj)
    refine hne (homogeneous_of_reindex G hinj (fun n a ha => ?_) s t hs ht hst)
    exact Bool.eq_iff_iff.2 (hxP (some (false, n)) a ha)

theorem IsErdosCardinal.isRegular {lam : Cardinal.{u}} (h : IsErdosCardinal lam) :
    lam.IsRegular := by
  refine ⟨h.aleph0_lt.le, ?_⟩
  by_contra hcof
  rw [not_le] at hcof
  let α := lam.ord.ToType
  have hα : #α = lam := mk_ord_toType lam
  obtain ⟨S, hS, hSc⟩ := Order.exists_cof_eq (α := α)
  rw [Ordinal.cof_toType] at hSc
  have : ∀ x : α, ∃ s : S, x ≤ s := fun x => by
    obtain ⟨s, hs, hxs⟩ := hS x
    exact ⟨⟨s, hs⟩, hxs⟩
  choose b hb using this
  refine not_erdosProp_of_blocks b (fun s hs => ?_) ?_ (arrow_mk.1 (hα.symm ▸ h.1))
  · refine h.not_arrow (κ := #(b ⁻¹' {s})) ?_ (arrow_mk.2 hs)
    have hle : #(b ⁻¹' {s}) ≤ #(Iic (s : α)) := mk_le_mk_of_subset fun x hx => by
      have : b x = s := hx
      exact this ▸ hb x
    refine hle.trans_lt ?_
    have := mk_Iic_lt (s : α) (by rw [hα]; exact (Ordinal.type_toType _).symm)
      (by rw [hα]; exact h.aleph0_lt.le)
    rwa [hα] at this
  · intro hs
    exact h.not_arrow (by rw [hSc]; exact hcof) (arrow_mk.2 hs)

theorem IsErdosCardinal.two_power_lt {lam μ : Cardinal.{u}} (h : IsErdosCardinal lam)
    (hμ : μ < lam) : 2 ^ μ < lam := by
  classical
  by_contra hcon
  rw [not_lt] at hcon
  induction μ using Cardinal.inductionOn with
  | _ K =>
  -- a well-ordered copy of the power set
  let β := ((2 : Cardinal.{u}) ^ #K).ord.ToType
  have hβ : #β = #(Set K) := by rw [mk_ord_toType, mk_set]
  obtain ⟨e⟩ := Cardinal.eq.1 hβ
  have hE : ErdosProp β := arrow_mk.1 (by rw [mk_ord_toType]; exact h.1.mono hcon)
  have hK : ¬ ErdosProp K := fun hK => h.not_arrow hμ (arrow_mk.2 hK)
  obtain ⟨_, _⟩ := exists_wellFoundedLT K
  have hKne : Nonempty K := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    obtain ⟨H, hH, -⟩ := hE fun _ => true
    have : Finite β := Finite.of_equiv _ e.symm
    exact hH (toFinite H)
  have hd : ∀ A B : β, ∃ k, A ≠ B → ¬ (k ∈ e A ↔ k ∈ e B) := by
    intro A B
    by_cases hAB : A = B
    · exact ⟨hKne.some, fun h => absurd hAB h⟩
    · obtain ⟨k, hk⟩ := not_forall.1 fun h => hAB (e.injective (Set.ext h))
      exact ⟨k, fun _ => hk⟩
  choose d hd using hd
  unfold ErdosProp at hK
  push Not at hK
  obtain ⟨F, hF⟩ := hK
  let P : Option (Option ℕ) → (ℕ → β) → Prop
    | none => fun x => d (x 0) (x 1) = d (x 1) (x 2)
    | some none => fun x => d (x 0) (x 1) < d (x 1) (x 2)
    | some (some n) => fun x => F (blk (fun i => d (x (2 * i)) (x (2 * i + 1))) n) = true
  have hd2 : ∀ m n, FinDep fun x : ℕ → β => d (x m) (x n) := fun m n =>
    (finDep_eval m).map₂ (finDep_eval n) d
  have hP : ∀ i, FinDep (P i)
    | none => (hd2 0 1).map₂ (hd2 1 2) (· = ·)
    | some none => (hd2 0 1).map₂ (hd2 1 2) (· < ·)
    | some (some n) => by
        have h1 : FinDep fun x : ℕ → K => F (blk x n) = true :=
          (finDep_blk n).comp fun s => F s = true
        exact h1.subst (G := fun x : ℕ → β => fun i => d (x (2 * i)) (x (2 * i + 1)))
          fun k => hd2 _ _
  obtain ⟨x, hx, hxP⟩ := exists_indiscernible hE P hP
  have hne : ∀ m n, m < n → x m ≠ x n := fun m n h => (hx h).ne
  have hsh : ∀ n, StrictMono fun k => n + k := fun n a b h => Nat.add_lt_add_left h n
  rcases lt_trichotomy (d (x 0) (x 1)) (d (x 1) (x 2)) with h1 | h1 | h1
  · have hmono : StrictMono fun n => d (x n) (x (n + 1)) := strictMono_nat_of_lt_succ fun n =>
      (hxP (some none) _ (hsh n)).2 h1
    have hmono2 : StrictMono fun i => d (x (2 * i)) (x (2 * i + 1)) := fun i j hij =>
      hmono (a := 2 * i) (b := 2 * j) (by omega)
    obtain ⟨s, t, hs, ht, hst, hne⟩ := hF _ (infinite_range_of_injective hmono2.injective)
    refine hne (homogeneous_of_reindex F hmono2.injective (fun n a ha => ?_) s t hs ht hst)
    have := hxP (some (some n)) (fun k => 2 * a (k / 2) + k % 2) fun k l hkl => by
      dsimp only
      rcases Nat.lt_or_ge (k / 2) (l / 2) with h | h
      · have := ha h; omega
      · have h2 : k / 2 = l / 2 := by omega
        rw [h2]; omega
    refine Bool.eq_iff_iff.2 (Iff.trans (Eq.to_iff ?_) this)
    have e1 : ∀ i, 2 * i / 2 = i := fun i => by omega
    have e2 : ∀ i, (2 * i + 1) / 2 = i := fun i => by omega
    have e3 : ∀ i, (2 * i + 1) % 2 = 1 := fun i => by omega
    simp only [P, Function.comp_def, e1, e2, e3, Nat.mul_mod_right, Nat.add_zero]
  · -- three sets cannot pairwise differ in the same place
    have h2 : d (x 0) (x 2) = d (x 2) (x 3) := by
      have := (hxP none (fun k => if k = 0 then 0 else k + 1) fun a b hab => by
        dsimp only; split_ifs <;> omega).2 h1
      simpa [P] using this
    have h3 : d (x 1) (x 2) = d (x 2) (x 3) := by
      have := (hxP none _ (hsh 1)).2 h1
      simpa [P] using this
    have e0 := hd _ _ (hne 0 1 (by omega))
    have e1 := hd _ _ (hne 1 2 (by omega))
    have e2 := hd _ _ (hne 0 2 (by omega))
    rw [h1, h3] at e0
    rw [h3] at e1
    rw [h2] at e2
    tauto
  · have hdec : ∀ n, d (x (n + 1)) (x (n + 2)) < d (x n) (x (n + 1)) := fun n => by
      refine lt_of_le_of_ne (not_lt.1 fun h' => h1.not_gt ((hxP (some none) _ (hsh n)).1 h')) ?_
      exact fun h' => h1.ne' ((hxP none _ (hsh n)).1 h'.symm)
    exact (RelEmbedding.natGT (r := ((· < ·) : K → K → Prop)) (fun n => d (x n) (x (n + 1)))
      hdec).not_wellFounded (wellFounded_lt (α := K))

/-- The first `ω`-Erdős cardinal is strongly inaccessible. -/
theorem IsErdosCardinal.isInaccessible {lam : Cardinal.{u}} (h : IsErdosCardinal lam) :
    lam.IsInaccessible :=
  ⟨h.aleph0_lt, h.isRegular.2, fun _ hx => h.two_power_lt hx⟩

end KrillTreeErdosPosa

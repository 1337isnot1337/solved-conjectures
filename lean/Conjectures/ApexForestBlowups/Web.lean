import Conjectures.ApexForestBlowups.Grid

/-!
# Many connected sets that are linked pairwise

`isMinor_grid_of_linked`: if there are many disjoint connected sets and every two of them are linked by many
disjoint paths, then the graph has the `g × g` grid as a minor.

By `exists_preGrid_or_linkage` one can choose the paths between two of the sets such that only few of the
other sets meet many of them. Then there are `g * g` sets among the given ones such that the paths between
two of them hardly meet the others (`exists_free`). In the same way one finds disjoint paths for the different
pairs (`exists_connectors`), and this gives a clique minor.
-/

namespace ApexForestBlowups

open Finset Relation
open scoped Classical

universe u

open PathwidthFourBlowups KrillMinorClass

variable {V : Type u} {G G' : SimpleGraph V}

/-- The graph `G` without the edges at vertices of `D`. -/
def off (G : SimpleGraph V) (D : Set V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∉ D ∧ b ∉ D
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma off_le (D : Set V) : off G D ≤ G := fun _ _ h => h.1

lemma conn_mono (h : G ≤ G') {S : Set V} (hS : Conn G S) : Conn G' S :=
  conn_iff.2 ⟨hS.nonempty, fun x hx y hy => ((conn_iff.1 hS).2 x hx y hy).mono h subset_rfl⟩

lemma PreGrid.mono (h : G ≤ G') {r q : ℕ} {R : Fin r → Set V} {z : Fin r → Fin q → Set V}
    (H : PreGrid G r q R z) : PreGrid G' r q R z :=
  ⟨fun s => conn_mono h (H.row s), H.row_disj, fun s j => conn_mono h (H.seg s j), H.seg_disj, H.meet,
    H.avoid, fun s s' j hs => by
      obtain ⟨a, ha, b, hb, hab⟩ := H.next s s' j hs
      exact ⟨a, ha, b, hb, h hab⟩⟩

/-- A connected set of `off G D` with a vertex outside `D` is disjoint from `D`. -/
lemma notMem_of_conn_off {D S : Set V} (hS : Conn (off G D) S) {x : V} (hx : x ∈ S) (hxD : x ∉ D) :
    ∀ v ∈ S, v ∉ D := fun _ hv =>
  subset_of_no_cut (A := {v | v ∉ D}) hS ⟨x, hx, hxD⟩ (fun _ _ _ _ _ h => h.2.2) hv

/-- The vertices of a path form a connected set. -/
lemma conn_list {l : List V} (hl : l.IsChain G.Adj) (h : l ≠ []) : Conn G {v | v ∈ l} := by
  refine conn_of_root (List.getElem_mem (List.length_pos_iff.2 h)) fun v hv => ?_
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hv
  exact reach_getElem (Nat.zero_le _) hn (fun m hm _ _ => List.isChain_iff_getElem.1 hl m hm)
    fun m hm _ _ => List.getElem_mem hm

lemma Linkage.conn {S T : Set V} {κ : Type*} {p : κ → List V} (h : Linkage G S T p) (i : κ) :
    Conn G {v | v ∈ p i} :=
  conn_list (h.chain i) (List.length_pos_iff.1 (h.pos i))

/-- Disjoint connected sets that join `S e` to `T e` for `n` pairs `e`. -/
lemma exists_connectors (r : ℕ) {q : ℕ} (hq : 1 ≤ q) {ε : Type} (n : ℕ) : ∃ K : ℕ, ∀ {V : Type u}
    [Finite V] (G : SimpleGraph V) (E : Finset ε) (S T : ε → Set V), E.card = n →
    (∀ e ∈ E, Linked G (S e) (T e) K) →
    (∃ (R : Fin r → Set V) (z : Fin r → Fin q → Set V), PreGrid G r q R z) ∨
      ∃ Q : ε → Set V, (∀ e ∈ E, Conn G (Q e) ∧ (∃ v ∈ Q e, v ∈ S e) ∧ ∃ v ∈ Q e, v ∈ T e) ∧
        ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → Disjoint (Q e) (Q e') := by
  induction n with
  | zero =>
    refine ⟨0, fun {V _} G E S T hE _ => .inr ⟨fun _ => ∅, ?_⟩⟩
    rw [card_eq_zero.1 hE]
    simp
  | succ n ih =>
    obtain ⟨K, hK⟩ := ih
    obtain ⟨k, hk⟩ : ∃ k, k = K + q := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M, M = r * ((r + 1) * k + 1) * 2 ^ k + 1 := ⟨_, rfl⟩
    refine ⟨k + (n * M + 1), fun {V _} G E S T hE hL => or_iff_not_imp_left.2 fun hno => ?_⟩
    have := Fintype.ofFinite V
    obtain ⟨e₀, he₀⟩ := card_pos.1 (by omega : 0 < E.card)
    have hEc : (E.erase e₀).card = n := by rw [card_erase_of_mem he₀, hE]; rfl
    obtain ⟨P, hP⟩ := ((hL e₀ he₀).mono le_rfl (Nat.le_add_left _ _)).exists_linkage
    have hstep : ∀ e ∈ E, ∃ p : Fin k → List V, Linkage G (S e) (T e) p ∧
        (univ.filter fun i => q ≤ (univ.filter fun j => ∃ v ∈ p j, v ∈ P i).card).card < M :=
      fun e he => by
        obtain ⟨p, h1, h2⟩ := (exists_preGrid_or_linkage (P := fun i => {v | v ∈ P i}) hP.conn
          hP.disj ((hL e he).mono le_rfl (Nat.le_add_right _ _)) r hq).resolve_left hno
        refine ⟨p, h1, ?_⟩
        convert h2.trans_eq hM.symm
        exact Iff.rfl
    choose! p hp hpM using hstep
    -- a path for `e₀` that meets few of the other paths
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, ∀ e ∈ E.erase e₀,
        (univ.filter fun j => ∃ v ∈ p e j, v ∈ P i₀).card < q := by
      by_contra! hc
      have h1 : (univ : Finset (Fin (n * M + 1))) ⊆ (E.erase e₀).biUnion fun e =>
          univ.filter fun i => q ≤ (univ.filter fun j => ∃ v ∈ p e j, v ∈ P i).card := fun i _ => by
        obtain ⟨e, he, h⟩ := hc i
        exact mem_biUnion.2 ⟨e, he, mem_filter.2 ⟨mem_univ _, h⟩⟩
      have h2 := (card_le_card h1).trans (card_biUnion_le_card_mul _ _ M fun e he =>
        (hpM e (mem_of_mem_erase he)).le)
      rw [card_univ, Fintype.card_fin, hEc] at h2
      omega
    let D : Set V := {v | v ∈ P i₀}
    have hL' : ∀ e ∈ E.erase e₀, Linked (off G D) (S e \ D) (T e) K := by
      intro e he
      have hpe := hp e (mem_of_mem_erase he)
      have hav : ∀ j : {j // ¬ ∃ v ∈ p e j, v ∈ P i₀}, ∀ v ∈ p e j, v ∉ D := fun j v hv hvD =>
        j.2 ⟨v, hv, hvD⟩
      have h1 : Linkage (off G D) (S e \ D) (T e)
          fun j : {j // ¬ ∃ v ∈ p e j, v ∈ P i₀} => p e j :=
        ⟨fun j => List.isChain_iff_getElem.2 fun m hm => ⟨hpe.adj j m hm,
            hav j _ (List.getElem_mem _), hav j _ (List.getElem_mem _)⟩,
          fun j => hpe.nodup j, fun j => by
            obtain ⟨s, hs, hs'⟩ := hpe.head j
            exact ⟨s, ⟨hs, hav j _ (List.mem_of_head? hs')⟩, hs'⟩,
          fun j => hpe.last j, fun i j v hi hj => Subtype.ext (hpe.disj i j v hi hj)⟩
      refine h1.linked ?_
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype]
      have := hi₀ e he
      omega
    rcases hK (off G D) (E.erase e₀) (fun e => S e \ D) T hEc hL' with ⟨R, z, h⟩ | ⟨Q, hQ, hQd⟩
    · exact absurd ⟨R, z, h.mono (off_le D)⟩ hno
    have hQD : ∀ e ∈ E.erase e₀, Disjoint (Q e) D := fun e he => by
      obtain ⟨h1, ⟨x, hx, hxS⟩, -⟩ := hQ e he
      exact Set.disjoint_left.2 (notMem_of_conn_off h1 hx hxS.2)
    refine ⟨Function.update Q e₀ D, fun e he => ?_, fun e he e' he' hne => ?_⟩
    · rcases eq_or_ne e e₀ with rfl | hee
      · rw [Function.update_self]
        exact ⟨hP.conn i₀, ⟨_, List.getElem_mem _, hP.getElem_zero i₀⟩,
          ⟨_, List.getElem_mem _, hP.getElem_last i₀⟩⟩
      · rw [Function.update_of_ne hee]
        obtain ⟨h1, ⟨x, hx, hxS⟩, h2⟩ := hQ e (mem_erase.2 ⟨hee, he⟩)
        exact ⟨conn_mono (off_le D) h1, ⟨x, hx, hxS.1⟩, h2⟩
    · rcases eq_or_ne e e₀ with rfl | hee
      · rw [Function.update_self, Function.update_of_ne hne.symm]
        exact (hQD e' (mem_erase.2 ⟨hne.symm, he'⟩)).symm
      · rcases eq_or_ne e' e₀ with rfl | hee'
        · rw [Function.update_self, Function.update_of_ne hee]
          exact hQD e (mem_erase.2 ⟨hee, he⟩)
        · rw [Function.update_of_ne hee, Function.update_of_ne hee']
          exact hQd e (mem_erase.2 ⟨hee, he⟩) e' (mem_erase.2 ⟨hee', he'⟩) hne

/-- Counting the functions with a property that few values at the place `c` have. -/
lemma card_mul_le {h t M : ℕ} (c : Fin h) (B : (Fin h → Fin t) → Prop)
    (hB : ∀ φ : Fin h → Fin t, (univ.filter fun x => B (Function.update φ c x)).card ≤ M) :
    t * (univ.filter B).card ≤ M * t ^ h := by
  have h1 : ((univ.filter B) ×ˢ (univ : Finset (Fin t))).card ≤
      ((univ : Finset (Fin h → Fin t)).sigma fun φ =>
        univ.filter fun x => B (Function.update φ c x)).card := by
    refine card_le_card_of_injOn (fun y => ⟨Function.update y.1 c y.2, y.1 c⟩) ?_ ?_
    · rintro ⟨φ, x⟩ hy
      have hy := (mem_filter.1 (mem_product.1 (mem_coe.1 hy)).1).2
      refine mem_coe.2 (mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, ?_⟩⟩)
      simpa using hy
    · rintro ⟨φ, x⟩ - ⟨φ', x'⟩ - hy
      simp only [Sigma.mk.injEq, heq_eq_eq] at hy
      have h2 := congrFun hy.1 c
      simp only [Function.update_self] at h2
      refine Prod.ext (funext fun i => ?_) h2
      rcases eq_or_ne i c with rfl | hi
      · exact hy.2
      · have := congrFun hy.1 i
        simpa [Function.update_of_ne hi] using this
  rw [card_product, card_sigma, card_univ, Fintype.card_fin, mul_comm] at h1
  refine h1.trans ((sum_le_card_nsmul _ _ M fun φ _ => hB φ).trans (le_of_eq ?_))
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- If every pair of `t` points is bad for fewer than `M` points, then there are `h` points none of which is
bad for two others. -/
lemma exists_free {h t M : ℕ} (ht : h ^ 3 * (M + 1) < t) (Bad : Fin t → Fin t → Fin t → Prop)
    (hB : ∀ i j, i ≠ j → (univ.filter fun c => Bad i j c).card ≤ M) :
    ∃ φ : Fin h → Fin t, Function.Injective φ ∧
      ∀ a b c, a ≠ b → c ≠ a → c ≠ b → ¬ Bad (φ a) (φ b) (φ c) := by
  let E : Fin h × Fin h × Fin h → (Fin h → Fin t) → Prop := fun τ φ =>
    τ.2.2 ≠ τ.1 ∧ (φ τ.2.2 = φ τ.1 ∨
      τ.2.2 ≠ τ.2.1 ∧ φ τ.1 ≠ φ τ.2.1 ∧ Bad (φ τ.1) (φ τ.2.1) (φ τ.2.2))
  have hE : ∀ τ, t * (univ.filter (E τ)).card ≤ (M + 1) * t ^ h := by
    rintro ⟨a, b, c⟩
    convert card_mul_le c (E (a, b, c)) fun φ => ?_
    by_cases hca : c = a
    · simp [E, hca]
    have h1 : (univ.filter fun x => E (a, b, c) (Function.update φ c x)) ⊆
        insert (φ a) (univ.filter fun x => φ a ≠ φ b ∧ Bad (φ a) (φ b) x) := by
      intro x hx
      obtain ⟨-, h1⟩ := (mem_filter.1 hx).2
      dsimp only at h1
      rw [Function.update_self, Function.update_of_ne (Ne.symm hca)] at h1
      rcases h1 with h1 | ⟨h1, h2, h3⟩
      · exact mem_insert.2 (.inl h1)
      · rw [Function.update_of_ne (Ne.symm h1)] at h2 h3
        exact mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, h2, h3⟩)
    have h2 := (card_le_card h1).trans (card_insert_le _ _)
    refine le_trans (le_of_eq (by congr)) (h2.trans (Nat.add_le_add_right ?_ 1))
    by_cases hab : φ a = φ b
    · simp [hab]
    · simpa [hab] using hB _ _ hab
  obtain ⟨φ, hφ⟩ : ∃ φ, ∀ τ, ¬ E τ φ := by
    by_contra! hc
    have h1 : (univ : Finset (Fin h → Fin t)) ⊆ univ.biUnion fun τ => univ.filter (E τ) :=
      fun φ _ => by
        obtain ⟨τ, hτ⟩ := hc φ
        exact mem_biUnion.2 ⟨τ, mem_univ _, mem_filter.2 ⟨mem_univ _, hτ⟩⟩
    have h2 := Nat.mul_le_mul_left t ((card_le_card h1).trans card_biUnion_le)
    rw [mul_sum] at h2
    have h3 := h2.trans (sum_le_card_nsmul _ _ _ fun τ _ => hE τ)
    simp only [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, smul_eq_mul] at h3
    have h4 : 0 < t ^ h := pow_pos (by omega) _
    have h5 : t * t ^ h ≤ h ^ 3 * (M + 1) * t ^ h := h3.trans (le_of_eq (by ring))
    exact absurd (Nat.le_of_mul_le_mul_right h5 h4) (not_le.2 ht)
  refine ⟨φ, fun a b hab => ?_, fun a b c hab hca hcb hbad => ?_⟩
  · by_contra hne
    exact hφ (b, b, a) ⟨hne, .inl hab⟩
  · refine hφ (a, b, c) ⟨hca, .inr ⟨hcb, fun h1 => ?_, hbad⟩⟩
    exact hφ (b, b, a) ⟨hab, .inl h1⟩

/-- The part of a walk from `A` to `B` between the last vertex in `A` and the next vertex in `B`. -/
lemma reach_inner {A B Y : Set V} (hAB : Disjoint A B) (hadj : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    {s t : V} (h : Reach G Y s t) (hs : s ∈ A) (ht : t ∈ B) :
    ∃ s' ∈ Y \ (A ∪ B), (∃ x ∈ A, G.Adj x s') ∧ ∃ t', (∃ y ∈ B, G.Adj y t') ∧
      Reach G (Y \ (A ∪ B)) s' t' := by
  have key : (∃ s' ∈ Y \ (A ∪ B), (∃ x ∈ A, G.Adj x s') ∧ ∃ t', (∃ y ∈ B, G.Adj y t') ∧
      Reach G (Y \ (A ∪ B)) s' t') ∨ s ∈ B ∨
      s ∉ A ∪ B ∧ ∃ t', (∃ y ∈ B, G.Adj y t') ∧ Reach G (Y \ (A ∪ B)) s t' := by
    clear hs
    induction h using ReflTransGen.head_induction_on with
    | refl => exact .inr (.inl ht)
    | @head a b hab _ ih =>
      rcases ih with h | h | ⟨h1, t', h2, h3⟩
      · exact .inl h
      · by_cases haB : a ∈ B
        · exact .inr (.inl haB)
        · refine .inr (.inr ⟨?_, a, ⟨b, h, hab.1.symm⟩, .refl⟩)
          rintro (haA | haB')
          exacts [hadj a haA b h hab.1, haB haB']
      · by_cases haA : a ∈ A
        · exact .inl ⟨b, ⟨hab.2, h1⟩, ⟨a, haA, hab.1⟩, t', h2, h3⟩
        by_cases haB : a ∈ B
        · exact .inr (.inl haB)
        exact .inr (.inr ⟨not_or.2 ⟨haA, haB⟩, t', h2, .head ⟨hab.1, hab.2, h1⟩ h3⟩)
  rcases key with h | h | h
  · exact h
  · exact absurd h (Set.disjoint_left.1 hAB hs)
  · exact absurd (.inl hs) h.1

/-- **Many disjoint connected sets that are linked pairwise by many paths give a grid minor.** -/
theorem isMinor_grid_of_linked (g : ℕ) : ∃ t k : ℕ, ∀ {V : Type u} [Finite V] {G : SimpleGraph V}
    {A : Fin t → Set V}, (∀ i, Conn G (A i)) → (∀ i j, i ≠ j → Disjoint (A i) (A j)) →
    (∀ i j, i ≠ j → Linked G (A i) (A j) k) → IsMinor (grid g) G := by
  obtain ⟨r, q, hq, hgrid⟩ := PreGrid.isMinor_grid.{u} g
  obtain ⟨h, hh⟩ : ∃ h, h = g * g := ⟨_, rfl⟩
  have hcon := fun n => exists_connectors.{u} r hq (ε := Fin h × Fin h) n
  choose K hK using hcon
  -- one bound for all numbers of pairs
  obtain ⟨K₀, hK₀⟩ : ∃ K₀, ∀ n ≤ h * h, K n ≤ K₀ :=
    ⟨(range (h * h + 1)).sup K, fun n hn => le_sup (f := K) (mem_range.2 (by omega))⟩
  obtain ⟨k, hk⟩ : ∃ k, k = K₀ + h * q := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = r * ((r + 1) * k + 1) * 2 ^ k + 1 := ⟨_, rfl⟩
  refine ⟨h ^ 3 * (M + 1) + 1, k, fun {V _ G A} hAc hAd hAl => ?_⟩
  have := Fintype.ofFinite V
  by_contra hmin
  have hno : ∀ G' ≤ G, ¬ ∃ (R : Fin r → Set V) (z : Fin r → Fin q → Set V), PreGrid G' r q R z :=
    fun G' hG' ⟨R, z, h⟩ => hmin (hgrid (h.mono hG'))
  have hstep : ∀ i j, i ≠ j → ∃ p : Fin k → List V, Linkage G (A i) (A j) p ∧
      (univ.filter fun c => q ≤ (univ.filter fun l => ∃ v ∈ p l, v ∈ A c).card).card ≤ M :=
    fun i j hij => by
      obtain ⟨p, h1, h2⟩ := (exists_preGrid_or_linkage hAc (fun i j v h1 h2 => by
        by_contra hij
        exact Set.disjoint_left.1 (hAd i j hij) h1 h2) (hAl i j hij) r hq).resolve_left
          (hno G le_rfl)
      exact ⟨p, h1, h2.le.trans_eq hM.symm⟩
  choose! p hp hpM using hstep
  obtain ⟨φ, hφ, hfree⟩ := exists_free (Nat.lt_add_one _) (fun i j c =>
    q ≤ (univ.filter fun l => ∃ v ∈ p i j l, v ∈ A c).card) fun i j hij => by convert hpM i j hij
  let U : Set V := {v | ∃ a, v ∈ A (φ a)}
  let S : Fin h → Set V := fun a => {v | v ∉ U ∧ ∃ x ∈ A (φ a), G.Adj x v}
  let E : Finset (Fin h × Fin h) := univ.filter fun e => e.1 < e.2 ∧
    ∀ x ∈ A (φ e.1), ∀ y ∈ A (φ e.2), ¬ G.Adj x y
  have hEc : E.card ≤ h * h := (card_le_univ _).trans (by simp)
  have hL : ∀ e ∈ E, Linked (off G U) (S e.1) (S e.2) (K E.card) := by
    rintro ⟨a, b⟩ he X hX
    obtain ⟨hab, hadj⟩ := (mem_filter.1 he).2
    dsimp only at hab hadj ⊢
    have hab' := hφ.ne hab.ne
    have hpab := hp _ _ hab'
    -- a path that avoids `X` and the other sets
    obtain ⟨l, hlX, hlA⟩ : ∃ l, (∀ v ∈ p (φ a) (φ b) l, v ∉ X) ∧
        ∀ c, c ≠ a → c ≠ b → ∀ v ∈ p (φ a) (φ b) l, v ∉ A (φ c) := by
      by_contra! hc
      have h1 : (univ : Finset (Fin k)) ⊆
          (univ.filter fun l => ∃ v ∈ p (φ a) (φ b) l, v ∈ X) ∪
          (univ.filter fun c => c ≠ a ∧ c ≠ b).biUnion fun c =>
            univ.filter fun l => ∃ v ∈ p (φ a) (φ b) l, v ∈ A (φ c) := by
        intro l _
        by_cases hl : ∃ v ∈ p (φ a) (φ b) l, v ∈ X
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hl⟩)
        · push Not at hl
          obtain ⟨c, hca, hcb, h⟩ := hc l hl
          exact mem_union_right _ (mem_biUnion.2 ⟨c, mem_filter.2 ⟨mem_univ _, hca, hcb⟩,
            mem_filter.2 ⟨mem_univ _, h⟩⟩)
      have h2 : (univ.filter fun l => ∃ v ∈ p (φ a) (φ b) l, v ∈ X).card ≤ X.card := by
        have h3 : ∀ l : Fin k, ∃ v, (∃ v ∈ p (φ a) (φ b) l, v ∈ X) → v ∈ p (φ a) (φ b) l ∧ v ∈ X :=
          fun l => by
            by_cases hl : ∃ v ∈ p (φ a) (φ b) l, v ∈ X
            · obtain ⟨v, hv⟩ := hl
              exact ⟨v, fun _ => hv⟩
            · obtain ⟨x, -⟩ := (hAc (φ a)).nonempty
              exact ⟨x, fun h => absurd h hl⟩
        choose f hf using h3
        refine card_le_card_of_injOn f (fun l hl => (hf l (mem_filter.1 hl).2).2) ?_
        intro l hl l' hl' hll
        exact hpab.disj l l' (f l) (hf l (mem_filter.1 (mem_coe.1 hl)).2).1
          (by rw [show f l = f l' from hll]; exact (hf l' (mem_filter.1 (mem_coe.1 hl')).2).1)
      have h3 : ((univ.filter fun c => c ≠ a ∧ c ≠ b).biUnion fun c =>
          univ.filter fun l => ∃ v ∈ p (φ a) (φ b) l, v ∈ A (φ c)).card ≤ h * q := by
        refine (card_biUnion_le_card_mul _ _ q fun c hc => ?_).trans
          (Nat.mul_le_mul_right q ((card_le_univ _).trans (by simp)))
        obtain ⟨h4, h5⟩ := (mem_filter.1 hc).2
        exact (not_le.1 (hfree a b c hab.ne h4 h5)).le
      have h4 := (card_le_card h1).trans (card_union_le _ _)
      rw [card_univ, Fintype.card_fin] at h4
      have := hK₀ _ hEc
      omega
    obtain ⟨s', hs', hs, t', ht, hst⟩ := reach_inner (hAd _ _ hab') hadj
      (Y := {v | v ∈ p (φ a) (φ b) l})
      (reach_getElem (Nat.zero_le _) _ (fun m hm _ _ => hpab.adj l m hm)
        fun m hm _ _ => List.getElem_mem hm) (hpab.getElem_zero l) (hpab.getElem_last l)
    have hY : ∀ v ∈ {v | v ∈ p (φ a) (φ b) l} \ (A (φ a) ∪ A (φ b)), v ∉ U := by
      rintro v ⟨hv, hvA⟩ ⟨c, hc⟩
      by_cases hca : c = a
      · exact hvA (.inl (hca ▸ hc))
      by_cases hcb : c = b
      · exact hvA (.inr (hcb ▸ hc))
      exact hlA c hca hcb v hv hc
    refine ⟨s', ⟨hY _ hs', hs⟩, hlX _ hs'.1, t', ⟨hY _ (Reach.mem hst hs'), ht⟩, ?_⟩
    clear ht
    induction hst with
    | refl => exact .refl
    | tail h1 h2 ih =>
      exact ih.tail ⟨⟨h2.1, hY _ (Reach.mem h1 hs'), hY _ h2.2⟩, hlX _ h2.2.1⟩
  obtain ⟨Q, hQ, hQd⟩ := (hK _ (off G U) E (fun e => S e.1) (fun e => S e.2) rfl hL).resolve_left
    (hno _ (off_le U))
  have hQU : ∀ e ∈ E, ∀ v ∈ Q e, v ∉ U := fun e he => by
    obtain ⟨h1, ⟨x, hx, hxS⟩, -⟩ := hQ e he
    exact notMem_of_conn_off h1 hx hxS.1
  refine hmin (isMinor_grid_of_top ?_)
  rw [← hh]
  refine ⟨fun a => {v | v ∈ A (φ a) ∨ ∃ e ∈ E, e.1 = a ∧ v ∈ Q e}, fun a => ?_, fun a b hab => ?_,
    fun a b hab => ?_⟩
  · obtain ⟨x, hx⟩ := (hAc (φ a)).nonempty
    have h1 : ∀ v ∈ A (φ a), Reach G {v | v ∈ A (φ a) ∨ ∃ e ∈ E, e.1 = a ∧ v ∈ Q e} x v :=
      fun v hv => ((conn_iff.1 (hAc (φ a))).2 x hx v hv).mono le_rfl fun _ => .inl
    refine conn_of_root (.inl hx) ?_
    rintro v (hv | ⟨e, he, rfl, hv⟩)
    · exact h1 v hv
    · obtain ⟨h2, ⟨s, hs, -, y, hy, hys⟩, -⟩ := hQ e he
      have hsub : Q e ⊆ {v | v ∈ A (φ e.1) ∨ ∃ e' ∈ E, e'.1 = e.1 ∧ v ∈ Q e'} := fun v hv =>
        .inr ⟨e, he, rfl, hv⟩
      exact ((h1 y hy).tail ⟨hys, hsub hs⟩).trans
        (((conn_iff.1 h2).2 s hs v hv).mono (off_le U) hsub)
  · refine Set.disjoint_left.2 ?_
    rintro v (h1 | ⟨e, he, rfl, h1⟩) (h2 | ⟨e', he', rfl, h2⟩)
    · exact Set.disjoint_left.1 (hAd _ _ (hφ.ne hab)) h1 h2
    · exact hQU _ he' v h2 ⟨a, h1⟩
    · exact hQU _ he v h1 ⟨b, h2⟩
    · exact Set.disjoint_left.1 (hQd e he e' he' fun h => hab (congrArg Prod.fst h)) h1 h2
  · have key : ∀ a b, a < b → ∃ x, (x ∈ A (φ a) ∨ ∃ e ∈ E, e.1 = a ∧ x ∈ Q e) ∧
        ∃ y ∈ A (φ b), G.Adj x y := by
      intro a b hab
      by_cases h1 : ∀ x ∈ A (φ a), ∀ y ∈ A (φ b), ¬ G.Adj x y
      · have he : (a, b) ∈ E := mem_filter.2 ⟨mem_univ _, hab, h1⟩
        obtain ⟨-, -, x, hx, -, y, hy, hxy⟩ := hQ _ he
        exact ⟨x, .inr ⟨_, he, rfl, hx⟩, y, hy, hxy.symm⟩
      · push Not at h1
        obtain ⟨x, hx, y, hy, hxy⟩ := h1
        exact ⟨x, .inl hx, y, hy, hxy⟩
    rcases lt_or_gt_of_ne hab.ne with h1 | h1
    · obtain ⟨x, hx, y, hy, hxy⟩ := key a b h1
      exact ⟨x, hx, y, .inl hy, hxy⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := key b a h1
      exact ⟨y, .inl hy, x, hx, hxy.symm⟩

end ApexForestBlowups

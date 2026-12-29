import StarExtraLower

/-!
# Binomial loss for two splitting levels

Take a largest code in which agreement on any k coordinates determines
the entire word. Every word agrees with a codeword on some k coordinates.
For each fixed codeword and set of k coordinates there are at most
B^(p-k) such words. This covering count works for an arbitrary alphabet.
-/

namespace Stars.Extras
open Finset
open scoped Classical

variable {p k B : ℕ}

private theorem covering_code (kp : k ≤ p) (B : ℕ) :
    ∃ C : Finset (Fin p → Fin B), Determines C k ∧
      ∀ x : Fin p → Fin B, ∃ y ∈ C, ∃ S ∈ powersetCard k (univ : Finset (Fin p)), Agree S x y := by
  let family := univ.filter fun C : Finset (Fin p → Fin B) => Determines C k
  have start : family.Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_univ _, fun _ _ _ hx => False.elim (notMem_empty _ hx)⟩⟩
  obtain ⟨C,hC,largest⟩ := exists_max_image family Finset.card start
  have code := (mem_filter.mp hC).2
  refine ⟨C, code, ?_⟩
  intro x
  by_cases member : x ∈ C
  · obtain ⟨S, sub, size⟩ := exists_subset_card_eq
      (show k ≤ (univ : Finset (Fin p)).card by simpa using kp)
    exact ⟨x, member, S, mem_powersetCard.mpr ⟨sub,size⟩, fun _ _ => rfl⟩
  by_contra miss
  have larger : Determines (insert x C) k := by
    intro S hs y hy z hz eq
    have mem : S ∈ powersetCard k (univ : Finset (Fin p)) :=
      mem_powersetCard.mpr ⟨subset_univ _,hs⟩
    rcases mem_insert.mp hy with rfl|yc <;> rcases mem_insert.mp hz with rfl|zc
    · rfl
    · exact False.elim (miss ⟨_,zc,S,mem,eq⟩)
    · exact False.elim (miss ⟨_,yc,S,mem,fun i hi => (eq i hi).symm⟩)
    · exact code S hs _ yc _ zc eq
  have le := largest (insert x C) (mem_filter.mpr ⟨mem_univ _,larger⟩)
  rw [card_insert_of_notMem member] at le
  omega

/-- Outside the prescribed coordinates there are only p-k free positions. -/
private theorem agreement_count (x : Fin p → Fin B) (S : Finset (Fin p)) :
    (univ.filter fun y => Agree S y x).card ≤ B^(p-S.card) := by
  let rest (y : Fin p → Fin B) (i : ↥(Sᶜ)) := y i
  have le : (univ.filter fun y => Agree S y x).card ≤
      (univ : Finset (↥(Sᶜ) → Fin B)).card := by
    refine card_le_card_of_injOn rest (fun _ _ => mem_univ _) ?_
    intro y hy z hz eq
    funext i
    by_cases hi : i ∈ S
    · exact ((mem_filter.mp hy).2 i hi).trans ((mem_filter.mp hz).2 i hi).symm
    · exact congrFun eq ⟨i, mem_compl.mpr hi⟩
  simpa only [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, card_compl]
    using le

/-- A code on B symbols with dimension parameter p-t and loss at most
the number of t-subsets of its p coordinates. -/
theorem packing_code (p t B : ℕ) (tp : t ≤ p) (positive : 0 < B) :
    ∃ C : Finset (Fin p → Fin B), Determines C (p-t) ∧
      B^(p-t) ≤ p.choose t * C.card := by
  obtain ⟨C, code, cover⟩ := covering_code (Nat.sub_le p t) B
  let sets := powersetCard (p-t) (univ : Finset (Fin p))
  let cell (u : (Fin p → Fin B) × Finset (Fin p)) := univ.filter fun y => Agree u.2 y u.1
  have sub : (univ : Finset (Fin p → Fin B)) ⊆ (C ×ˢ sets).biUnion cell := by
    intro x _
    obtain ⟨y,hy,S,hS,agree⟩ := cover x
    exact mem_biUnion.mpr ⟨(y,S),mem_product.mpr ⟨hy,hS⟩,mem_filter.mpr ⟨mem_univ _,agree⟩⟩
  have cap (u) (hu : u ∈ C ×ˢ sets) : (cell u).card ≤ B^t := by
    have sz := (mem_powersetCard.mp (mem_product.mp hu).2).2
    have le := agreement_count u.1 u.2
    rwa [show p-u.2.card = t by omega] at le
  have total : (univ : Finset (Fin p → Fin B)).card ≤ (C ×ˢ sets).card * B^t :=
    (card_le_card sub).trans (card_biUnion_le.trans
      (sum_le_card_nsmul _ (fun u => (cell u).card) (B^t) cap))
  unfold sets at total
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, card_product,
    card_powersetCard, card_univ, Fintype.card_fin, Nat.choose_symm tp, mul_comm C.card] at total
  refine ⟨C, code, Nat.le_of_mul_le_mul_right ?_ (pow_pos positive t)⟩
  rwa [← pow_add, Nat.sub_add_cancel tp]


variable {r n a b : ℕ} {d : ℕ → ℕ}

/-- Restrict the alphabet for the first term. For the second term use
the packing code on the second alphabet and the first alphabet for
independent private labels. -/
theorem packing_lower (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : a < b)
    (active : ∀ k, k ∈ [a,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (fit : d a * d b ≤ n) :
    target r n a b (d a) (d b) ≤
      (a+1).choose (min (a+1) (b-a)) * relationMaximum r n d := by
  obtain ⟨lo,_,split⟩ := (active a).mp (by simp)
  obtain ⟨_,br,big⟩ := (active b).mp (by simp)
  let t := min (a+1) (b-a)
  have tp : t ≤ a+1 := min_le_left _ _
  have dim : a+1-t = a+1-(b-a) := by unfold t; omega
  obtain ⟨C,code,packed⟩ := packing_code (a+1) t (d b) tp (by omega)
  rw [dim] at code
  have space : Fintype.card (Fin (d b) × Fin (d a)) ≤ Fintype.card (Fin (d a * d b)) := by
    simp [Nat.mul_comm]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le space
  obtain ⟨R, count, cheap⟩ := tagged_relation C code e
  have lower := marked_lower pos ab lo br split fit (p := a+1) (by omega) (by omega)
    R (fun _ => cheap)
  rw [count, ← Nat.sub_sub] at lower
  apply max_le
  · exact (alphabet_lower pos ab active fit).trans (Nat.le_mul_of_pos_left _ (Nat.choose_pos tp))
  apply le_trans _ (Nat.mul_le_mul_left _ lower)
  have labels : d a^(a+1-t) * d a^t = d a^(a+1) := by rw [← pow_add, Nat.sub_add_cancel tp]
  change n^(r-a-1) * (d a*d b)^(a+1-t) * d a^t ≤ _
  calc
    _ = n^(r-a-1) * (d b^(a+1-t) * (d a^(a+1-t) * d a^t)) := by rw [mul_pow]; ring
    _ = n^(r-a-1) * (d b^(a+1-t) * d a^(a+1)) := by rw [labels]
    _ ≤ n^(r-a-1) * ((a+1).choose t * C.card * d a^(a+1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ packed)
    _ = _ := by unfold t; ring

end Stars.Extras

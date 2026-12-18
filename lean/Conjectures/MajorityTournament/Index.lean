module

public import Conjectures.MajorityTournament.Order
public import Conjectures.MajorityTournament.Transport

/-!
# Transport the optimal order to a tournament indexed from zero
-/

@[expose] public section

noncomputable section
namespace MajorityTournament.Insertion
open Finset
open scoped Classical
variable {α : Type*} [Inhabited α] {V : Finset α} (G : α → α → Prop)

def pos (l : List α) (i : ℕ) : α := l[i]?.getD default

theorem pos_eq (l : List α) {i : ℕ} (hi : i < l.length) : pos l i = l[i] := by
  simp [pos, List.getElem?_eq_getElem hi]

theorem pos_bij {l : List α} (hl : l.Perm V.toList) :
    Set.BijOn (pos l) ↑(range l.length) ↑V := by
  have nodup := hl.nodup_iff.mpr V.nodup_toList
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have h := mem_range.mp hi
    rw [pos_eq l h]
    exact mem_toList.mp (hl.mem_iff.mp (List.getElem_mem h))
  · intro i hi j hj he
    have h := mem_range.mp hi
    have k := mem_range.mp hj
    rw [pos_eq l h, pos_eq l k] at he
    exact congrArg Fin.val ((nodup.get_inj_iff (i := ⟨i,h⟩) (j := ⟨j,k⟩)).mp he)
  · intro x hx
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp (hl.mem_iff.mpr (mem_toList.mpr hx))
    exact ⟨i, mem_range.mpr hi, (pos_eq l hi).trans e⟩

def seg (l : List α) (a b : ℕ) : List α := (l.drop a).take (b-a)

omit [Inhabited α] in
theorem seg_length {l : List α} {b : ℕ} (hb : b ≤ l.length) (a : ℕ) :
    (seg l a b).length = b - a := by
  simp only [seg, List.length_take, List.length_drop]
  omega

omit [Inhabited α] in
theorem seg_drop (l : List α) {a b : ℕ} (hab : a ≤ b) :
    seg l a b ++ l.drop b = l.drop a := by
  have h := List.take_append_drop (b-a) (l.drop a)
  rw [List.drop_drop, Nat.add_sub_of_le hab] at h
  exact h

theorem seg_index {l : List α} {a b i : ℕ} (hb : b ≤ l.length)
    (hai : a ≤ i) (hib : i < b) : pos l i ∈ seg l a b := by
  have hi : i < l.length := by omega
  have hj : i-a < (seg l a b).length := by rw [seg_length hb]; omega
  refine List.mem_iff_getElem.mpr ⟨i-a,hj,?_⟩
  rw [pos_eq l hi]
  simp only [seg, List.getElem_take, List.getElem_drop, Nat.add_sub_of_le hai]

omit [Inhabited α] in
theorem seg_sub {l : List α} {a b : ℕ} :
    List.Sublist (seg l a b) l :=
  (List.take_sublist _ _).trans (List.drop_sublist _ _)

theorem seg_image {l : List α} {b : ℕ} (hb : b ≤ l.length) (a : ℕ) :
    (Ico a b).image (pos l) = (seg l a b).toFinset := by
  ext y
  simp only [mem_image, mem_Ico, List.mem_toFinset]
  constructor
  · rintro ⟨i,⟨hai,hib⟩,rfl⟩
    exact seg_index hb hai hib
  · intro hy
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hy
    have il := hi
    rw [seg_length hb] at il
    have k : a+i < l.length := by omega
    exact ⟨a+i,⟨by omega,by omega⟩,by simp only [pos_eq l k, seg, List.getElem_take, List.getElem_drop]⟩

theorem seg_count {l : List α} (hn : l.Nodup) {b : ℕ} (hb : b ≤ l.length) (x a : ℕ) :
    before G (pos l x) (seg l a b) = interval (pull (pos l) G) x a b := by
  have hinj : Set.InjOn (pos l) ↑(Ico a b) := by
    intro i hi j hj e
    have h : i < l.length := lt_of_lt_of_le (mem_Ico.mp hi).2 hb
    have k : j < l.length := lt_of_lt_of_le (mem_Ico.mp hj).2 hb
    rw [pos_eq l h, pos_eq l k] at e
    exact congrArg Fin.val ((hn.get_inj_iff (i := ⟨i,h⟩) (j := ⟨j,k⟩)).mp e)
  have nd : (seg l a b).Nodup := seg_sub.nodup hn
  unfold before interval
  rw [← List.toFinset_card_of_nodup (nd.filter _), ← List.filter_toFinset,
    ← seg_image hb a, filter_image]
  exact card_image_of_injOn (hinj.mono (filter_subset _ _))

omit [Inhabited α] in
theorem total_len (x : α) (b : List α) (h : ∀ y ∈ b, G x y ↔ ¬ G y x) :
    before G x b + after G x b = b.length := by
  induction b with
  | nil => simp [before, after]
  | cons y b ih =>
    have hy := h y (by simp)
    specialize ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    unfold before after at *
    by_cases hxy : G x y
    · simp [hxy, hy.mp hxy]
      omega
    · have hyx : G y x := by by_contra H; exact hxy (hy.mpr H)
      simp [hxy, hyx]
      omega

theorem full_seg {l : List α} (hl : l.Perm V.toList) (ht : Tournament V G)
    {x b : ℕ} (hx : x < l.length) (hb : b ≤ l.length) (a : ℕ) (ex : x < a ∨ b ≤ x) :
    before G (pos l x) (seg l a b) + after G (pos l x) (seg l a b) = b-a := by
  have h := pos_bij hl
  rw [← seg_length hb a]
  apply total_len
  intro y hy
  have hey : y ∈ (Ico a b).image (pos l) := by rw [seg_image hb]; exact List.mem_toFinset.mpr hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hey
  obtain ⟨hai,hib⟩ := mem_Ico.mp hi
  have hi' := mem_range.mpr (lt_of_lt_of_le hib hb)
  have hx' := mem_range.mpr hx
  exact ht.pair _ (h.mapsTo hx') _ (h.mapsTo hi') (fun e => by
    have : x = i := h.injOn hx' hi' e
    omega)

omit [Inhabited α] in
theorem mass_ge (w : α → ℕ) {l : List α} {y : α} (hy : y ∈ l) : w y ≤ mass w l := by
  induction l with
  | nil => simp at hy
  | cons a l ih =>
    have he : mass w (a::l) = w a + mass w l := by simp [mass]
    rw [he]
    rcases List.mem_cons.mp hy with rfl | h
    · omega
    · specialize ih h
      omega

def rankWeight (V : Finset α) (x : α) := (V.card + 1) ^ deg V G x

theorem left_bounds (ht : Tournament V G) {l : List α} (hl : l.Perm V.toList)
    (best : Best G (rankWeight G V) l) {x : ℕ} (hx : x < l.length) {a : ℕ} (ha : a ≤ x) :
    x - a ≤ 2 * interval (pull (pos l) G) x a x ∧
    (x - a = 2 * interval (pull (pos l) G) x a x →
      ∀ y, a ≤ y → y < x → deg V G (pos l y) ≤ deg V G (pos l x)) := by
  have nd := hl.nodup_iff.mpr V.nodup_toList
  have el : l = l.take a ++ (seg l a x ++ pos l x :: l.drop (x+1)) := by
    rw [pos_eq l hx, ← List.drop_eq_getElem_cons hx, seg_drop l ha, List.take_append_drop]
  obtain ⟨h1,h2⟩ := move_left G (rankWeight G V) best _ _ _ _ el
  have h3 := full_seg G hl ht hx hx.le a (.inr le_rfl)
  rw [← seg_count G nd hx.le]
  refine ⟨by omega, ?_⟩
  intro eq y hay hyx
  specialize h2 (by omega)
  have hw := mass_ge (rankWeight G V) (seg_index hx.le hay hyx)
  have hw' := (hw.trans h2)
  rw [seg_length hx.le] at hw'
  have hlen : l.length = V.card := hl.length_eq.trans (length_toList V)
  unfold rankWeight at hw'
  by_contra! hn
  have hpow := Nat.pow_le_pow_right (show 0 < V.card + 1 by omega)
    (show deg V G (pos l x) + 1 ≤ deg V G (pos l y) from hn)
  rw [Nat.pow_succ, Nat.mul_comm] at hpow
  exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right (show x-a < V.card+1 by omega)
    (Nat.pow_pos (by omega)))) (hpow.trans hw')

theorem ordered_of_best (ht : Tournament V G) {l : List α} (hl : l.Perm V.toList)
    (best : Best G (rankWeight G V) l) : Ordered l.length (pull (pos l) G) := by
  refine ⟨pull_tournament (pos_bij hl) ht, ?_, ?_, ?_⟩
  · exact fun _ hx _ ha => (left_bounds G ht hl best hx ha).1
  · intro x hx b hb
    have nd := hl.nodup_iff.mpr V.nodup_toList
    have el : l = l.take x ++ (pos l x :: (seg l (x+1) b ++ l.drop (max b (x+1)))) := by
      have hs : seg l (x+1) b ++ l.drop (max b (x+1)) = l.drop (x+1) := by
        rcases le_total (x+1) b with h|h
        · rw [max_eq_left h, seg_drop l h]
        · simp [seg, Nat.sub_eq_zero_of_le h, max_eq_right h]
      rw [hs, pos_eq l hx, ← List.drop_eq_getElem_cons hx, List.take_append_drop]
    have hi := move_right G (rankWeight G V) best _ _ _ _ el
    have hlen := full_seg G hl ht hx hb (x+1) (.inl (by omega))
    rw [← seg_count G nd hb]
    omega
  · intro x hx a ha eq y hay hyx
    rw [pull_deg (pos_bij hl), pull_deg (pos_bij hl)]
    exact (left_bounds G ht hl best hx ha).2 eq y hay hyx

theorem order_exists (ht : Tournament V G) :
    ∃ f : ℕ → α, Set.BijOn f ↑(range V.card) ↑V ∧ Ordered V.card (pull f G) := by
  obtain ⟨l,hl,h⟩ := exists_best G (rankWeight G V) V.toList
  have e : l.length = V.card := hl.length_eq.trans (length_toList V)
  have ho := ordered_of_best G ht hl h
  have hb := pos_bij hl
  rw [e] at ho hb
  exact ⟨pos l,hb,ho⟩

end MajorityTournament.Insertion

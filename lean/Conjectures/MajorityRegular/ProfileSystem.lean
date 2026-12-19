module

public import Conjectures.MajorityRegular.ProfileBound
public import Conjectures.MajorityRegular.ListGraph

/-!
# Relating paired tests to the count model
-/

@[expose] public section

/-! Suppress selected labels by filtering tests and active trials.
At 76 trials the two full tests also supply a common label system. -/
namespace RegularMajority.Paired
noncomputable section
open Finset Equiv
open scoped Classical

variable {V I : Type*} [Fintype V] {t : Tests V I} {S R D : System V I}
  {v : V} {L : Finset Label} {T : Finset V}

structure Less (R S : System V I) : Prop where
  keys : R.keys ⊆ S.keys
  active : ∀ i, R.active i ⊆ S.active i

omit [Fintype V] in
lemma Less.refl (S : System V I) : Less S S := ⟨Subset.rfl,fun _ => Subset.rfl⟩

omit [Fintype V] in
lemma Less.trans (g : Less D R) (h : Less R S) : Less D S :=
  ⟨g.keys.trans h.keys, fun i => (g.active i).trans (h.active i)⟩

omit [Fintype V] in
lemma Less.fits (h : Less R S) (hf : Fits t S) : Fits t R :=
  fun i => (h.active i).trans (hf i)

omit [Fintype V] in
lemma Less.live (h : Less R S) {c : Draw V} (hc : accepts t 38 S c) : accepts t 38 R c := by
  intro i hi e
  exact hc i (h.keys hi) ⟨e.1,le_trans e.2 (card_le_card (filter_subset_filter _ (h.active i)))⟩

def remove (t : Tests V I) (S : System V I) (B : V → Label → Prop) : System V I :=
  ⟨S.keys.filter (fun i => ¬B (t.center i) (t.word i (t.center i))),
    fun i => (S.active i).filter (fun v => ¬B v (t.word i v))⟩

def suppress (t : Tests V I) (S : System V I) (v : V) (L : Finset Label) :=
  remove t S (fun x a => x = v ∧ a ∈ L)

def clear (t : Tests V I) (S : System V I) (v : V) := suppress t S v univ

omit [Fintype V] in
lemma remove_le (t : Tests V I) (S : System V I) (B : V → Label → Prop) :
    Less (remove t S B) S := ⟨filter_subset _ _,fun _ => filter_subset _ _⟩

omit [Fintype V] in
lemma sup_le (t : Tests V I) (S : System V I) (v : V) (L : Finset Label) :
    Less (suppress t S v L) S := remove_le _ _ _

omit [Fintype V] in
lemma clear_le (t : Tests V I) (S : System V I) (v : V) : Less (clear t S v) S :=
  sup_le _ _ _ _

omit [Fintype V] in
lemma sup_key {i : I} : i ∈ (suppress t S v L).keys ↔
    i ∈ S.keys ∧ ¬(t.center i = v ∧ t.word i v ∈ L) := by
  unfold suppress remove
  simp only [mem_filter]
  by_cases h : t.center i = v <;> simp [h]

omit [Fintype V] in
lemma sup_act {i : I} {x : V} : x ∈ (suppress t S v L).active i ↔
    x ∈ S.active i ∧ ¬(x = v ∧ t.word i v ∈ L) := by
  unfold suppress remove
  simp only [mem_filter]
  by_cases h : x = v <;> simp [h]

omit [Fintype V] in
lemma erase_center {i : I} (hi : i ∈ (clear t S v).keys) : t.center i ≠ v := by
  simpa [clear,sup_key] using (sup_key.mp hi).2

omit [Fintype V] in
lemma erase_trial (t : Tests V I) (S : System V I) (v : V) (i : I) :
    v ∉ (clear t S v).active i := by simp [clear,sup_act]

def Priced (t : Tests V I) (S : System V I) (v : V) : Prop :=
  ∀ L : Finset Label, Z t 38 (suppress t S v L) ≤ Counts.up L.card * Z t 38 S

namespace Counts

/-- The two distinguished labels on T are 0 and 1. Every test
prescribes a fixed label number on the part of its support in T. -/
structure Frame (t : Tests V I) (T : Finset V) where
  perm : V → Perm Label
  group : I → Label
  fixed : ∀ i x, x ∈ T → x ∈ insert (t.center i) (t.trials i) →
    perm x (group i) = t.word i x

variable {a : Label} (b : Frame t T)

def atTest {t : Tests V I} (i : I) (u : Draw V) (A : Finset T) (x : V) : Prop :=
  if h : x ∈ T then (⟨x,h⟩ : T) ∈ A else u x = t.word i x

def graph (S : System V I) : Model T (Draw V) := fun u a A =>
  ∀ i ∈ S.keys, b.group i = a →
    ¬(atTest (t := t) i u A (t.center i) ∧ 39 ≤ ((S.active i).filter (atTest (t := t) i u A)).card)

omit [Fintype V] in
lemma graph_closed (S : System V I) : closed (graph b S) := by
  intro u a A B h knew i hi e g
  have lift (x : V) : atTest (t := t) i u A x → atTest (t := t) i u B x := by
    unfold atTest; split
    · exact fun k => h k
    exact id
  apply knew i hi e
  exact ⟨lift _ g.1,g.2.trans (card_le_card (show (S.active i).filter (atTest (t := t) i u A) ⊆ (S.active i).filter (atTest (t := t) i u B) from fun x hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1,lift x (mem_filter.mp hx).2⟩))⟩

def block (Q : Mask T) (x : V) (a : Label) : Prop :=
  if h : x ∈ T then (⟨x,h⟩ : T) ∈ Q ((b.perm x).symm a) else False

def paint (d : Draw T) (u : Draw V) : Draw V := fun x =>
  if h : x ∈ T then b.perm x (d ⟨x,h⟩) else u x

local instance (T : Finset V) : DecidableEq T := fun _ _ => Classical.propDecidable _
def exchange : Perm (Draw T × Draw V) where
  toFun p := (fun x => (b.perm x).symm (p.2 x),paint b p.1 p.2)
  invFun p := (fun x => (b.perm x).symm (p.2 x),paint b p.1 p.2)
  left_inv p := by
    apply Prod.ext
    · funext x; simp [paint,x.property]
    · funext x; by_cases h : x ∈ T <;> simp [paint,h]
  right_inv p := by
    apply Prod.ext
    · funext x; simp [paint,x.property]
    · funext x; by_cases h : x ∈ T <;> simp [paint,h]

lemma exchange_sum (g : Draw V → ℝ) :
    (∑ d : Draw T, ∑ u, g (paint b d u)) = (Fintype.card (Draw T) : ℝ) * ∑ u, g u := by
  have h := Fintype.sum_equiv (exchange b) (fun p => g (paint b p.1 p.2))
    (fun p => g p.2) (fun _ => rfl)
  simpa [Fintype.sum_prod_type] using h

omit [Fintype V] in
lemma correct (Q : Mask T) (d : Draw T) (u : Draw V) (i : I) (x : V)
    (hx : x ∈ insert (t.center i) (t.trials i)) :
    atTest (t := t) i u (fill d Q (b.group i)) x ↔
      ¬block b Q x (t.word i x) ∧ paint b d u x = t.word i x := by
  by_cases h : x ∈ T
  · rw [← b.fixed i x h hx]
    simp [atTest,h,fill,support,block,paint,and_comm]
  simp [atTest,h,block,paint]

omit [Fintype V] in
lemma graph_live (hf : Fits t S) (Q : Mask T) (d : Draw T) (u : Draw V) :
    lives (graph b S) Q d u ↔ accepts t 38 (remove t S (block b Q)) (paint b d u) := by
  have eq (i : I) : ((S.active i).filter (atTest (t := t) i u (fill d Q (b.group i)))).card =
      hits ((remove t S (block b Q)).active i) (t.word i) (paint b d u) := by
    unfold hits remove
    rw [filter_filter]
    congr 1
    exact filter_congr fun x hx => correct b Q d u i x (mem_insert_of_mem (hf i hx))
  have ce (i : I) := correct b Q d u i (t.center i) (mem_insert_self _ _)
  constructor
  · intro h i hi v
    obtain ⟨hs,hn⟩ := mem_filter.mp hi
    apply h (b.group i) i hs rfl
    rw [eq,ce]
    exact ⟨⟨hn,v.1⟩,v.2⟩
  · intro h a i hi e hv
    subst a
    rw [eq,ce] at hv
    exact h i (mem_filter.mpr ⟨hi,hv.1.1⟩) ⟨hv.1.2,hv.2⟩

lemma graph_count (hf : Fits t S) (Q : Mask T) :
    count (graph b S) Q =
      (Fintype.card (Draw T) : ℝ) * Z t 38 (remove t S (block b Q)) := by
  unfold count Z mass
  simp_rw [graph_live b hf]
  exact exchange_sum b (fun u => mark (accepts t 38 (remove t S (block b Q)) u))

omit [Fintype V] in
lemma none_block (S : System V I) : remove t S (block b (fun _ => ∅)) = S := by
  have h (x : V) (a : Label) : ¬block b (fun _ => ∅) x a := by
    unfold block; split <;> simp
  simp [remove,h]

lemma graph_zero (hf : Fits t S) : m0 (graph b S) =
    (Fintype.card (Draw T) : ℝ) * Z t 38 S := by
  rw [m0,graph_count b hf,none_block]

omit [Fintype V] in
lemma paint_count (d : Draw T) (u : Draw V) (a : Label) :
    (support d a).card = hits T (fun x => b.perm x a) (paint b d u) := by
  let f : T ↪ V := Function.Embedding.subtype _
  rw [← card_map (f := f), hits]
  congr 1
  ext x
  by_cases h : x ∈ T
  · rw [mem_filter]
    simp [f,support,paint,h]
  · simp [f,support,h]

lemma graph_score (hf : Fits t S) (a : Label) : score (graph b S) a =
    (Fintype.card (Draw T) : ℝ) * mass (fun c =>
      hits T (fun x => b.perm x a) c = 38 ∧ accepts t 38 S c) := by
  unfold score mass
  rw [← exchange_sum b (fun c => mark (hits T (fun x => b.perm x a) c = 38 ∧ accepts t 38 S c))]
  apply sum_congr rfl
  intro d _
  simp_rw [graph_live b hf,none_block,← paint_count b]
  by_cases h : (support d a).card = 38 <;> simp [h,mark]

omit [Fintype V] in
lemma more (L : Finset Label) (A : Finset T) (x : T) (y : V) (a : Label) :
    block b (select L (insert x A)) y a ↔
      block b (select L A) y a ∨ y = x.val ∧ a ∈ L.map (b.perm x).toEmbedding := by
  by_cases e : y = x.val
  · subst y
    have h : a ∈ L.map (b.perm x).toEmbedding ↔ (b.perm x).symm a ∈ L := by
      rw [mem_map]
      constructor
      · rintro ⟨i,hi,rfl⟩; simpa using hi
      · exact fun hi => ⟨_,hi,(b.perm x).apply_symm_apply a⟩
    rw [h]
    by_cases ha : (b.perm x).symm a ∈ L <;> simp [block,select,x.property,ha]
  by_cases hy : y ∈ T
  · have neq : (⟨y,hy⟩ : T) ≠ x := fun h => e (congrArg Subtype.val h)
    by_cases ha : (b.perm y).symm a ∈ L <;> simp [block,select,hy,e,ha,neq]
  simp [block,hy,e]

omit [Fintype V] in
lemma more_cut (S : System V I) (L : Finset Label) (A : Finset T) (x : T) :
    remove t S (block b (select L (insert x A))) =
      suppress t (remove t S (block b (select L A))) x (L.map (b.perm x).toEmbedding) := by
  unfold suppress remove
  rw [System.mk.injEq]
  constructor
  · ext i; simp only [mem_filter,more,not_or,and_assoc]
  funext i
  ext y
  simp only [mem_filter,more,not_or,and_assoc]

lemma graph_charged (hf : Fits t S) (h : ∀ R, Less R S → ∀ x ∈ T, Priced t R x) :
    Charged (graph b S) := by
  intro L D x _
  rw [graph_count b hf,graph_count b hf,more_cut,mul_left_comm (up _)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have p := h _ (remove_le t S (block b (select L D))) x x.property (L.map (b.perm x).toEmbedding)
  rwa [card_map] at p

def exactAt (T : Finset V) (a : Draw V) (t : Tests V I) (S : System V I) :=
  mass (fun c => hits T a c = 38 ∧ accepts t 38 S c)

theorem exact_two
    (cert : tsum (fun i => slice (62+i)) 15 * 10^6 ≤ 4 * two * vol * den)
    (hf : Fits t S) (h : ∀ R, Less R S → ∀ x ∈ T, Priced t R x) (hm : T.card = 76) :
    (vol : ℝ) * (exactAt T (fun x => b.perm x 0) t S + exactAt T (fun x => b.perm x 1) t S) ≤
    2 * layer 76 38 * (2297/1000) * Z t 38 S := by
  have p := pair_bound cert (graph_closed b S) (graph_charged b hf h) (by simpa using hm)
  rw [graph_score b hf,graph_score b hf,graph_zero b hf] at p
  have pf : (0:ℝ) < Fintype.card (Draw T) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ pf
  unfold exactAt
  linarith only [p]

omit [Fintype V] in
lemma two_perm (a b : Label) (ne : a ≠ b) : ∃ p : Perm Label, p 0 = a ∧ p 1 = b := by
  let f : Bool → Label := fun u => if u then 1 else 0
  let g : Bool → Label := fun u => if u then b else a
  obtain ⟨p,h⟩ := Perm.exists_extending_pair f g
    (by intro x y; cases x <;> cases y <;> decide)
    (by intro x y; cases x <;> cases y <;> simp [g,ne,ne.symm])
  exact ⟨p,h false,h true⟩

omit [Fintype V] in
lemma frame_exists (ht : RegularMajority.ListBound.Separated t 38 78) {i j : I}
    (ha : T ⊆ t.trials i) (hb : T ⊆ t.trials j)
    (ne : ∀ x, t.word i x ≠ t.word j x) :
    ∃ u : Frame t T, (fun x => u.perm x 0) = t.word i ∧ (fun x => u.perm x 1) = t.word j := by
  choose p pa pb using fun x => two_perm _ _ (ne x)
  have type_of (r : I) : ∃ l, ∀ x ∈ T, x ∈ insert (t.center r) (t.trials r) →
      p x l = t.word r x := by
    by_cases h : ∀ x ∈ T, x ∈ insert (t.center r) (t.trials r) → t.word i x = t.word r x
    · exact ⟨0,fun x hx hx' => (pa x).trans (h x hx hx')⟩
    by_cases g : ∀ x ∈ T, x ∈ insert (t.center r) (t.trials r) → t.word j x = t.word r x
    · exact ⟨1,fun x hx hx' => (pb x).trans (g x hx hx')⟩
    push Not at h g
    obtain ⟨x,hx,hx',he⟩ := h
    obtain ⟨y,hy,hy',he'⟩ := g
    refine ⟨2,fun z hz hz' => ?_⟩
    have h0 := ht.separate i r x (ha hx) hx' (Ne.symm he) z (ha hz) hz'
    have h1 := ht.separate j r y (hb hy) hy' (Ne.symm he') z (hb hz) hz'
    obtain ⟨l,hl⟩ := (p z).surjective (t.word r z)
    rcases options l with rfl|rfl|rfl
    · exact (h0 ((pa z).symm.trans hl).symm).elim
    · exact (h1 ((pb z).symm.trans hl).symm).elim
    exact hl
  choose a ha using type_of
  exact ⟨⟨p,a,ha⟩,funext pa,funext pb⟩

end Counts
end
end RegularMajority.Paired

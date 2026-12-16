module

public import Conjectures.MajorityRegular.PairedTransfer

/-!
# Paying for overlap with the set of marked positions
-/

@[expose] public section

namespace RegularMajority.Paired
open Finset
open RegularMajority.ListBound (Moves Opposes)
open RegularMajority.ListBound (Separated)
open RegularMajority.Smooth (tally)
noncomputable section
open scoped Classical

structure Setup {V I : Type*} (t : Tests V I) extends Separated t 38 78 where
  row : V → Finset V
  length : ∀ x, (row x).card = 77
  subset : ∀ i, t.trials i ⊆ row (t.center i)
  pred : V → Finset V
  bound : ∀ v, (pred v).card ≤ 78
  inPred : ∀ x v, v ∈ row x → x ∈ pred v
  distinct : ∀ i j, t.center i = t.center j → i ≠ j → ∀ x, t.word i x ≠ t.word j x

variable {V I : Type*} [Fintype V] {t : Tests V I} {S R : System V I} {v : V} {i j : I}
  {n : ℕ} {A U T : Finset V} {L' : Finset Label}

def tails (t : Tests V I) (S : System V I) (v : V) :=
  (S.keys.filter (fun i => v ∈ S.active i)).image t.center
def Cheap (t : Tests V I) (S : System V I) (v : V) := (tails t S v).card ≤ 77

omit [Fintype V] in
lemma Cheap.down (h : Cheap t S v) (e : Less R S) : Cheap t R v := by
  apply le_trans _ h
  apply card_le_card
  apply image_mono
  intro i hi
  obtain ⟨ha,hb⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨e.keys ha,e.active _ hb⟩

omit [Fintype V] in
lemma tails_sub (ht : Setup t) (hf : Fits t S) : tails t S v ⊆ ht.pred v := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact ht.inPred _ _ (ht.subset _ (hf _ (mem_filter.mp hi).2))

omit [Fintype V] in
lemma cheap_of_absent (ht : Setup t) (hf : Fits t S) {x : V} (h : v ∈ ht.row x)
    (hx : ∀ i ∈ S.keys, t.center i ≠ x) : Cheap t S v := by
  have sub : tails t S v ⊆ (ht.pred v).erase x := by
    intro y hy
    refine mem_erase.mpr ⟨?_,tails_sub ht hf hy⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact hx _ (mem_filter.mp hi).1
  have le := card_le_card sub
  rw [card_erase_of_mem (ht.inPred x v h)] at le
  exact le.trans (Nat.sub_le_sub_right (ht.bound v) 1)

def opposition (b : Draw V) (v : V) := (univ : Finset Label).erase (b v)

omit [Fintype V] in
lemma opp_size (b : Draw V) (v : V) : (opposition b v).card = 2 := by
  rw [opposition,card_erase_of_mem (mem_univ _)]
  simp [Label]

omit [Fintype V] in
lemma align_one (t : Tests V I) (b : Draw V) (v : V) (S : System V I)
    (hl : ∀ a : Label, a ≠ b v → a ∈ L') :
    Aligned t b {v} S (suppress t S v L') := by
  have h := sup_le t S v L'
  refine ⟨h.keys,h.active,?_⟩
  intro i hi x hx e
  obtain rfl := mem_singleton.mp hx
  by_contra hn
  rcases e with g|g
  · exact (sup_key.mp hi).2 ⟨g,hl _ hn⟩
  exact (sup_act.mp g).2 ⟨rfl,hl _ hn⟩

omit [Fintype V] in
lemma align_opp (t : Tests V I) (b : Draw V) (v : V) (S : System V I) :
    Aligned t b {v} S (suppress t S v (opposition b v)) :=
  align_one t b v S fun _ h => mem_erase.mpr ⟨h,mem_univ _⟩

lemma price_opp (b : Draw V) (h : Priced t S v) :
    Z t 38 (suppress t S v (opposition b v)) ≤ L * Z t 38 S := by
  simpa only [opp_size,show Counts.up 2 = L by norm_num [Counts.up,Counts.fee,L]] using h (opposition b v)

lemma price_free (h : Priced t S v) : Z t 38 (clear t S v) ≤ K * Z t 38 S := by
  simpa [Label,Counts.up,K,clear] using h univ

omit [Fintype V] in
lemma clear_mono (e : Less R S) : Less (clear t R v) (clear t S v) := by
  refine ⟨fun _ a => sup_key.mpr ⟨e.keys (sup_key.mp a).1,(sup_key.mp a).2⟩,
    fun i _ a => sup_act.mpr ⟨e.active i (sup_act.mp a).1,(sup_act.mp a).2⟩⟩

omit [Fintype V] in
lemma clear_align {b : Draw V} (v : V) (h : Aligned t b A S R) :
    Aligned t b A (clear t S v) (clear t R v) := by
  have he := clear_mono (t := t) (v := v) (show Less R S from ⟨h.keys,h.active⟩)
  have hr := clear_le t R v
  exact ⟨he.keys,he.active,fun i hi x hx e =>
    h.agree i (hr.keys hi) x hx (e.imp_right (fun a => hr.active i a))⟩

/-- The optional extra suppression is at the additional forced successor. -/
def strongEvent (t : Tests V I) (S : System V I) (i : I) (T : Finset V) (v : V) (c : Draw V) :=
  pivot t 38 i T v c ∧ accepts t 38 (clear t S v) c

def joint (t : Tests V I) (S : System V I) (i j : I) (T : Finset V) (v : V) (c : Draw V) :=
  (pivot t 38 i T v c ∨ pivot t 38 j T v c) ∧ accepts t 38 (clear t S v) c

structure Safe (t : Tests V I) (S : System V I) : Prop where
  ctrl : Controlled t 38 weight S
  strong : ∀ i, i ∉ S.keys → ∀ T ⊆ t.trials i, ∀ v ∈ t.trials i, v ∉ T →
    mass (strongEvent t S i T v) ≤ boost * weight T.card * Z t 38 S
  pair : ∀ i j, i ∉ S.keys → j ∉ S.keys → i ≠ j → t.center i = t.center j →
    ∀ T ⊆ t.trials i, T ⊆ t.trials j → ∀ v ∈ t.trials i, v ∈ t.trials j →
      v ∉ T → T.card = 76 → mass (joint t S i j T v) ≤ 2 * Y * Z t 38 S
  price : ∀ v, Cheap t S v → Priced t S v

def Prior (t : Tests V I) (n : ℕ) := ∀ R, Fits t R → R.keys.card < n → Safe t R

lemma Earlier_of (ih : Prior t n) : Earlier t 38 weight n :=
  fun R hf h => (ih R hf h).ctrl

structure Meter (V : Type*) [Fintype V] where
  A : Finset V
  b : Draw V
  f : Draw V → ℝ
  c : ℝ
  nn : ∀ a, 0 ≤ f a
  cn : 0 ≤ c
  bound : ∀ ⦃W' E B⦄, W' ⊆ A → Funded b 15 A W' E B → tally f E ≤ c * B

def plain (V : Type*) [Fintype V] : Meter V where
  A := ∅
  b := fun _ => 0
  f := fun _ => 1
  c := 1
  nn := fun _ => zero_le_one
  cn := zero_le_one
  bound := by
    intro W' E B _ h
    rw [Funded] at h
    simpa only [tally,mass,one_mul] using h.1

def meter {m : ℕ} (hm : 71 ≤ m) (hm' : m ≤ 76) (ha : A.card = m-1) (b : Draw V) : Meter V where
  A := A
  b := b
  f := fun c => m * RegularMajority.Smooth.edge A b (RegularMajority.ListBound.g m 38) c
  c := limit m
  nn := fun _ => mul_nonneg (Nat.cast_nonneg _) (((long_row hm hm').2.1.bounds _).1)
  cn := lnn m
  bound := by
    intro W' E B h e
    have k := weighted_comparison hm hm' ha h e
    simpa only [tally,mul_sum,mul_assoc] using k

variable {B B' : ℝ} {b : Draw V} {W' : Finset V}

lemma Funded.mono {k : ℕ} {E : Draw V → Prop}
    (h : Funded b k A W' E B) (h' : B ≤ B') : Funded b k A W' E B' := by
  induction k generalizing A W' E B B' with
  | zero => exact le_trans (show mass E ≤ B from h) h'
  | succ k ih =>
    rw [Funded] at h ⊢
    refine ⟨h.1.trans h',fun x hx => ?_⟩
    obtain ⟨F,hm,hf⟩ := h.2 x hx
    exact ⟨F,hm,ih hf (mul_le_mul_of_nonneg_left h'
      (mul_nonneg (price_nn _ _) (zero_le_one.trans Lge)))⟩

lemma funded_empty (b : Draw V) (k : ℕ) (A W' : Finset V) (hB : 0 ≤ B) :
    Funded b k A W' (fun _ => False) B := by
  induction k generalizing A W' B with
  | zero => simpa [Funded,mass,mark] using hB
  | succ k ih =>
    rw [Funded]
    refine ⟨by simpa [mass,mark] using hB,fun x _ => ?_⟩
    exact ⟨fun _ => False, ⟨by simp,by simp⟩,ih _ _
      (mul_nonneg (mul_nonneg (price_nn _ _) (zero_le_one.trans Lge)) hB)⟩

/-- A common witness set. For two full rows their active sites coincide. -/
def watch (t : Tests V I) (J : Finset I) (U T : Finset V) (f : ℕ → Prop)
    (S : System V I) (c : Draw V) : Prop :=
  (∃ i ∈ J, fixedAt (t.word i) U c ∧ f (hits T (t.word i) c)) ∧ accepts t 38 S c

variable {J : Finset I}
omit [Fintype V] in
lemma erase_move {x : V} (hx : x ∈ A) (hu : x ∉ U)
    (ho : ∀ i ∈ J, Opposes b (t.word i) A (U ∪ T)) (ha : Aligned t b {x} S R)
    (f : ℕ → Prop) :
    Moves b (A ∩ (U ∪ T)) x (watch t J U T f S) (watch t J U (T.erase x) f R) := by
  have key (c c' : Draw V) (hc : watch t J U T f S c)
      (h : outside {x} c c') (he : ∀ i ∈ J, x ∈ T → c x ≠ t.word i x)
      (hr : accepts t 38 R c') : watch t J U (T.erase x) f R c' := by
    obtain ⟨⟨i,hi,hu',hv⟩,_⟩ := hc
    have e : hits (T.erase x) (t.word i) c' = hits T (t.word i) c := by
      unfold hits
      congr 1
      ext y
      by_cases ey : y = x
      · subst y
        by_cases ht : x ∈ T
        · simp [he i hi ht]
        · simp [ht]
      · simp [ey,h y (by simpa using ey)]
    refine ⟨⟨i,hi,fun y hy => ?_,e.symm ▸ hv⟩,hr⟩
    have hy' : y ≠ x := fun h => hu (h ▸ hy)
    exact (h y (by simpa using hy')).symm.trans (hu' y hy)
  rw [← empty_union ({x} : Finset V)] at ha
  constructor
  · intro c c' hc he h
    refine key c c' hc h (fun i hi ht e =>
      ho i hi x hx (mem_union_right _ ht) (e.symm.trans he)) ?_
    apply accepts_after ha hc.2 (by simp [fixedAt]) (by simpa using h)
    intro y hy hn
    exact (hn ((mem_singleton.mp hy).symm ▸ he)).elim
  · intro hx' c hc
    refine key c c hc (fun _ _ => rfl) (fun _ _ ht => ?_) ?_
    · exact (hx' (mem_inter.mpr ⟨hx,mem_union_right _ ht⟩)).elim
    · exact accepts_after ha hc.2 (by simp [fixedAt]) (fun _ _ => rfl) (fun _ _ _ => rfl)

def Compatible (t : Tests V I) (F : System V I → System V I) : Prop :=
  ∀ ⦃b : Draw V⦄ ⦃A S R⦄, Aligned t b A S R → Aligned t b A (F S) (F R)

theorem funded_watch (ih : Prior t n)
    (F : System V I → System V I) (hF : Compatible t F)
    (f : ℕ → Prop) (m : ℕ) (hB : 0 ≤ B)
    (bound : ∀ D ⊆ T, ∀ R, Less R S →
      mass (watch t J U D f (F R)) ≤ B * rho^(m-D.card) * Z t 38 R)
    (hm : T.card ≤ m) (hf : Fits t S) (hn : S.keys.card < n)
    (cheap : ∀ x ∈ A, Cheap t S x)
    (ho : ∀ i ∈ J, Opposes b (t.word i) A (U ∪ T)) (k : ℕ) :
    Funded b k A (A ∩ (U ∪ T)) (watch t J U T f (F S)) (B * rho^(m-T.card) * Z t 38 S) := by
  induction k generalizing A T S with
  | zero => exact bound T Subset.rfl S (Less.refl _)
  | succ k rec =>
    rw [Funded]
    refine ⟨bound T Subset.rfl S (Less.refl _),fun x hx => ?_⟩
    have nn := mul_nonneg (mul_nonneg (price_nn (A ∩ (U ∪ T)) x) (zero_le_one.trans Lge))
      (mul_nonneg (mul_nonneg hB (pow_nonneg rhonn (m-T.card))) (show 0 ≤ Z t 38 S from mass_nn _))
    by_cases hu : x ∈ U
    · refine ⟨fun _ => False,⟨?_,?_⟩,funded_empty _ _ _ _ nn⟩
      · intro c _ hc he _
        obtain ⟨i,hi,hc',_⟩ := hc.1
        exact ho i hi x hx (mem_union_left _ hu) ((hc' x hu).symm.trans he)
      · intro he
        exact (he (mem_inter.mpr ⟨hx,mem_union_left _ hu⟩)).elim
    let R := suppress t S x (opposition b x)
    have eR : Less R S := sup_le _ _ _ _
    have hz : Z t 38 R ≤ L * Z t 38 S := price_opp b ((ih S hf hn).price x (cheap x hx))
    refine ⟨_,erase_move hx hu ho (hF (align_opp _ _ _ _)) f,?_⟩
    have hfit : Fits t R := eR.fits hf
    have hsm := lt_of_le_of_lt (card_le_card eR.keys) hn
    have hsub := erase_subset x T
    have ho' : ∀ i ∈ J, Opposes b (t.word i) (A.erase x) (U ∪ T.erase x) :=
      fun i hi y hy hr => ho i hi y (mem_erase.mp hy).2 (union_subset_union_right hsub hr)
    have e : (A ∩ (U ∪ T)).erase x = A.erase x ∩ (U ∪ T.erase x) := by
      ext y
      by_cases h : y = x <;> simp [h]
    rw [e]
    refine (rec (fun D hj _ he => bound D (hj.trans hsub) _ (he.trans eR))
      ((card_le_card hsub).trans hm) hfit hsm
      (fun y hy => (cheap y (mem_erase.mp hy).2).down eR) ho').mono ?_
    refine (mul_le_mul_of_nonneg_left hz (mul_nonneg hB (pow_nonneg rhonn _))).trans ?_
    by_cases h : x ∈ T
    · have eq : m - (T.erase x).card = m - T.card + 1 := by
        rw [card_erase_of_mem h]
        have := card_pos.mpr ⟨x,h⟩
        omega
      simp only [price,ite_eq_left (mem_inter.mpr ⟨hx,mem_union_right U h⟩),eq,pow_succ]
      exact le_of_eq (by ring)
    · simp only [price,show x ∉ A ∩ (U ∪ T) by simp [hu,h],ite_false,erase_eq_of_notMem h]
      exact le_of_eq (by ring)

lemma watch_charge (ih : Prior t n) (M : Meter V)
    (F : System V I → System V I) (hF : Compatible t F)
    (f : ℕ → Prop) (m : ℕ) (hB : 0 ≤ B)
    (bound : ∀ D ⊆ T, ∀ R, Less R S →
      mass (watch t J U D f (F R)) ≤ B * rho^(m-D.card) * Z t 38 R)
    (hm : T.card ≤ m) (hf : Fits t S) (hn : S.keys.card < n)
    (cheap : ∀ x ∈ M.A, Cheap t S x)
    (ho : ∀ i ∈ J, Opposes M.b (t.word i) M.A (U ∪ T)) :
    tally M.f (watch t J U T f (F S)) ≤ M.c * (B * Z t 38 S) :=
  (M.bound inter_subset_left (funded_watch ih F hF f m hB bound hm hf hn cheap ho 15)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hB (pow_le_one₀ rhonn rho_one)) (mass_nn _)) M.cn)

end
end RegularMajority.Paired

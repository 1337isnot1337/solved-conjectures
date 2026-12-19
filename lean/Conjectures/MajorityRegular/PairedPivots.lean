module

public import Conjectures.MajorityRegular.PairedFlux

/-!
# Bounds for a single pivot and two pivots at a common center
-/

@[expose] public section

namespace RegularMajority.Paired
open Finset
noncomputable section
open scoped Classical

variable {V I : Type*} [Fintype V] {t : Tests V I} {S : System V I}
  {v : V} {i : I} {n : ℕ} {T : Finset V}

omit [Fintype V] in
lemma pivot_sites (ht : Setup t) (hT : T ⊆ t.trials i)
    (hu : v ∈ t.trials i) (hv : v ∉ T) :
    Disjoint ({t.center i,v} : Finset V) T ∧ ({t.center i,v} : Finset V).card = 2 := by
  have ne : t.center i ≠ v := fun h => ht.loopless i (h.symm ▸ hu)
  refine ⟨?_,by simp [ne]⟩
  rw [disjoint_left]
  intro x hx h
  rcases mem_insert.mp hx with he|he
  · exact ht.loopless i (he ▸ hT h)
  exact hv ((mem_singleton.mp he) ▸ h)

omit [Fintype V] in
lemma align_free (t : Tests V I) (b : Draw V) (v : V) (S : System V I) :
    Aligned t b {v} (clear t S v) (clear t S v) := by
  refine ⟨Subset.rfl,fun _ => Subset.rfl,?_⟩
  intro i hi x hx he
  obtain rfl := mem_singleton.mp hx
  exact (he.elim (erase_center hi) (erase_trial t S x i)).elim

theorem single_pivot (ht : Setup t) (ih : Prior t n)
    (hf : Fits t S) (hn : S.keys.card ≤ n) (hi : i ∉ S.keys)
    (hT : T ⊆ t.trials i) (hu : v ∈ t.trials i) (hv : v ∉ T) :
    mass (fun c => pivot t 38 i T v c ∧ accepts t 38 S c) ≤ weight T.card * Z t 38 S ∧
    mass (strongEvent t S i T v) ≤ boost * weight T.card * Z t 38 S := by
  have z : 0 ≤ Z t 38 S := mass_nn _
  by_cases hm : 38 ≤ T.card
  · have hc : T.card ≤ 76 := by
      have bound := (card_le_card (insert_subset hu hT)).trans (ht.width i)
      rw [card_insert_of_notMem hv] at bound
      omega
    obtain ⟨hdis,hcard⟩ := pivot_sites ht hT hu hv
    let b := t.word i
    let F := suppress t S (t.center i) (opposition b (t.center i))
    have ha : Aligned t b {t.center i} S F := align_opp _ _ _ _
    have he : Less F S := aligned_less ha
    have cost : Z t 38 F ≤ L0 * Z t 38 S :=
      cost_two0 ht ih hf hn _ (opp_size _ _).le
    have good (x) (hx : x ∈ t.trials i) : Cheap t F x := by
      apply cheap_of_absent ht (he.fits hf) (ht.subset i hx)
      intro j hj h
      have p := sup_key.mp hj
      have e : j ≠ i := by rintro rfl; exact hi p.1
      exact p.2 ⟨h,mem_erase.mpr ⟨ht.distinct j i h e _,mem_univ _⟩⟩
    have hvp := site_prices ht ih (he.fits hf) ((card_le_card he.keys).trans hn) (good v hu)
    constructor
    · have h := align_opp t b v F
      have w := (aligned_less h).trans he
      have hh := combine ha h
      rw [singleton_union] at hh
      have hcst := (price_opp b hvp).trans (mul_le_mul_of_nonneg_left cost (zero_le_one.trans Lge))
      rw [← mul_assoc] at hcst
      simpa only [pivot,and_assoc] using aligned_row ht ih (w.fits hf)
        ((card_le_card w.keys).trans hn) hT hm hc hh
        (fun x hx => (good x (hT hx)).down (aligned_less h)) z hcst hdis hcard
    · have e := clear_le t F v
      have w := e.trans he
      have hh := combine (clear_align v ha) (align_free t b v F)
      rw [singleton_union] at hh
      have hcst : Z t 38 (clear t F v) ≤ L * L0 * (boost * Z t 38 S) := by
        refine (price_free hvp).trans ?_
        have k : 0 ≤ K := by norm_num [K]
        refine (mul_le_mul_of_nonneg_left cost k).trans_eq ?_
        rw [← bprice]
        ring
      have h := aligned_row ht ih (w.fits hf) ((card_le_card w.keys).trans hn) hT hm hc hh
        (fun x hx => (good x (hT hx)).down e) (mul_nonneg bnn z) hcst hdis hcard
      unfold strongEvent
      simpa only [pivot,and_assoc,mul_left_comm (weight T.card) boost,
        mul_assoc] using h
  have zero (R : System V I) :
      mass (fun c => pivot t 38 i T v c ∧ accepts t 38 R c) = 0 := by
    apply sum_eq_zero
    intro c _
    have he : ¬pivot t 38 i T v c := fun h => hm (h.1 ▸ card_filter_le _ _)
    simp [he,mark]
  unfold strongEvent
  rw [zero,zero]
  exact ⟨mul_nonneg (wnn _) z,mul_nonneg (mul_nonneg bnn (wnn _)) z⟩

end
end RegularMajority.Paired

namespace RegularMajority.Paired
open Finset
noncomputable section
open scoped Classical

/-- The only numerical input from the three-dimensional table. -/
def Certificate : Prop :=
  Counts.tsum (fun i => Counts.slice (62+i)) 15 * 10^6 ≤ 4 * Counts.two * Counts.vol * Counts.den

variable {V I : Type*} [Fintype V] {t : Tests V I} {S R : System V I}
  {v u : V} {i j : I} {n : ℕ} {U T : Finset V}

omit [Fintype V] in
lemma hit_eq {c d : Draw V} (h : outside U c d) (hd : Disjoint U T) (b : Draw V) :
    hits T b c = hits T b d := by
  unfold hits
  congr 1
  apply filter_congr
  intro x hx
  rw [h x fun he => disjoint_left.mp hd he hx]

omit [Fintype V] in
lemma clear_ignores (t : Tests V I) (S : System V I) (u v : V) :
    ignores {u,v} (accepts t 38 (clear t (clear t S u) v)) := by
  intro c d h
  let R := clear t (clear t S u) v
  have e := clear_le t (clear t S u) v
  refine forall_congr' fun i => forall_congr' fun hi => not_congr ?_
  have hu : t.center i ≠ u := erase_center (e.keys hi)
  have hv : t.center i ≠ v := erase_center hi
  have hd : Disjoint ({u,v} : Finset V) (R.active i) := by
    rw [disjoint_left]
    intro x hx hy
    rcases mem_insert.mp hx with he|he
    · subst x; exact erase_trial t S u i (e.active i hy)
    obtain rfl := mem_singleton.mp he
    exact erase_trial _ _ _ _ hy
  unfold violation reaches
  rw [h (t.center i) (by simp [hu,hv]),hit_eq h hd]

lemma fixed_pair (ht : Setup t) (hT : T ⊆ t.trials i) (hu : v ∈ t.trials i)
    (hv : v ∉ T) (e : t.center i = u) (S : System V I) :
    9 * mass (fun c => pivot t 38 i T v c ∧ accepts t 38 (clear t (clear t S u) v) c) =
      Counts.exactAt T (t.word i) t (clear t (clear t S u) v) := by
  subst u
  obtain ⟨hd,hc⟩ := pivot_sites ht hT hu hv
  have hp : ignores {t.center i,v} (fun c => hits T (t.word i) c = 38 ∧
      accepts t 38 (clear t (clear t S (t.center i)) v) c) := by
    intro c d h
    exact and_congr (by rw [hit_eq h hd]) (clear_ignores t S _ _ c d h)
  simpa only [pivot,Counts.exactAt,hc,show (3:ℝ)^2 = 9 by norm_num,
    and_assoc,and_left_comm,and_comm] using mass_fixed hp (t.word i)

theorem joint_pivot (ht : Setup t) (cert : Certificate) (ih : Prior t n)
    (hf : Fits t S) (hn : S.keys.card ≤ n) (ne : i ≠ j) (ce : t.center i = t.center j)
    (ha : T ⊆ t.trials i) (hb : T ⊆ t.trials j) (hu : v ∈ t.trials i)
    (hw : v ∈ t.trials j) (hv : v ∉ T) (hm : T.card = 76) :
    mass (joint t S i j T v) ≤ 2 * Y * Z t 38 S := by
  let F := clear t S (t.center i)
  let R := clear t F v
  have e : Less F S := clear_le _ _ _
  have f : Less R F := clear_le _ _ _
  have w := f.trans e
  have good (x) (hx : x ∈ t.trials i) : Cheap t F x :=
    cheap_of_absent ht (e.fits hf) (ht.subset i hx) (fun _ h => erase_center h)
  have kp := price_free (site_prices ht ih (e.fits hf)
    ((card_le_card e.keys).trans hn) (good v hu))
  have cst : Z t 38 R ≤ K * K0 * Z t 38 S := by
    rw [mul_assoc]
    exact kp.trans (mul_le_mul_of_nonneg_left (free0 ht ih hf hn _) (by norm_num [K]))
  obtain ⟨b,eq1,eq2⟩ := Counts.frame_exists ht.toSeparated ha hb (ht.distinct i j ce ne)
  have ex := Counts.exact_two b cert (w.fits hf)
    (fun _ g x hx => site_prices ht ih ((g.trans w).fits hf)
      ((card_le_card (g.trans w).keys).trans hn) ((good x (ha hx)).down (g.trans f))) hm
  rw [eq1,eq2] at ex
  let event := fun (k : I) c => pivot t 38 k T v c ∧ accepts t 38 R c
  have cover : mass (joint t S i j T v) ≤ mass (event i) + mass (event j) := by
    apply mass_cover
    intro c h
    have live : accepts t 38 R c := (clear_mono e).live h.2
    exact h.1.imp (fun a => ⟨a,live⟩) (fun a => ⟨a,live⟩)
  have p : (0 : ℝ) < Counts.vol := by unfold Counts.vol; positivity
  refine cover.trans ?_
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < Counts.vol * 9 by positivity)
  rw [mul_assoc _ 9, mul_add 9]
  change (Counts.vol : ℝ) * (9 * mass (fun c => pivot t 38 i T v c ∧ accepts t 38 R c) +
    9 * mass (fun c => pivot t 38 j T v c ∧ accepts t 38 R c)) ≤ _
  unfold R F
  rw [fixed_pair ht ha hu hv rfl S,fixed_pair ht hb hw hv ce.symm S]
  refine ex.trans ((mul_le_mul_of_nonneg_left cst (by positivity)).trans ?_)
  rw [← mul_assoc]
  have last := mul_le_mul_of_nonneg_right pair_price (show 0 ≤ Z t 38 S from mass_nn _)
  linarith only [last]

end
end RegularMajority.Paired

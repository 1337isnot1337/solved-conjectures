import Conjectures.HouWangEvenLinearStars.Count
import Conjectures.HouWangEvenLinearStars.Config
import Conjectures.HouWangSharedNeighbors.Balance

/-!
# From near equality to the construction

Let `𝒜` be a family off `W` without a linear `(2l + 2)`-star for which the graphs `linkG v` coincide
with one graph `H` for all but boundedly many `v`. We bound the members of `𝒜` by their traces on the
support of `H`. If `𝒜` is as large as the construction, the support has `4l + 3` points and carries
the core structure, all traces are permitted, and `𝒜` is the construction.
-/

open Finset

namespace HouWangEvenLinearStars

open scoped Classical
open HouWangSharedNeighbors

set_option linter.unusedSectionVars false

noncomputable section

/-- The number of edges of the core graph. -/
def ee (l : ℕ) : ℕ := (2 * l + 1) * (2 * l + 1) + l

/-- The size of the construction is at least its two leading terms. -/
lemma coreSize_ge {r l N : ℕ} (hr : 4 ≤ r) (hl : 1 ≤ l) (hN : 4 * l + 3 ≤ N) :
    ee l * (N - (4 * l + 3)).choose (r - 2) + bb l * (N - (4 * l + 3)).choose (r - 3) ≤
      coreSize r (2 * l + 2) N := by
  obtain ⟨C, -⟩ := Cfg.exists_of_embedding hl (Fin.castLEEmb hN)
  have h1 := C.off_card (r := r) (disjoint_empty_left _)
  rw [C.off_card_core (disjoint_empty_left _), card_empty, Nat.sub_zero] at h1
  rw [h1]; exact C.off_ge hr hl

/-- The situation at the end of the proof of the upper bound. -/
structure Near (r l q L B n : ℕ) (𝒜 : Family n) (W X : Finset (Fin n)) (H : SimpleGraph (Fin n)) :
    Prop where
  hr : 4 ≤ r
  hl : 1 ≤ l
  hL : (2 * l + 4) * (r + 3) ≤ L
  unif : ∀ E ∈ 𝒜, E.card = r
  off : ∀ E ∈ 𝒜, Disjoint E W
  cardW : W.card = q
  star : ¬ HasLinStar 𝒜 (2 * l + 2)
  edges : (prs H).card = (2 * l + 1) * (2 * l + 1) + l
  rich : ∀ x y, H.Adj x y → (richG 𝒜 L).Adj x y
  cardX : X.card ≤ B
  link : ∀ v ∉ X, linkG 𝒜 L v = H
  large : B + 4 * l + 5 ≤ n

/-- The support of a graph. -/
def supp {n : ℕ} (H : SimpleGraph (Fin n)) : Finset (Fin n) := univ.filter fun v => ∃ w, H.Adj v w

namespace Near

variable {r l q L B n : ℕ} {𝒜 : Family n} {W X : Finset (Fin n)} {H : SimpleGraph (Fin n)}
  (N : Near r l q L B n 𝒜 W X H)
include N

lemma hL' : (2 * l + 1 + 1) * (r + 3) ≤ L := (Nat.mul_le_mul_right _ (by omega)).trans N.hL

lemma deg (v : Fin n) : (nb H v).card ≤ 2 * l + 1 :=
  (card_le_card fun _ hx => mem_nb.mpr (N.rich _ _ (mem_nb.mp hx))).trans
    (rich_deg N.unif N.star N.hL v)

lemma mat : ¬ HasMatching H (2 * l + 2) := by
  obtain ⟨v, hv⟩ : ∃ v, v ∉ X := by
    by_contra hcon; push Not at hcon
    have := card_le_card (show univ ⊆ X from fun v _ => hcon v)
    rw [card_univ, Fintype.card_fin] at this
    have := N.cardX; have := N.large; omega
  rw [← N.link v hv]
  exact no_split N.unif N.star N.hL v (by omega)

lemma supp_card : (supp H).card ≤ 2 * ee l := by
  have h1 : (supp H).card ≤ ∑ v, (nb H v).card := by
    rw [card_eq_sum_ones]
    refine (sum_le_sum fun v hv => ?_).trans (sum_le_sum_of_subset (subset_univ _))
    obtain ⟨w, hw⟩ := (mem_filter.mp hv).2
    exact card_pos.mpr ⟨w, mem_nb.mpr hw⟩
  rw [handshake, N.edges] at h1; exact h1

lemma supp_off : Disjoint W (supp H) := by
  rw [disjoint_right]; intro x hx hxW
  obtain ⟨w, hw⟩ := (mem_filter.mp hx).2
  obtain ⟨E, hE, h, -⟩ := (N.rich _ _ hw).2 ∅ (by simp)
  exact disjoint_left.mp (N.off E hE) (h (by simp)) hxW

/-- A vertex of full degree without neighbours in a member gives a star. -/
lemma nbr {E : Finset (Fin n)} (hE : E ∈ 𝒜) {c : Fin n} (hc : c ∈ E)
    (hd : (nb H c).card = 2 * l + 1) : ∃ y ∈ E, H.Adj c y := by
  by_contra hcon; push Not at hcon
  refine N.star (star_split_cons N.unif (v := c) (nb H c) (fun x hx => ?_) (j := 0)
    (f := Fin.elim0) (g := Fin.elim0) (fun i => i.elim0) (fun i => i.elim0) (by omega) N.hL' hE hc
    (fun x hx h => hcon x h (mem_nb.mp hx)) fun i => i.elim0)
  have := N.rich _ _ (mem_nb.mp hx)
  exact ⟨this.1.symm, this.2⟩

/-- Edges of `H` that miss a member `E`, and a point of `E` off `X`, give a star. -/
lemma no_matching {E : Finset (Fin n)} (hE : E ∈ 𝒜) {y : Fin n} (hy : y ∈ E) {j : ℕ}
    (hj : 2 * l + 1 ≤ j) {f g : Fin j → Fin n} (h3 : ∀ i, Rich 𝒜 L {y, f i, g i})
    (hd : ∀ i i', i ≠ i' → Disjoint ({f i, g i} : Finset (Fin n)) {f i', g i'})
    (hfE : ∀ i, f i ∉ E ∧ g i ∉ E) : False :=
  N.star (star_split_cons N.unif (v := y) ∅ (by simp) (fun i => ⟨by simp, by simp, h3 i⟩) hd
    (by simpa) N.hL' hE hy (by simp) hfE)

/-- Members with a small trace that is not an edge lie in a bounded set. -/
lemma small {E : Finset (Fin n)} (hE : E ∈ 𝒜) (hQ : (E ∩ supp H).card ≤ 2)
    (hQ' : E ∩ supp H ∉ prs H) : E ⊆ supp H ∪ X := by
  intro y hy
  by_contra hyR
  rw [mem_union, not_or] at hyR
  have hr := N.hr
  obtain ⟨Z, hZ1, hZ2, hZ⟩ := exists_subsuperset_card_eq (inter_subset_left : E ∩ supp H ⊆ E) hQ
    (by rw [N.unif E hE]; omega)
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hZ
  have hEa : a ∈ E := hZ2 (by simp)
  have hEb : b ∈ E := hZ2 (by simp)
  have hnab : ¬ H.Adj a b := fun h => by
    refine hQ' ?_
    have : E ∩ supp H = {a, b} := Subset.antisymm hZ1 fun x hx => mem_inter.mpr ⟨hZ2 hx, by
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      exacts [mem_filter.mpr ⟨mem_univ _, _, h⟩, mem_filter.mpr ⟨mem_univ _, _, h.symm⟩]⟩
    rw [this]; exact pair_mem_prs.mpr h
  have hdg : ∀ c ∈ ({a, b} : Finset (Fin n)), (nb H c).card ≤ 2 * l := by
    intro c hc
    by_contra h
    obtain ⟨w, hw, hcw⟩ := N.nbr hE (hZ2 hc) (by have := N.deg c; omega)
    have h1 := hZ1 (mem_inter.mpr ⟨hw, mem_filter.mpr ⟨mem_univ _, _, hcw.symm⟩⟩)
    simp only [mem_insert, mem_singleton] at hc h1
    rcases hc with rfl | rfl <;> rcases h1 with rfl | rfl
    exacts [hcw.ne rfl, hnab hcw, hnab hcw.symm, hcw.ne rfl]
  let H' : SimpleGraph (Fin n) :=
    { Adj := fun x w => H.Adj x w ∨ (x = a ∧ w = b) ∨ (x = b ∧ w = a)
      symm := ⟨fun x w h => by
        rcases h with h | h | h
        exacts [Or.inl h.symm, Or.inr (Or.inr ⟨h.2, h.1⟩), Or.inr (Or.inl ⟨h.2, h.1⟩)]⟩
      loopless := ⟨fun x h => by
        rcases h with h | ⟨h, h'⟩ | ⟨h, h'⟩
        exacts [h.ne rfl, hab (h.symm.trans h'), hab (h'.symm.trans h)]⟩ }
  have hdeg' : ∀ v, (nb H' v).card ≤ 2 * l + 1 := by
    intro v
    by_cases hv : v ∈ ({a, b} : Finset (Fin n))
    · have hsub : ∃ w, nb H' v ⊆ insert w (nb H v) := by
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl
        · refine ⟨b, fun x hx => mem_insert.mpr ?_⟩
          rcases mem_nb.mp hx with h | h | h
          exacts [Or.inr (mem_nb.mpr h), Or.inl h.2, absurd h.1 hab]
        · refine ⟨a, fun x hx => mem_insert.mpr ?_⟩
          rcases mem_nb.mp hx with h | h | h
          exacts [Or.inr (mem_nb.mpr h), absurd h.1.symm hab, Or.inl h.2]
      obtain ⟨w, hw⟩ := hsub
      have h1 := (card_le_card hw).trans (card_insert_le _ _)
      have h2 := hdg v hv
      omega
    · refine (card_le_card fun x hx => mem_nb.mpr ?_).trans (N.deg v)
      simp only [mem_insert, mem_singleton, not_or] at hv
      rcases mem_nb.mp hx with h | h | h
      exacts [h, absurd h.1 hv.1, absurd h.1 hv.2]
  have he : (prs H).card + 1 ≤ (prs H').card := by
    rw [← card_insert_of_notMem (s := prs H) (a := {a, b}) fun h => hnab (pair_mem_prs.mp h)]
    refine card_le_card (insert_subset (pair_mem_prs.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))) ?_)
    exact prs_mono fun _ _ h => Or.inl h
  have hM : HasMatching H' (2 * l + 1 + 1) := by
    by_contra hM
    have h1 := edge_le (l := l) hdeg' le_rfl hM (by
      rw [Fintype.card_fin]; have := N.large; omega)
    rw [N.edges] at he
    split_ifs at h1 <;> omega
  obtain ⟨f, g, hfg, hd⟩ := hM
  have h3 : ∀ x w, H.Adj x w → Rich 𝒜 L {y, x, w} := fun x w h => by
    rw [← N.link y hyR.2] at h; exact h.2.2.2.2.2
  by_cases hex : ∃ i₀, ¬ H.Adj (f i₀) (g i₀)
  · obtain ⟨i₀, hi₀⟩ := hex
    have hi : ({f i₀, g i₀} : Finset (Fin n)) = {a, b} := by
      rcases hfg i₀ with h | h | h
      exacts [absurd h hi₀, by rw [h.1, h.2], by rw [h.1, h.2, pair_comm]]
    have hne : ∀ i, i₀.succAbove i ≠ i₀ := fun i => Fin.succAbove_ne i₀ i
    have hdis : ∀ i, Disjoint ({f (i₀.succAbove i), g (i₀.succAbove i)} : Finset (Fin n)) {a, b} :=
      fun i => hi ▸ hd _ _ (hne i)
    have hH : ∀ i, H.Adj (f (i₀.succAbove i)) (g (i₀.succAbove i)) := fun i => by
      rcases hfg (i₀.succAbove i) with h | h | h
      · exact h
      · exact absurd (hdis i) (by rw [h.1]; simp)
      · exact absurd (hdis i) (by rw [h.1]; simp)
    refine N.no_matching hE hy le_rfl (fun i => h3 _ _ (hH i))
      (fun i i' h => hd _ _ fun e => h (Fin.succAbove_right_injective e)) fun i => ?_
    have key : ∀ x, x ∈ supp H → x ∈ ({f (i₀.succAbove i), g (i₀.succAbove i)} : Finset (Fin n)) →
        x ∉ E := fun x hx h h' => disjoint_left.mp (hdis i) h (hZ1 (mem_inter.mpr ⟨h', hx⟩))
    exact ⟨key _ (mem_filter.mpr ⟨mem_univ _, _, hH i⟩) (by simp),
      key _ (mem_filter.mpr ⟨mem_univ _, _, (hH i).symm⟩) (by simp)⟩
  · push Not at hex
    exact N.mat ⟨f, g, hex, hd⟩

/-- The rich triples in the support. -/
def _root_.HouWangEvenLinearStars.trip (𝒜 : Family n) (L : ℕ) (H : SimpleGraph (Fin n)) : Family n :=
  ((supp H).powersetCard 3).filter (Rich 𝒜 L)

lemma sys : Sys H (supp H) (trip 𝒜 L H) l where
  pos := N.hl
  deg := N.deg
  mat := N.mat
  edges := N.edges
  sup v := by simp [supp]
  triples P hP := (mem_powersetCard.mp (mem_filter.mp hP).1).symm
  link c hc := by
    rintro ⟨f, g, h1, h2⟩
    refine N.star (star_split N.unif (v := c) (nb H c) (fun x hx => ?_) (fun i => ?_) h2
      (by have := N.deg c; omega) N.hL')
    · have := N.rich _ _ (mem_nb.mp hx)
      exact ⟨this.1.symm, this.2⟩
    · obtain ⟨-, -, -, h3, h4, h5⟩ := h1 i
      exact ⟨fun h => h3 (mem_nb.mp h), fun h => h4 (mem_nb.mp h), (mem_filter.mp h5).2⟩
  room := by rw [Fintype.card_fin]; have := N.large; omega

/-- The constant of the count by traces. -/
def _root_.HouWangEvenLinearStars.KK (l L B : ℕ) : ℕ :=
  2 ^ (2 * ee l) * L + 2 ^ (2 * ee l) + 2 ^ (2 * ee l + B)

/-- **Count by traces.** -/
lemma count : 𝒜.card ≤ ee l * (n - q - (supp H).card).choose (r - 2) +
    (trip 𝒜 L H).card * (n - q - (supp H).card).choose (r - 3) + KK l L B * n ^ (r - 4) := by
  have hr := N.hr
  set R := supp H with hR
  set tr : Finset (Fin n) → Family n := fun Q =>
    (univ.powersetCard r).filter fun Y => Y ∩ (W ∪ R) = Q with htr
  have hcov : 𝒜 ⊆ ((prs H).biUnion tr ∪ (trip 𝒜 L H).biUnion tr) ∪
      ((((R.powersetCard 3).filter fun P => ¬ Rich 𝒜 L P).biUnion fun P => 𝒜.filter (P ⊆ ·)) ∪
        ((R.powersetCard 4).biUnion fun P => (univ.powersetCard r).filter fun Y => Y ∩ P = P) ∪
          (R ∪ X).powerset) := by
    intro E hE
    have hEr : E ∈ (univ : Finset (Fin n)).powersetCard r :=
      mem_powersetCard.mpr ⟨subset_univ _, N.unif E hE⟩
    have hEW : E ∩ (W ∪ R) = E ∩ R := by
      rw [inter_union_distrib_left, disjoint_iff_inter_eq_empty.mp (N.off E hE), empty_union]
    by_cases h4 : 4 ≤ (E ∩ R).card
    · obtain ⟨P, hP, hP4⟩ := exists_subset_card_eq h4
      refine mem_union_right _ (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨P,
        mem_powersetCard.mpr ⟨hP.trans inter_subset_right, hP4⟩, mem_filter.mpr ⟨hEr, ?_⟩⟩)))
      exact inter_eq_right.mpr (hP.trans inter_subset_left)
    by_cases h3 : (E ∩ R).card = 3
    · have hP : E ∩ R ∈ R.powersetCard 3 := mem_powersetCard.mpr ⟨inter_subset_right, h3⟩
      by_cases h : Rich 𝒜 L (E ∩ R)
      · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨E ∩ R, mem_filter.mpr ⟨hP, h⟩,
          mem_filter.mpr ⟨hEr, hEW⟩⟩))
      · exact mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨E ∩ R,
          mem_filter.mpr ⟨hP, h⟩, mem_filter.mpr ⟨hE, inter_subset_left⟩⟩)))
    by_cases h : E ∩ R ∈ prs H
    · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨E ∩ R, h,
        mem_filter.mpr ⟨hEr, hEW⟩⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_powerset.mpr (N.small hE (by rw [← hR]; omega) h)))
  have hWR : (W ∪ R).card = q + R.card := by rw [card_union_of_disjoint N.supp_off, N.cardW]
  have ctr : ∀ Q ⊆ R, Q.card ≤ r → (tr Q).card = (n - q - R.card).choose (r - Q.card) := by
    intro Q hQ hQr
    rw [htr, card_trace _ _ (hQ.trans subset_union_right) hQr, Fintype.card_fin, hWR, Nat.sub_sub]
  have c1 : ((prs H).biUnion tr).card ≤ ee l * (n - q - R.card).choose (r - 2) := by
    rw [ee, ← N.edges]
    refine card_biUnion_le_card_mul _ _ _ fun Q hQ => ?_
    have h2 := prs_card_two hQ
    obtain ⟨x, y, h, rfl⟩ := mem_prs.mp hQ
    rw [ctr _ (insert_subset (mem_filter.mpr ⟨mem_univ _, _, h⟩) (singleton_subset_iff.mpr
      (mem_filter.mpr ⟨mem_univ _, _, h.symm⟩))) (by omega), h2]
  have c2 : ((trip 𝒜 L H).biUnion tr).card ≤
      (trip 𝒜 L H).card * (n - q - R.card).choose (r - 3) := by
    refine card_biUnion_le_card_mul _ _ _ fun Q hQ => ?_
    obtain ⟨h1, h2⟩ := mem_powersetCard.mp (mem_filter.mp hQ).1
    rw [ctr Q h1 (by omega), h2]
  have hpow : ∀ i, (R.powersetCard i).card ≤ 2 ^ (2 * ee l) := fun i => by
    refine (card_le_card (fun P hP => mem_powerset.mpr (mem_powersetCard.mp hP).1 :
      R.powersetCard i ⊆ R.powerset)).trans ?_
    rw [card_powerset]; exact Nat.pow_le_pow_right (by omega) N.supp_card
  have c3 : (((R.powersetCard 3).filter fun P => ¬ Rich 𝒜 L P).biUnion
      fun P => 𝒜.filter (P ⊆ ·)).card ≤ 2 ^ (2 * ee l) * (L * n ^ (r - 4)) := by
    refine (card_biUnion_le_card_mul _ _ (L * n ^ (r - 4)) fun Q hQ => ?_).trans
      (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (hpow 3)))
    obtain ⟨h1, h2⟩ := mem_filter.mp hQ
    have h3 := card_filter_poor N.unif h2
    rw [(mem_powersetCard.mp h1).2, Fintype.card_fin, Nat.sub_sub] at h3
    exact h3
  have c4 : ((R.powersetCard 4).biUnion fun P => (univ.powersetCard r).filter
      fun Y : Finset (Fin n) => Y ∩ P = P).card ≤ 2 ^ (2 * ee l) * n ^ (r - 4) := by
    refine (card_biUnion_le_card_mul _ _ (n ^ (r - 4)) fun Q hQ => ?_).trans
      (Nat.mul_le_mul_right _ (hpow 4))
    have h1 := (mem_powersetCard.mp hQ).2
    rw [card_trace Q Q subset_rfl (by omega), h1, Fintype.card_fin]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
  have c5 : (R ∪ X).powerset.card ≤ 2 ^ (2 * ee l + B) * n ^ (r - 4) := by
    rw [card_powerset]
    refine (Nat.pow_le_pow_right (by omega) ((card_union_le _ _).trans
      (Nat.add_le_add N.supp_card N.cardX))).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos ?_))
    have := N.large; omega
  have h1 := card_le_card hcov
  have h2 := fun (a b : Family n) => card_union_le a b
  refine h1.trans ((h2 _ _).trans ((Nat.add_le_add ((h2 _ _).trans (Nat.add_le_add c1 c2))
    ((h2 _ _).trans (Nat.add_le_add ((h2 _ _).trans (Nat.add_le_add c3 c4)) c5))).trans (le_of_eq ?_)))
  unfold KK; ring

end Near

/-- Pascal's rule, iterated. -/
lemma choose_add_ge (m i s : ℕ) : m.choose (s + 1) + i * m.choose s ≤ (m + i).choose (s + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← Nat.add_assoc, Nat.choose_succ_succ', add_mul, one_mul]
    have := Nat.choose_le_choose s (show m ≤ m + i by omega)
    omega

/-- **The core structure.** A family off `W` near equality and as large as the construction has a
core configuration. -/
theorem exists_cfg (r l q L B : ℕ) (hr : 4 ≤ r) (hl : 1 ≤ l) : ∃ n₀, ∀ n ≥ n₀,
    ∀ (𝒜 : Family n) (W X : Finset (Fin n)) (H : SimpleGraph (Fin n)), Near r l q L B n 𝒜 W X H →
      coreSize r (2 * l + 2) (n - q) ≤ 𝒜.card →
      ∃ C : Cfg n l, C.G = H ∧ C.S = supp H ∧ ∀ u ∈ C.P₀, Rich 𝒜 L {C.z, C.c, u} := by
  obtain ⟨n₀, hn₀⟩ := pow_lt_choose (KK l L B) (r - 4) (q + 2 * ee l)
  refine ⟨n₀ + q + 2 * ee l + 4 * l + 3, fun n hn 𝒜 W X H N hv => ?_⟩
  have hsm := hn₀ n (by omega)
  rw [show r - 4 + 1 = r - 3 by omega] at hsm
  have hcore := coreSize_ge (r := r) hr hl (show 4 * l + 3 ≤ n - q by omega)
  have hcount := N.count
  have hs := N.supp_card
  have Y := N.sys
  set s := (supp H).card with hsd
  set t := (trip 𝒜 L H).card with ht
  have hsm' : KK l L B * n ^ (r - 4) < (n - q - s).choose (r - 3) :=
    hsm.trans_le (Nat.choose_le_choose _ (by omega))
  rcases lt_trichotomy s (4 * l + 3) with h | h | h
  · -- too few points
    exfalso
    have h1 := handshake H
    rw [N.edges, ← sum_subset (subset_univ (supp H)) fun v _ hv => by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      exact fun w hw => hv (mem_filter.mpr ⟨mem_univ _, w, mem_nb.mp hw⟩)] at h1
    have h2 := sum_le_card_nsmul (supp H) _ _ fun v _ => N.deg v
    rw [h1, smul_eq_mul, ← hsd] at h2
    have h3 : s * (2 * l + 1) ≤ (4 * l + 2) * (2 * l + 1) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  · obtain ⟨h1, h2⟩ := Y.small h
    rw [← ht] at h1 h2
    have h3 : t = bb l := by
      refine le_antisymm h1 ?_
      by_contra hcon; push Not at hcon
      have h4 := Nat.mul_le_mul_right ((n - q - s).choose (r - 3)) (show t + 1 ≤ bb l from hcon)
      rw [add_mul, one_mul] at h4
      rw [← h] at hcore
      omega
    obtain ⟨z, P₁, P₀, Q₁, Q₀, c, D, hc, hT⟩ := h2 h3
    exact ⟨⟨H, supp H, z, c, P₁, P₀, Q₁, Q₀, D, hc⟩, rfl, rfl, fun u hu => (mem_filter.mp (hT u hu)).2⟩
  · exfalso
    obtain ⟨i, hi⟩ : ∃ i, s = 4 * l + 4 + i := ⟨s - (4 * l + 4), by omega⟩
    have h1 := Y.spread hi
    rw [← ht] at h1
    set a := n - q - s with ha
    have h2 : n - q - (4 * l + 3) = a + (i + 1) := by omega
    rw [h2] at hcore
    have h3 := choose_add_ge a (i + 1) (r - 3)
    rw [show r - 3 + 1 = r - 2 by omega] at h3
    have h4 := Nat.mul_le_mul_left (ee l) h3
    have h5 := Nat.mul_le_mul_left (bb l) (Nat.choose_le_choose (r - 3) (show a ≤ a + (i + 1) by omega))
    have h6 := Nat.mul_le_mul_right (a.choose (r - 3)) (show t + 1 ≤ bb l + ee l * (i + 1) from h1)
    have e1 : (t + 1) * a.choose (r - 3) = t * a.choose (r - 3) + a.choose (r - 3) := by ring
    have e2 : (bb l + ee l * (i + 1)) * a.choose (r - 3) =
        bb l * a.choose (r - 3) + ee l * ((i + 1) * a.choose (r - 3)) := by ring
    rw [mul_add] at h4
    omega

end

end HouWangEvenLinearStars

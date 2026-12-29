import Conjectures.HouWangSharedNeighbors.Defs
import Conjectures.HouWangSharedNeighbors.Triangles

/-!
# Uniqueness in the triangle bound

A `2l`-regular graph on `4l + 1` vertices with at most `l (l - 1)` triangles is a copy of the
first core graph.
-/

open Finset

namespace HouWangSharedNeighbors

open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An enumeration of a finite set by natural numbers. -/
lemma exists_enum [Nonempty V] (T : Finset V) : ∃ f : ℕ → V, (∀ i < T.card, f i ∈ T) ∧
    (∀ i < T.card, ∀ j < T.card, f i = f j → i = j) ∧ ∀ x ∈ T, ∃ i < T.card, f i = x := by
  let e := T.equivFin
  refine ⟨fun n => if h : n < T.card then (e.symm ⟨n, h⟩ : V) else Classical.arbitrary V,
    fun i hi => ?_, fun i hi j hj h => ?_, fun x hx => ⟨e ⟨x, hx⟩, (e ⟨x, hx⟩).2, ?_⟩⟩
  · simp only [hi, ↓reduceDIte]; exact (e.symm ⟨i, hi⟩).2
  · simp only [hi, hj, ↓reduceDIte] at h
    have := e.symm.injective (Subtype.ext h)
    simpa using this
  · simp

lemma core_false_iff {l i j : ℕ} : Core (2 * l + 1) false i j ↔ i ≠ j ∧
    ((i < 2 * l ∧ 2 * l ≤ j ∧ j < 4 * l ∧ ¬ (i < l ∧ j = 2 * l + i)) ∨
    (j < 2 * l ∧ 2 * l ≤ i ∧ i < 4 * l ∧ ¬ (j < l ∧ i = 2 * l + j)) ∨
    (i = 4 * l ∧ (j < l ∨ (2 * l ≤ j ∧ j < 3 * l))) ∨
    (j = 4 * l ∧ (i < l ∨ (2 * l ≤ i ∧ i < 3 * l)))) := by
  have h1 : 2 * l + 1 - 1 = 2 * l := by omega
  have h2 : 2 * l / 2 = l := by omega
  simp only [Core, h1, h2, Bool.false_eq_true, ite_false]
  omega

/-- Assembling the first core graph from its five parts. -/
lemma assemble {H : SimpleGraph V} {S : Finset V} {l : ℕ} (hS : S.card = 4 * l + 1)
    (a x b w : ℕ → V) (c : V)
    (hcov : ∀ z ∈ S, (∃ i < l, a i = z) ∨ (∃ i < l, x i = z) ∨ (∃ i < l, b i = z) ∨
      (∃ i < l, w i = z) ∨ z = c)
    (hin : (∀ i < l, a i ∈ S) ∧ (∀ i < l, x i ∈ S) ∧ (∀ i < l, b i ∈ S) ∧ (∀ i < l, w i ∈ S) ∧ c ∈ S)
    (haa : ∀ i < l, ∀ j < l, ¬ H.Adj (a i) (a j)) (hax : ∀ i < l, ∀ j < l, ¬ H.Adj (a i) (x j))
    (hxx : ∀ i < l, ∀ j < l, ¬ H.Adj (x i) (x j))
    (hab : ∀ i < l, ∀ j < l, (H.Adj (a i) (b j) ↔ i ≠ j)) (haw : ∀ i < l, ∀ j < l, H.Adj (a i) (w j))
    (hac : ∀ i < l, H.Adj (a i) c) (hxb : ∀ i < l, ∀ j < l, H.Adj (x i) (b j))
    (hxw : ∀ i < l, ∀ j < l, H.Adj (x i) (w j)) (hxc : ∀ i < l, ¬ H.Adj (x i) c)
    (hbb : ∀ i < l, ∀ j < l, ¬ H.Adj (b i) (b j)) (hbw : ∀ i < l, ∀ j < l, ¬ H.Adj (b i) (w j))
    (hbc : ∀ i < l, H.Adj (b i) c) (hww : ∀ i < l, ∀ j < l, ¬ H.Adj (w i) (w j))
    (hwc : ∀ i < l, ¬ H.Adj (w i) c) :
    ∃ u : Fin (4 * l + 1) ↪ V, univ.image u = S ∧
      ∀ i j, H.Adj (u i) (u j) ↔ Core (2 * l + 1) false i.val j.val := by
  let u : Fin (4 * l + 1) → V := fun i =>
    if i.val < l then a i.val else if i.val < 2 * l then x (i.val - l) else
      if i.val < 3 * l then b (i.val - 2 * l) else if i.val < 4 * l then w (i.val - 3 * l) else c
  have cases : ∀ i : Fin (4 * l + 1), (i.val < l ∧ u i = a i.val) ∨
      (∃ p < l, i.val = l + p ∧ u i = x p) ∨ (∃ p < l, i.val = 2 * l + p ∧ u i = b p) ∨
      (∃ p < l, i.val = 3 * l + p ∧ u i = w p) ∨ (i.val = 4 * l ∧ u i = c) := by
    intro i
    have hi := i.2
    simp only [u]
    by_cases h1 : i.val < l
    · left; exact ⟨h1, by simp [h1]⟩
    by_cases h2 : i.val < 2 * l
    · right; left; exact ⟨i.val - l, by omega, by omega, by simp [h1, h2]⟩
    by_cases h3 : i.val < 3 * l
    · right; right; left; exact ⟨i.val - 2 * l, by omega, by omega, by simp [h1, h2, h3]⟩
    by_cases h4 : i.val < 4 * l
    · right; right; right; left
      exact ⟨i.val - 3 * l, by omega, by omega, by simp [h1, h2, h3, h4]⟩
    · right; right; right; right; exact ⟨by omega, by simp [h1, h2, h3, h4]⟩
  have himg : univ.image u = S := by
    ext z
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      rcases cases i with ⟨h, e⟩ | ⟨p, h, -, e⟩ | ⟨p, h, -, e⟩ | ⟨p, h, -, e⟩ | ⟨-, e⟩ <;> rw [e]
      exacts [hin.1 _ h, hin.2.1 _ h, hin.2.2.1 _ h, hin.2.2.2.1 _ h, hin.2.2.2.2]
    · intro hz
      rcases hcov z hz with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | rfl
      · exact ⟨⟨i, by omega⟩, by simp [u, hi]⟩
      · refine ⟨⟨l + i, by omega⟩, ?_⟩
        simp only [u]
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega
      · refine ⟨⟨2 * l + i, by omega⟩, ?_⟩
        simp only [u]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega
      · refine ⟨⟨3 * l + i, by omega⟩, ?_⟩
        simp only [u]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        congr 1; omega
      · refine ⟨⟨4 * l, by omega⟩, ?_⟩
        simp only [u]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hinj : Function.Injective u := by
    have := card_image_iff.mp (show (univ.image u).card = (univ : Finset (Fin (4 * l + 1))).card by
      rw [himg, hS]; simp)
    intro i j h; exact this (by simp) (by simp) h
  refine ⟨⟨u, hinj⟩, himg, fun i j => ?_⟩
  rw [core_false_iff]
  show H.Adj (u i) (u j) ↔ _
  rcases cases i with ⟨h, e⟩ | ⟨p, h, h', e⟩ | ⟨p, h, h', e⟩ | ⟨p, h, h', e⟩ | ⟨h, e⟩ <;>
    rcases cases j with ⟨g, f⟩ | ⟨q, g, g', f⟩ | ⟨q, g, g', f⟩ | ⟨q, g, g', f⟩ | ⟨g, f⟩ <;>
    rw [e, f]
  · exact iff_of_false (haa _ h _ g) (by omega)
  · exact iff_of_false (hax _ h _ g) (by omega)
  · rw [hab _ h _ g]; omega
  · exact iff_of_true (haw _ h _ g) (by omega)
  · exact iff_of_true (hac _ h) (by omega)
  · exact iff_of_false (fun t => hax _ g _ h t.symm) (by omega)
  · exact iff_of_false (hxx _ h _ g) (by omega)
  · exact iff_of_true (hxb _ h _ g) (by omega)
  · exact iff_of_true (hxw _ h _ g) (by omega)
  · exact iff_of_false (hxc _ h) (by omega)
  · rw [H.adj_comm, hab _ g _ h]; omega
  · exact iff_of_true (hxb _ g _ h).symm (by omega)
  · exact iff_of_false (hbb _ h _ g) (by omega)
  · exact iff_of_false (hbw _ h _ g) (by omega)
  · exact iff_of_true (hbc _ h) (by omega)
  · exact iff_of_true (haw _ g _ h).symm (by omega)
  · exact iff_of_true (hxw _ g _ h).symm (by omega)
  · exact iff_of_false (fun t => hbw _ g _ h t.symm) (by omega)
  · exact iff_of_false (hww _ h _ g) (by omega)
  · exact iff_of_false (hwc _ h) (by omega)
  · exact iff_of_true (hac _ g).symm (by omega)
  · exact iff_of_false (fun t => hxc _ g t.symm) (by omega)
  · exact iff_of_true (hbc _ g).symm (by omega)
  · exact iff_of_false (fun t => hwc _ g t.symm) (by omega)
  · exact iff_of_false (fun t => t.ne rfl) (by omega)

variable {H : SimpleGraph V} {S : Finset V} {l : ℕ}

namespace Reg

/-- With `l (l - 1)` triangles and a vertex `v` in none of them, the edges not meeting the
neighbourhood of `v` form a star. -/
lemma star_center (R : Reg H S l) (hl : 1 ≤ l) {v : V} (hv : v ∈ S)
    (h0 : prsIn H (nb H v) = ∅) (hT : (tri H).card = l * (l - 1)) :
    ∃ c ∈ far H S v, ∀ e ∈ prsIn H (far H S v), c ∈ e ∧
      ∀ y ∈ e, y ≠ c → nbIn H (nb H v) c ∪ nbIn H (nb H v) y = nb H v := by
  have hfar := R.far_edges hv
  rw [h0, card_empty, zero_add] at hfar
  have h2 := R.tri_ge (v := v)
  rw [h0, sum_empty, zero_add] at h2
  have hge : ∀ e ∈ prsIn H (far H S v), l - 1 ≤ (cod H (nb H v) e).card := fun e he => by
    have := R.cod_far he hv; omega
  have h4 := card_nsmul_le_sum _ _ _ hge
  rw [hfar, smul_eq_mul] at h4
  have hnt : (tri H).filter (· ⊆ far H S v) = ∅ := card_eq_zero.mp (by omega)
  have hsum : ∑ _e ∈ prsIn H (far H S v), (l - 1) = ∑ e ∈ prsIn H (far H S v),
      (cod H (nb H v) e).card := by
    rw [sum_const, hfar, smul_eq_mul]; omega
  have hcod := (sum_eq_sum_iff_of_le hge).mp hsum
  -- equality for a single edge
  have edge : ∀ x y, H.Adj x y → x ∈ far H S v → y ∈ far H S v →
      (∀ e ∈ prsIn H (far H S v), x ∈ e ∨ y ∈ e) ∧
        nbIn H (nb H v) x ∪ nbIn H (nb H v) y = nb H v := by
    intro x y hxy hx hy
    have he : ({x, y} : Finset V) ∈ prsIn H (far H S v) := mem_filter.mpr
      ⟨pair_mem_prs.mpr hxy, insert_subset hx (singleton_subset_iff.mpr hy)⟩
    obtain ⟨Z, hZ, z1, z2⟩ := exists_touching hxy hx hy
    have g1 := card_le_card hZ
    have g2 := R.far_deg hx
    have g3 := R.far_deg hy
    have g4 := card_union_add_card_inter (nbIn H (nb H v) x) (nbIn H (nb H v) y)
    have gs : nbIn H (nb H v) x ∪ nbIn H (nb H v) y ⊆ nb H v :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have g5 := card_le_card gs
    have g6 : nbIn H (nb H v) x ∩ nbIn H (nb H v) y = cod H (nb H v) {x, y} := by
      ext w; simp only [nbIn, cod, mem_inter, mem_filter, mem_insert, mem_singleton,
        forall_eq_or_imp, forall_eq, H.adj_comm w]; tauto
    rw [g6, ← hcod _ he] at g4
    rw [R.deg v hv] at g5
    rw [hfar] at g1
    have hZe : Z = prsIn H (far H S v) := eq_of_subset_of_card_le hZ (by omega)
    exact ⟨fun e he => z2 e (hZe ▸ he), eq_of_subset_of_card_le gs (by rw [R.deg v hv]; omega)⟩
  obtain ⟨e₀, he₀⟩ : (prsIn H (far H S v)).Nonempty := card_pos.mp (by omega)
  obtain ⟨he₀', hs₀⟩ := mem_filter.mp he₀
  obtain ⟨a, b, hab, rfl⟩ := mem_prs.mp he₀'
  have ha := hs₀ (show a ∈ ({a, b} : Finset V) by simp)
  have hb := hs₀ (show b ∈ ({a, b} : Finset V) by simp)
  have hstar : ∃ c ∈ far H S v, ∀ e ∈ prsIn H (far H S v), c ∈ e := by
    by_contra hcon; push Not at hcon
    obtain ⟨e₁, he₁, h1⟩ := hcon a ha
    obtain ⟨e₂, he₂, h2'⟩ := hcon b hb
    have h3 := ((edge a b hab ha hb).1 e₁ he₁).resolve_left h1
    have h4 := ((edge a b hab ha hb).1 e₂ he₂).resolve_right h2'
    have other : ∀ e ∈ prsIn H (far H S v), ∀ z ∈ e, ∃ z', e = {z, z'} ∧ H.Adj z z' ∧
        z' ∈ far H S v := by
      intro e he z hz
      obtain ⟨he', hs⟩ := mem_filter.mp he
      obtain ⟨p, q, hpq, rfl⟩ := mem_prs.mp he'
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ⟨q, rfl, hpq, hs (by simp)⟩
      · exact ⟨p, pair_comm _ _, hpq.symm, hs (by simp)⟩
    obtain ⟨c, rfl, hbc, hc⟩ := other e₁ he₁ b h3
    obtain ⟨c', rfl, hac, hc'⟩ := other e₂ he₂ a h4
    simp only [mem_insert, mem_singleton, not_or] at h1 h2'
    have h5 := (edge b c hbc hb hc).1 _ he₂
    simp only [mem_insert, mem_singleton] at h5
    have hcc : c = c' := by
      rcases h5 with (h | h) | (h | h)
      exacts [absurd h h2'.1, absurd h h2'.2, absurd h.symm h1.2, h]
    subst hcc
    have : insert c {a, b} ∈ (tri H).filter (· ⊆ far H S v) := by
      refine mem_filter.mpr ⟨insert_mem_tri he₀' fun x hx => ?_, insert_subset hc hs₀⟩
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      exacts [hac.symm, hbc.symm]
    rw [hnt] at this; simp at this
  obtain ⟨c, hc, hce⟩ := hstar
  refine ⟨c, hc, fun e he => ⟨hce e he, fun y hy hyc => ?_⟩⟩
  obtain ⟨he', hs⟩ := mem_filter.mp he
  obtain ⟨p, q, hpq, rfl⟩ := mem_prs.mp he'
  have h1 := hce _ he
  simp only [mem_insert, mem_singleton] at h1 hy
  have : H.Adj c y := by
    rcases h1 with rfl | rfl <;> rcases hy with rfl | rfl
    exacts [absurd rfl hyc, hpq, hpq.symm, absurd rfl hyc]
  exact (edge c y this hc (hs (by simpa using hy))).2

/-- **Uniqueness.** At most `l (l - 1)` triangles force the first core graph. -/
theorem iso_core (R : Reg H S l) (hl : 1 ≤ l) (hT : (tri H).card ≤ l * (l - 1)) :
    ∃ u : Fin (4 * l + 1) ↪ V, univ.image u = S ∧
      ∀ i j, H.Adj (u i) (u j) ↔ Core (2 * l + 1) false i.val j.val := by
  obtain ⟨v, hv, h0, hT⟩ := R.few_tri hl hT
  obtain ⟨c, hc, hstar⟩ := R.star_center hl hv h0 hT
  have : Nonempty V := ⟨v⟩
  set X := nb H v with hX
  set Y := far H S v with hY
  have hXX : ∀ x ∈ X, ∀ x' ∈ X, ¬ H.Adj x x' := by
    intro x hx x' hx' h
    have : ({x, x'} : Finset V) ∈ prsIn H X := mem_filter.mpr
      ⟨pair_mem_prs.mpr h, insert_subset hx (singleton_subset_iff.mpr hx')⟩
    rw [h0] at this; simp at this
  have hYY : ∀ y ∈ Y, ∀ y' ∈ Y, H.Adj y y' → c = y ∨ c = y' := by
    intro y hy y' hy' h
    have : ({y, y'} : Finset V) ∈ prsIn H Y := mem_filter.mpr
      ⟨pair_mem_prs.mpr h, insert_subset hy (singleton_subset_iff.mpr hy')⟩
    simpa using (hstar _ this).1
  have hXc : X.card = 2 * l := R.deg v hv
  have hYc : Y.card = 2 * l := R.far_card hv
  set B := nbIn H Y c with hB
  have memB : ∀ {y}, y ∈ B ↔ y ∈ Y ∧ H.Adj c y := mem_filter
  have memY : ∀ {y}, y ∈ Y ↔ y ≠ v ∧ y ∈ S ∧ ¬ H.Adj v y := mem_far
  have hin1 : ∀ y ∈ B, nbIn H Y y = {c} := by
    intro y hy
    obtain ⟨h1, h2⟩ := memB.mp hy
    ext z; simp only [nbIn, mem_filter, mem_singleton]
    constructor
    · rintro ⟨hz, h⟩
      exact ((hYY y h1 z hz h).resolve_left fun e => h2.ne e).symm
    · rintro rfl; exact ⟨hc, h2.symm⟩
  have hin0 : ∀ y ∈ Y, y ≠ c → y ∉ B → nbIn H Y y = ∅ := by
    intro y hy hyc hyB
    ext z; simp only [nbIn, mem_filter, notMem_empty, iff_false, not_and]
    intro hz h
    have := (hYY y hy z hz h).resolve_left (Ne.symm hyc)
    subst this; exact hyB (memB.mpr ⟨hy, h.symm⟩)
  have hcB : c ∉ B := fun h => (memB.mp h).2.ne rfl
  have hBY : B ⊆ Y.erase c := fun y hy =>
    mem_erase.mpr ⟨fun e => hcB (e ▸ hy), (memB.mp hy).1⟩
  have hBc : B.card = l := by
    have h1 := handshakeIn H Y
    rw [R.far_edges hv, h0, card_empty, zero_add, ← add_sum_erase Y _ hc] at h1
    have h2 : ∑ y ∈ Y.erase c, (nbIn H Y y).card = ∑ y ∈ Y.erase c, if y ∈ B then 1 else 0 := by
      refine sum_congr rfl fun y hy => ?_
      split_ifs with h
      · rw [hin1 y h]; simp
      · rw [hin0 y (mem_of_mem_erase hy) (ne_of_mem_erase hy) h]; simp
    rw [h2, ← card_filter, filter_mem_eq_inter, inter_eq_right.mpr hBY, ← hB] at h1
    omega
  have hfull : ∀ y ∈ Y, y ≠ c → y ∉ B → nbIn H X y = X := by
    intro y hy hyc hyB
    have := R.far_deg hy
    rw [← hY, ← hX, hin0 y hy hyc hyB, card_empty, zero_add] at this
    exact eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  -- each point of `X` misses exactly one point of `Y`
  have hmiss : ∀ x ∈ X, (Y \ nbIn H Y x).card = 1 := by
    intro x hx
    have h1 := R.near_deg' hv hx
    have h2 : nbIn H X x = ∅ := by
      ext z; simp only [nbIn, mem_filter, notMem_empty, iff_false, not_and]
      exact fun hz => hXX x hx z hz
    rw [← hX, ← hY, h2, card_empty] at h1
    rw [card_sdiff_of_subset (show nbIn H Y x ⊆ Y from filter_subset _ _), hYc]; omega
  have hone : ∀ x ∈ X, ∀ y ∈ Y, ∀ y' ∈ Y, ¬ H.Adj x y → ¬ H.Adj x y' → y = y' := by
    intro x hx y hy y' hy' h h'
    exact card_le_one.mp (hmiss x hx).le y
      (mem_sdiff.mpr ⟨hy, fun t => h (mem_filter.mp t).2⟩) y'
      (mem_sdiff.mpr ⟨hy', fun t => h' (mem_filter.mp t).2⟩)
  set X₁ := nbIn H X c with hX₁
  have hX₁c : X₁.card = l := by
    have := R.far_deg hc
    rw [← hX, ← hY, ← hB, ← hX₁, hBc] at this; omega
  have hX₁X : X₁ ⊆ X := filter_subset _ _
  have hm : ∀ x ∈ X₁, ∃ y ∈ B, ¬ H.Adj x y := by
    intro x hx
    obtain ⟨y, hy⟩ : (Y \ nbIn H Y x).Nonempty := card_pos.mp (by rw [hmiss x (hX₁X hx)]; omega)
    obtain ⟨hy, hn⟩ := mem_sdiff.mp hy
    have hn' : ¬ H.Adj x y := fun h => hn (mem_filter.mpr ⟨hy, h⟩)
    refine ⟨y, ?_, hn'⟩
    by_contra hyB
    have hyc : y ≠ c := by rintro rfl; exact hn' (mem_filter.mp hx).2.symm
    have := hfull y hy hyc hyB
    have : x ∈ nbIn H X y := by rw [this]; exact hX₁X hx
    exact hn' (mem_filter.mp this).2.symm
  choose! m hmB hmn using hm
  have hminj : ∀ x ∈ X₁, ∀ x' ∈ X₁, m x = m x' → x = x' := by
    intro x hx x' hx' he
    by_contra hne
    have h1 := R.far_deg (memB.mp (hmB x hx)).1
    rw [← hX, ← hY, hin1 _ (hmB x hx), card_singleton] at h1
    have h2 : nbIn H X (m x) ⊆ (X.erase x).erase x' := by
      intro z hz
      obtain ⟨hz, h⟩ := mem_filter.mp hz
      refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hz⟩⟩
      · rintro rfl; rw [he] at h; exact hmn _ hx' h.symm
      · rintro rfl; exact hmn _ hx h.symm
    have h3 := card_le_card h2
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hne, hX₁X hx'⟩), card_erase_of_mem (hX₁X hx),
      hXc] at h3
    omega
  have hmsurj : X₁.image m = B := eq_of_subset_of_card_le
    (fun y hy => by obtain ⟨x, hx, rfl⟩ := mem_image.mp hy; exact hmB x hx)
    (by rw [card_image_of_injOn (fun x hx x' hx' h => hminj x hx x' hx' h), hBc, hX₁c])
  have hvY : v ∉ Y := fun h => (memY.mp h).1 rfl
  set W := insert v (Y.erase c \ B) with hW
  have hWc : W.card = l := by
    rw [hW, card_insert_of_notMem (fun h => hvY (mem_of_mem_erase (mem_sdiff.mp h).1)),
      card_sdiff_of_subset hBY, card_erase_of_mem hc, hYc, hBc]; omega
  have hX₀c : (X \ X₁).card = l := by
    rw [card_sdiff_of_subset hX₁X, hXc, hX₁c]; omega
  have memW : ∀ {w}, w ∈ W ↔ w = v ∨ (w ∈ Y ∧ w ≠ c ∧ w ∉ B) := by
    intro w; rw [hW, mem_insert, mem_sdiff, mem_erase]; tauto
  have hXW : ∀ x ∈ X, ∀ w ∈ W, H.Adj x w := by
    intro x hx w hw
    rcases memW.mp hw with rfl | ⟨h1, h2, h3⟩
    · exact (mem_nb.mp hx).symm
    · have : x ∈ nbIn H X w := by rw [hfull w h1 h2 h3]; exact hx
      exact (mem_filter.mp this).2.symm
  have hYW : ∀ y ∈ Y, y ≠ c → ∀ w ∈ W, ¬ H.Adj y w := by
    intro y hy hyc w hw h
    rcases memW.mp hw with rfl | ⟨h1, h2, h3⟩
    · exact (memY.mp hy).2.2 h.symm
    · rcases hYY y hy w h1 h with e | e
      exacts [hyc e.symm, h2 e.symm]
  have hWcadj : ∀ w ∈ W, ¬ H.Adj w c := by
    intro w hw h
    rcases memW.mp hw with rfl | ⟨h1, h2, h3⟩
    · exact (memY.mp hc).2.2 h
    · exact h3 (memB.mpr ⟨h1, h.symm⟩)
  have hWW : ∀ w ∈ W, ∀ w' ∈ W, ¬ H.Adj w w' := by
    intro w hw w' hw' h
    rcases memW.mp hw with rfl | ⟨h1, h2, h3⟩
    · rcases memW.mp hw' with rfl | ⟨h1, h2, h3⟩
      · exact h.ne rfl
      · exact (memY.mp h1).2.2 h
    · exact hYW w h1 h2 w' hw' h
  obtain ⟨a, a1, a2, a3⟩ := exists_enum X₁
  obtain ⟨x, x1, -, x3⟩ := exists_enum (X \ X₁)
  obtain ⟨w, w1, -, w3⟩ := exists_enum W
  rw [hX₁c] at a1 a2 a3
  rw [hX₀c] at x1 x3
  rw [hWc] at w1 w3
  have hBne : ∀ y ∈ B, y ≠ c := fun y hy e => hcB (e ▸ hy)
  have x1' : ∀ i < l, x i ∈ X ∧ ¬ H.Adj (x i) c := fun i hi => by
    obtain ⟨h1, h2⟩ := mem_sdiff.mp (x1 i hi)
    exact ⟨h1, fun h => h2 (mem_filter.mpr ⟨h1, h.symm⟩)⟩
  refine assemble R.card a x (fun i => m (a i)) w c ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro z hz
    by_cases h1 : z ∈ X₁
    · exact Or.inl (a3 z h1)
    by_cases h2 : z ∈ X
    · exact Or.inr (Or.inl (x3 z (mem_sdiff.mpr ⟨h2, h1⟩)))
    by_cases h3 : z ∈ B
    · rw [← hmsurj] at h3
      obtain ⟨y, hy, rfl⟩ := mem_image.mp h3
      obtain ⟨i, hi, rfl⟩ := a3 y hy
      exact Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))
    by_cases h4 : z = c
    · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
    · refine Or.inr (Or.inr (Or.inr (Or.inl (w3 z (memW.mpr ?_)))))
      by_cases h5 : z = v
      · exact Or.inl h5
      · exact Or.inr ⟨memY.mpr ⟨h5, hz, fun h => h2 (mem_nb.mpr h)⟩, h4, h3⟩
  · refine ⟨fun i hi => R.nb_sub (hX₁X (a1 i hi)), fun i hi => R.nb_sub (x1' i hi).1,
      fun i hi => (memY.mp (memB.mp (hmB _ (a1 i hi))).1).2.1, fun i hi => ?_, (memY.mp hc).2.1⟩
    rcases memW.mp (w1 i hi) with e | h
    · rw [e]; exact hv
    · exact (memY.mp h.1).2.1
  · exact fun i hi j hj => hXX _ (hX₁X (a1 i hi)) _ (hX₁X (a1 j hj))
  · exact fun i hi j hj => hXX _ (hX₁X (a1 i hi)) _ (x1' j hj).1
  · exact fun i hi j hj => hXX _ (x1' i hi).1 _ (x1' j hj).1
  · intro i hi j hj
    constructor
    · rintro h rfl; exact hmn _ (a1 i hi) h
    · intro hij
      by_contra h
      have := hone _ (hX₁X (a1 i hi)) _ (memB.mp (hmB _ (a1 j hj))).1 _
        (memB.mp (hmB _ (a1 i hi))).1 h (hmn _ (a1 i hi))
      exact hij (a2 i hi j hj (hminj _ (a1 i hi) _ (a1 j hj) this.symm))
  · exact fun i hi j hj => hXW _ (hX₁X (a1 i hi)) _ (w1 j hj)
  · exact fun i hi => (mem_filter.mp (a1 i hi)).2.symm
  · intro i hi j hj
    by_contra h
    exact hBne _ (hmB _ (a1 j hj)) (hone _ (x1' i hi).1 _ (memB.mp (hmB _ (a1 j hj))).1 _ hc h
      (x1' i hi).2)
  · exact fun i hi j hj => hXW _ (x1' i hi).1 _ (w1 j hj)
  · exact fun i hi => (x1' i hi).2
  · intro i hi j hj h
    have h1 := hmB _ (a1 i hi)
    have h2 := hmB _ (a1 j hj)
    rcases hYY _ (memB.mp h1).1 _ (memB.mp h2).1 h with e | e
    exacts [hBne _ h1 e.symm, hBne _ h2 e.symm]
  · exact fun i hi j hj => hYW _ (memB.mp (hmB _ (a1 i hi))).1 (hBne _ (hmB _ (a1 i hi))) _ (w1 j hj)
  · exact fun i hi => (memB.mp (hmB _ (a1 i hi))).2.symm
  · exact fun i hi j hj => hWW _ (w1 i hi) _ (w1 j hj)
  · exact fun i hi => hWcadj _ (w1 i hi)

end Reg

end

end HouWangSharedNeighbors

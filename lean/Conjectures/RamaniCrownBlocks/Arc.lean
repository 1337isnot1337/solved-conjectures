import Conjectures.RamaniCrownBlocks.Pencil

/-!
# The exception of order eight

Section 4 of the written proof: the case `#G = q²`, `#B = 1 + (q + 1) (h - 1)` occurs, within the
range of the theorem, just for `q = 8` and `h = 5`, and then the pair comes from ten lines of a
plane of order eight with no three concurrent.
-/

open Finset Configuration

namespace RamaniCrownBlocks

universe u

section Recover

variable {V : Type u} [DecidableEq V] {G : Finset (Finset V)} {B : Finset V} {q h : ℕ}

lemma deg_insert {L : Finset V} {y : V} (hy : y ∉ L) : deg (insert L G) y = deg G y := by
  simp [deg, filter_insert, hy]

lemma lineAt_insert {L : Finset V} {y : V} (hy : y ∉ L) (hL : L ⊆ points G) :
    lineAt (insert L G) y = lineAt G y := by
  have h1 : points (insert L G) = points G := by
    simp only [points, biUnion_insert, id]
    exact union_eq_right.2 hL
  ext z
  simp [lineAt, h1, codeg, filter_insert, hy]

/-- If all points of an edge `F` have degree `q`, then `q + 1` restored lines complete the block,
one through each point of `F`. -/
lemma exists_completion (hG : IsBlock (q + 1) G) (hq0 : 0 < q)
    (hN : #(points G) = q ^ 2 + q + 1) (hstar : ∀ x, ∃ F ∈ G, x ∉ F) (hm : #G = q ^ 2)
    {F : Finset V} (hF : F ∈ G) (hFd : ∀ x ∈ F, deg G x = q) :
    ∃ N : Finset (Finset V), #N = q + 1 ∧ Disjoint G N ∧ IsBlock (q + 1) (G ∪ N) ∧
      points (G ∪ N) = points G ∧ (∀ x ∈ points G, deg (G ∪ N) x = q + 1) ∧
      ∀ z ∈ points G, deg G z + #{E ∈ N | z ∈ E} = q + 1 := by
  have hcF := hG.card_edge F hF
  have hFpts := subset_points hF
  -- the restored lines
  set N := F.image (lineAt G) with hNdef
  have hNmem : ∀ {E}, E ∈ N ↔ ∃ x ∈ F, lineAt G x = E := by simp [hNdef]
  have hLcard : ∀ x ∈ F, #(lineAt G x) = q + 1 := fun x hx =>
    hG.card_lineAt hN (hFpts hx) (hFd x hx)
  have hLinter : ∀ x ∈ F, ∀ E ∈ G, #(E ∩ lineAt G x) = 1 := fun x hx E hE =>
    hG.inter_lineAt (hFd x hx) hE
  have hself : ∀ x ∈ F, x ∈ lineAt G x := fun x hx => self_mem_lineAt (hFpts hx)
  have hLF : ∀ x ∈ F, ∀ y ∈ F, y ∈ lineAt G x → y = x := fun x hx y hy h =>
    card_le_one.1 (hLinter x hx F hF).le y (mem_inter.2 ⟨hy, h⟩) x
      (mem_inter.2 ⟨hx, hself x hx⟩)
  have hLpts : ∀ x, lineAt G x ⊆ points G := fun x => filter_subset _ _
  have hinj : Set.InjOn (lineAt G) F := fun x hx y hy h =>
    (hLF y hy x hx (h ▸ hself x hx))
  have hNcard : #N = q + 1 := by rw [hNdef, card_image_of_injOn hinj, hcF]
  have hdisj : Disjoint G N := by
    rw [disjoint_left]
    intro E hE hEN
    obtain ⟨x, hx, rfl⟩ := hNmem.1 hEN
    have h1 := hLinter x hx _ hE
    rw [inter_self, hLcard x hx] at h1
    omega
  have hLL : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → #(lineAt G x ∩ lineAt G y) = 1 := by
    intro x hx y hy hxy
    have hyL : y ∉ lineAt G x := fun h => hxy (hLF x hx y hy h).symm
    have h1 := (hG.insert (hLcard x hx) (hLinter x hx)).inter_lineAt
      (x := y) (by rw [deg_insert hyL, hFd y hy]) (mem_insert_self _ _)
    rwa [lineAt_insert hyL (hLpts x)] at h1
  -- the completed family
  set H := G ∪ N with hH
  have hGH : G ⊆ H := subset_union_left
  have hHb : IsBlock (q + 1) H := by
    refine ⟨hG.nonempty.mono hGH, fun E hE => ?_, fun E hE E' hE' hne => ?_⟩
    · rcases mem_union.1 hE with hE | hE
      · exact hG.card_edge E hE
      · obtain ⟨x, hx, rfl⟩ := hNmem.1 hE; exact hLcard x hx
    · rcases mem_union.1 hE with hE | hE <;> rcases mem_union.1 hE' with hE' | hE'
      · exact hG.card_inter E hE E' hE' hne
      · obtain ⟨x, hx, rfl⟩ := hNmem.1 hE'; exact hLinter x hx E hE
      · obtain ⟨x, hx, rfl⟩ := hNmem.1 hE; rw [inter_comm]; exact hLinter x hx E' hE'
      · obtain ⟨x, hx, rfl⟩ := hNmem.1 hE
        obtain ⟨y, hy, rfl⟩ := hNmem.1 hE'
        exact hLL x hx y hy fun h => hne (by rw [h])
  have hHstar : ∀ x, ∃ F ∈ H, x ∉ F := fun x => by
    obtain ⟨F, hF, hx⟩ := hstar x
    exact ⟨F, hGH hF, hx⟩
  have hHcard : #H = q ^ 2 + q + 1 := by
    rw [hH, card_union_of_disjoint hdisj, hm, hNcard, add_assoc]
  have hHfull := hHb.full_of_card hHstar hHcard
  have hHpts : points H = points G := by
    refine Subset.antisymm (fun x hx => ?_) (biUnion_subset_biUnion_of_subset_left _ hGH)
    obtain ⟨E, hE, hxE⟩ := mem_points.1 hx
    rcases mem_union.1 hE with hE | hE
    · exact subset_points hE hxE
    · obtain ⟨y, -, rfl⟩ := hNmem.1 hE; exact hLpts y hxE
  rw [hHpts] at hHfull
  have hsplit : ∀ z ∈ points G, deg G z + #{E ∈ N | z ∈ E} = q + 1 := fun z hz => by
    rw [← hHfull z hz, deg, deg, hH, filter_union,
      card_union_of_disjoint (disjoint_filter_filter hdisj)]
  exact ⟨N, hNcard, hdisj, hHb, hHpts, hHfull, hsplit⟩

variable (hG : IsBlock (q + 1) G) (hB : IsMinTransversal h G B) (h2 : 2 ≤ h) (hq : h < q)
  (hR : #B * (q ^ 2 + h) ≤ #G * (h * q)) (hlt : #B < h * q)
  (hm : #G = q ^ 2) (hb : #B + q = h * q + h)
include hG hB h2 hq hR hlt hm

/-- An edge of positive excess lies in `B`, and all its points have degree `q`. -/
lemma excess_edge (hb : #B + q = h * q + h) {F : Finset V} (hF : F ∈ G) (hne : #(F ∩ B) ≠ h) :
    F ⊆ B ∧ ∀ x ∈ F, deg G x = q := by
  have hnf : ∀ x ∈ F, deg G x ≠ q + 1 := by
    intro x hx hf
    have h1 := excess_full hG hB h2 hlt hf
    have h3 : (#B : ℤ) + q - h * q - h = 0 := by zify at hb; linarith
    rw [h3, sum_eq_zero_iff_of_nonneg fun E hE => by
      have := hB.1.2 E (mem_filter.1 hE).1; omega] at h1
    have := h1 F (mem_filter.2 ⟨hF, hx⟩)
    omega
  have h0 := deficit_nonneg hG hB h2 hq hR
  have h1 : ∀ x ∈ F, (1 : ℤ) ≤ deficit q G x := fun x hx => by
    have := h0 x
    have := hnf x hx
    simp only [deficit] at *
    omega
  have h3 : ∑ _x ∈ F, (1 : ℤ) = ∑ x ∈ F, deficit q G x := by
    rw [deficit_edge hG hF, sum_const, hG.card_edge F hF, hm, nsmul_eq_mul]
    push_cast; ring
  have h4 := (sum_eq_sum_iff_of_le h1).1 h3
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · by_contra hxB
    have := two_le_deficit hG hB h2 hlt hxB
    have := h4 x hx
    omega
  · have := h4 x hx
    simp only [deficit] at this
    omega

include hb in
/-- The parameters of the exceptional case, and the incidences of the restored lines with the
transversal. -/
lemma arc_core (hr : q * (q - h) ≤ h ^ 2) (hmid : 3 * h < 2 * q) :
    q = 8 ∧ h = 5 ∧ ∃ F ∈ G, F ⊆ B ∧ (∀ x ∈ F, deg G x = q) ∧ ∃ N : Finset (Finset V),
      #N = q + 1 ∧ Disjoint G N ∧ IsBlock (q + 1) (G ∪ N) ∧ points (G ∪ N) = points G ∧
      (∀ x ∈ points G, deg (G ∪ N) x = q + 1) ∧
      (∀ z ∈ points G, deg G z + #{E ∈ N | z ∈ E} = q + 1) ∧
      (∀ z ∈ B, z ∉ F → #{E ∈ N | z ∈ E} = 0) ∧
      ∀ y ∈ points G, y ∉ B → #{E ∈ N | y ∈ E} = 2 := by
  have hN := card_points_of_ratio hG hB h2 hq hR
  have hstar := not_star hG hB h2 (card_le_of_ratio h2 hq hR)
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_lt hq
  -- an edge of positive excess
  obtain ⟨F, hF, hFne⟩ : ∃ F ∈ G, #(F ∩ B) ≠ h := by
    by_contra! hc
    have h1 := excess_bound hG hB h2 hq hR hlt
    rw [sum_eq_zero fun F hF => by rw [hc F hF, sub_self], hm] at h1
    have h3 : (#B : ℤ) = h * q + h - q := by zify at hb; linarith
    have h4 : (q : ℤ) = h + u + 1 := by exact_mod_cast hu
    rw [h3] at h1
    push_cast at h1
    nlinarith
  obtain ⟨hFB, hFd⟩ := excess_edge hG hB h2 hq hR hlt hm hb hF hFne
  have hcF := hG.card_edge F hF
  have hFpts := subset_points hF
  obtain ⟨N, hNcard, hdisj, hHb, hHpts, hHfull, hsplit⟩ :=
    exists_completion hG (by omega) hN hstar hm hF hFd
  set H := G ∪ N with hH
  have hBpts := hB.1.1
  have hsum : ∀ z, ∑ E ∈ H with z ∈ E, #(E ∩ B) =
      ∑ E ∈ G with z ∈ E, #(E ∩ B) + ∑ E ∈ N with z ∈ E, #(E ∩ B) := fun z => by
    rw [hH, filter_union, sum_union (disjoint_filter_filter hdisj)]
  -- each restored line has `h - (q - h + 1)` points in `B`, and all other edges are tight
  have hFc : #(F ∩ B) = q + 1 := by rw [inter_eq_left.2 hFB, hcF]
  have hxkey : ∀ x ∈ F, (∀ L ∈ N, x ∈ L → #(L ∩ B) + (q + 1) = 2 * h) ∧
      ∀ E ∈ G, x ∈ E → E ≠ F → #(E ∩ B) = h := by
    intro x hx
    have hxG := hFpts hx
    have h1 := hHb.sum_full_mem (hHfull x hxG) (S := B) (by rw [hHpts]; exact hBpts) (hFB hx)
    have h3 : #{E ∈ N | x ∈ E} = 1 := by
      have := hsplit x hxG
      rw [hFd x hx] at this
      omega
    obtain ⟨L, h3⟩ := card_eq_one.1 h3
    have hxL : L ∈ N ∧ x ∈ L := mem_filter.1 (h3 ▸ mem_singleton_self L)
    rw [hsum, h3, sum_singleton] at h1
    have hFmem : F ∈ ({E ∈ G | x ∈ E} : Finset (Finset V)) := mem_filter.2 ⟨hF, hx⟩
    have h4 : #(({E ∈ G | x ∈ E} : Finset (Finset V)).erase F) + 1 = q := by
      have h5 : #{E ∈ G | x ∈ E} = q := hFd x hx
      rw [card_erase_of_mem hFmem, h5]; omega
    rw [← add_sum_erase _ _ hFmem, hFc] at h1
    have h5 : ∀ E ∈ ({E ∈ G | x ∈ E} : Finset (Finset V)).erase F, h ≤ #(E ∩ B) := fun E hE =>
      hB.1.2 E (mem_filter.1 (mem_of_mem_erase hE)).1
    have h6 : ∑ _E ∈ ({E ∈ G | x ∈ E} : Finset (Finset V)).erase F, h + h = h * q := by
      rw [sum_const, smul_eq_mul]
      conv_rhs => rw [← h4]
      ring
    have h7 : 1 ≤ #(L ∩ B) := card_pos.2 ⟨x, mem_inter.2 ⟨hxL.2, hFB hx⟩⟩
    have h8 : ∀ E ∈ G, x ∈ E → E ≠ F → #(E ∩ B) = h := by
      intro E hE hxE hne
      by_contra hEh
      obtain ⟨hEB, -⟩ := excess_edge hG hB h2 hq hR hlt hm hb hE hEh
      have hEmem : E ∈ ({E ∈ G | x ∈ E} : Finset (Finset V)).erase F :=
        mem_erase.2 ⟨hne, mem_filter.2 ⟨hE, hxE⟩⟩
      have h9 : ∑ E' ∈ ({E ∈ G | x ∈ E} : Finset (Finset V)).erase F,
          (h + if E' = E then q + 1 - h else 0) ≤
          ∑ E' ∈ ({E ∈ G | x ∈ E} : Finset (Finset V)).erase F, #(E' ∩ B) :=
        sum_le_sum fun E' hE' => by
          split_ifs with he
          · rw [he, inter_eq_left.2 hEB, hG.card_edge E hE]; omega
          · simpa using h5 E' hE'
      rw [sum_add_distrib, sum_ite_eq' _ E, ite_eq_left hEmem] at h9
      omega
    refine ⟨fun L' hL' hxL' => ?_, h8⟩
    obtain rfl : L' = L := mem_singleton.1 (h3 ▸ mem_filter.2 ⟨hL', hxL'⟩)
    have h9 : ∑ E ∈ ({E ∈ G | x ∈ E} : Finset (Finset V)).erase F, #(E ∩ B) =
        ∑ _E ∈ ({E ∈ G | x ∈ E} : Finset (Finset V)).erase F, h := sum_congr rfl fun E hE => by
      have h10 := mem_filter.1 (mem_of_mem_erase hE)
      exact h8 E h10.1 h10.2 (ne_of_mem_erase hE)
    rw [h9] at h1
    omega
  have htight : ∀ E ∈ G, E ≠ F → #(E ∩ B) = h := fun E hE hne => by
    obtain ⟨x, hx⟩ := card_pos.1 (by rw [hG.card_inter E hE F hF hne]; exact one_pos)
    rw [mem_inter] at hx
    exact (hxkey x hx.2).2 E hE hx.1 hne
  have hNB' : ∀ E ∈ N, #(E ∩ B) + (q + 1) = 2 * h := fun E hE => by
    obtain ⟨x, hx⟩ := card_pos.1 (by
      rw [hHb.card_inter E (mem_union_right _ hE) F (mem_union_left _ hF)
        (by rintro rfl; exact disjoint_left.1 hdisj hF hE)]
      exact one_pos)
    rw [mem_inter] at hx
    exact (hxkey x hx.2).1 E hE hx.1
  have hNB : ∀ E ∈ N, #(E ∩ B) = 2 * h - (q + 1) := fun E hE => by
    have := hNB' E hE
    omega
  have h2h : q + 1 ≤ 2 * h := by
    obtain ⟨E, hE⟩ := card_pos.1 (by rw [hNcard]; omega : 0 < #N)
    have := hNB' E hE
    omega
  -- incidences at a point off `F`
  have hoff : ∀ z, z ∉ F → ∑ E ∈ H with z ∈ E, #(E ∩ B) =
      deg G z * h + #{E ∈ N | z ∈ E} * (2 * h - (q + 1)) := fun z hz => by
    rw [hsum, sum_congr rfl fun E hE => htight E (mem_filter.1 hE).1
      (by rintro rfl; exact hz (mem_filter.1 hE).2), sum_const,
      sum_congr rfl fun E hE => hNB E (mem_filter.1 hE).1, sum_const, smul_eq_mul, smul_eq_mul,
      deg]
  have hY : ∀ y ∈ points G, y ∉ B → #{E ∈ N | y ∈ E} * (u + 2) = q := by
    intro y hy hyB
    have h1 := hHb.sum_full_notMem (hHfull y hy) (S := B) (by rw [hHpts]; exact hBpts) hyB
    rw [hoff y fun h => hyB (hFB h)] at h1
    have h3 := hsplit y hy
    generalize #{E ∈ N | y ∈ E} = k at *
    generalize deg G y = d at *
    zify [h2h] at h1 h3 hb hu ⊢
    have hd : (d : ℤ) = q + 1 - k := by linarith
    rw [hd] at h1
    have h4 : (u : ℤ) = q - h - 1 := by linarith
    rw [h4]
    linarith
  have hZ : ∀ z ∈ B, z ∉ F → #{E ∈ N | z ∈ E} = 0 := by
    intro z hz hzF
    have h1 := hHb.sum_full_mem (hHfull z (hBpts hz)) (S := B) (by rw [hHpts]; exact hBpts) hz
    rw [hoff z hzF] at h1
    have h3 := hsplit z (hBpts hz)
    generalize #{E ∈ N | z ∈ E} = k at *
    generalize deg G z = d at *
    zify [h2h] at h1 h3 hb hu ⊢
    have hd : (d : ℤ) = q + 1 - k := by linarith
    rw [hd] at h1
    have h4 : (k : ℤ) * (q + 1 - h) = 0 := by linarith
    exact (mul_eq_zero.1 h4).resolve_right (by linarith)
  -- the parameters
  have hpar : q = 8 ∧ h = 5 := by
    obtain ⟨y, hy, hyB⟩ := exists_outside hG hB hq
    have h1 := hY y hy hyB
    have h3 := hsplit y hy
    have h4 := two_le_deficit hG hB h2 hlt hyB
    simp only [deficit] at h4
    have h5 : 2 ≤ #{E ∈ N | y ∈ E} := by omega
    have h6 : #{E ∈ N | y ∈ E} < 3 := by
      by_contra! hc
      have := Nat.mul_le_mul_right (u + 2) hc
      omega
    have h7 : #{E ∈ N | y ∈ E} = 2 := by omega
    rw [h7] at h1
    have h8 : h = u + 3 := by omega
    have h9 : q - h = u + 1 := by omega
    rw [h9, h8, ← h1] at hr
    have h10 : u ≤ 2 := by
      by_contra! hc
      nlinarith
    interval_cases u <;> omega
  refine ⟨hpar.1, hpar.2, F, hF, hFB, hFd, N, hNcard, hdisj, hHb, hHpts, hHfull, hsplit, hZ,
    fun y hy hyB => ?_⟩
  have h1 := hY y hy hyB
  rw [show u + 2 = 4 by omega, hpar.1] at h1
  omega

include hb in
/-- **The exceptional case.** In the middle range the pair of parameters `#G = q²`,
`#B = 1 + (q + 1) (h - 1)` forces `q = 8` and `h = 5`, and the pair comes from ten lines. -/
theorem arc_of_eq (hr : q * (q - h) ≤ h ^ 2) (hmid : 3 * h < 2 * q) :
    q = 8 ∧ h = 5 ∧ IsArcPair G B := by
  obtain ⟨hq8, hh5, F, hF, hFB, hFd, N, hNcard, hdisj, hHb, hHpts, hHfull, hsplit, hZ, hY⟩ :=
    arc_core hG hB h2 hq hR hlt hm hb hr hmid
  refine ⟨hq8, hh5, ?_⟩
  subst hq8 hh5
  have hcF := hG.card_edge F hF
  have hFpts := subset_points hF
  have hBpts := hB.1.1
  set H := G ∪ N with hH
  have hGH : G ⊆ H := subset_union_left
  have hne : (points H).Nonempty := by
    rw [hHpts]
    obtain ⟨x, hx⟩ := card_pos.1 (by rw [hcF]; omega : 0 < #F)
    exact ⟨x, hFpts hx⟩
  have hHfull' : ∀ x ∈ points H, deg H x = 8 + 1 := by rw [hHpts]; exact hHfull
  let _ := hHb.plane (by omega) hne hHfull'
  let F' : Ln H := ⟨F, hGH hF⟩
  let D : Finset (Ln H) := {l | l.1 ∈ N ∨ l.1 = F}
  have hDmem : ∀ {l}, l ∈ D ↔ l.1 ∈ N ∨ l.1 = F := by simp [D]
  have hFN : F ∉ N := disjoint_left.1 hdisj hF
  have hNH : N ⊆ H := subset_union_right
  classical
  have hcount : ∀ p : Pt H, #{l ∈ D | p ∈ l} = #{E ∈ insert F N | p.1 ∈ E} := fun p =>
    card_bij (fun l _ => l.1)
      (fun l hl => by
        rw [mem_filter, hDmem] at hl
        exact mem_filter.2 ⟨mem_insert.2 hl.1.symm, hl.2⟩)
      (fun l _ l' _ h => Subtype.ext h)
      fun E hE => by
        rw [mem_filter, mem_insert] at hE
        have hEH : E ∈ H := hE.1.elim (fun h => h ▸ hGH hF) fun h => hNH h
        exact ⟨⟨E, hEH⟩, mem_filter.2 ⟨hDmem.2 hE.1.symm, hE.2⟩, rfl⟩
  refine ⟨Pt H, Ln H, inferInstance, inferInstance, inferInstance, inferInstance, D, F', ptEmb H,
    hHb.plane_order (by omega) hne hHfull', ?_, fun p => ?_, hDmem.2 (.inr rfl), ?_, ?_⟩
  · have h1 : #D = #(insert F N) := card_bij (fun l _ => l.1)
      (fun l hl => mem_insert.2 (hDmem.1 hl).symm) (fun l _ l' _ h => Subtype.ext h)
      fun E hE => by
        rw [mem_insert] at hE
        have hEH : E ∈ H := hE.elim (fun h => h ▸ hGH hF) fun h => hNH h
        exact ⟨⟨E, hEH⟩, hDmem.2 hE.symm, rfl⟩
    rw [h1, card_insert_of_notMem hFN, hNcard]
  · have hpG : p.1 ∈ points G := hHpts ▸ p.2
    have key : #{E ∈ insert F N | p.1 ∈ E} ≤ 2 := by
      by_cases hpF : p.1 ∈ F
      · have h1 := hsplit p.1 hpG
        rw [hFd p.1 hpF] at h1
        rw [filter_insert, ite_eq_left hpF]
        exact (card_insert_le _ _).trans (by omega)
      · rw [filter_insert, ite_eq_right hpF]
        by_cases hpB : p.1 ∈ B
        · rw [hZ p.1 hpB hpF]; omega
        · exact (hY p.1 hpG hpB).le
    rw [← hcount p] at key
    convert key
  · ext E
    simp only [mem_relabel, mem_arcBlock]
    constructor
    · intro hE
      refine ⟨_, ⟨⟨E, hGH hE⟩, ?_, rfl⟩, map_lineSet _⟩
      by_cases h1 : E = F
      · exact .inr (Subtype.ext h1)
      · exact .inl fun h => (hDmem.1 h).elim (disjoint_left.1 hdisj hE) h1
    · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
      rw [map_lineSet]
      rcases hl with hl | rfl
      · exact (mem_union.1 l.2).resolve_right fun h => hl (hDmem.2 (.inl h))
      · exact hF
  · ext x
    simp only [mem_map, mem_arcSet]
    constructor
    · intro hx
      refine ⟨⟨x, hHpts ▸ hBpts hx⟩, ?_, rfl⟩
      rintro ⟨l, hl, l', hl', hlF, hlF', hne, h1, h3⟩
      have hlN := (hDmem.1 hl).resolve_right fun h => hlF (Subtype.ext h)
      have hlN' := (hDmem.1 hl').resolve_right fun h => hlF' (Subtype.ext h)
      have h4 : 1 < #{E ∈ N | x ∈ E} := one_lt_card.2 ⟨l.1, mem_filter.2 ⟨hlN, h1⟩, l'.1,
        mem_filter.2 ⟨hlN', h3⟩, fun h => hne (Subtype.ext h)⟩
      by_cases hxF : x ∈ F
      · have h5 := hsplit x (hBpts hx)
        rw [hFd x hxF] at h5
        omega
      · rw [hZ x hx hxF] at h4
        omega
    · rintro ⟨p, hp, rfl⟩
      by_contra hpB
      have hpB : p.1 ∉ B := hpB
      have hpG : p.1 ∈ points G := hHpts ▸ p.2
      have h1 := hY p.1 hpG hpB
      obtain ⟨E, hE, E', hE', hne⟩ := one_lt_card.1 (by omega : 1 < #{E ∈ N | p.1 ∈ E})
      rw [mem_filter] at hE hE'
      have hsub : ∀ {E} (hEH : E ∈ H), E ∈ N → (⟨E, hEH⟩ : Ln H) ≠ F' := fun hEH hEN h => by
        obtain rfl : _ = F := congrArg Subtype.val h
        exact disjoint_left.1 hdisj hF hEN
      exact hp ⟨⟨E, hNH hE.1⟩, hDmem.2 (.inl hE.1), ⟨E', hNH hE'.1⟩, hDmem.2 (.inl hE'.1),
        hsub _ hE.1, hsub _ hE'.1,
        fun h => hne (congrArg Subtype.val h), hE.2, hE'.2⟩

end Recover

end RamaniCrownBlocks

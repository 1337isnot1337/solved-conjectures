import Conjectures.RamaniCrownBlocks.Range
import Conjectures.RamaniCrownBlocks.Completion
import Conjectures.RamaniCrownBlocks.Planes

/-!
# Recovering the pencil at equality

Section 5 of the written proof: if `#B = h q` and `#G = q² + h`, then `(G, B)` comes from a
projective plane by restoring `h` lines of a deleted pencil.
-/

open Finset Configuration

namespace RamaniCrownBlocks

universe u

variable {V : Type u} [DecidableEq V] {G H : Finset (Finset V)} {B : Finset V} {q h : ℕ}

/-- The inclusion of the points of a family into the ambient type. -/
def ptEmb (G : Finset (Finset V)) : Pt G ↪ V := ⟨Subtype.val, Subtype.val_injective⟩

lemma map_lineSet (l : Ln H) : (lineSet (Pt H) l).map (ptEmb H) = l.1 := by
  ext x
  simp only [mem_map, mem_lineSet]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact hp
  · intro hx; exact ⟨⟨x, subset_points l.2 hx⟩, hx, rfl⟩

section

variable (hG : IsBlock (q + 1) G) (hB : IsMinTransversal h G B) (h2 : 2 ≤ h) (hq : h < q)
  (hb : #B = h * q) (hm : #G = q ^ 2 + h)
include hG hB h2 hq hb hm

/-- Equality in (4): on a tight edge the points of `B` are full and the others have degree `q`. -/
lemma tight_eq {F : Finset V} (hF : F ∈ G) (ht : #(F ∩ B) = h) :
    (∀ x ∈ F ∩ B, deg G x = q + 1) ∧ ∀ x ∈ F \ B, deg G x = q := by
  have hR : #B * (q ^ 2 + h) ≤ #G * (h * q) := by rw [hb, hm, mul_comm]
  have h1 := hG.sum_deg_edge hF
  rw [← sum_inter_add_sum_sdiff F B] at h1
  have h3 : ∀ x ∈ F ∩ B, deg G x ≤ q + 1 := fun x _ => by
    obtain ⟨E, hE, hxE⟩ := not_star hG hB h2 (card_le_of_ratio h2 hq hR) x
    exact hG.deg_le hE hxE
  have h4 : ∀ x ∈ F \ B, deg G x ≤ q := fun x hx => by
    have := deg_outside hG hB (by omega) (mem_sdiff.1 hx).2
    rwa [hb, Nat.mul_div_cancel_left _ (by omega)] at this
  have h5 := card_inter_add_card_sdiff F B
  rw [hG.card_edge F hF, ht] at h5
  have h6 := sum_le_sum h3
  have h7 := sum_le_sum h4
  have h8 : ∑ _x ∈ F ∩ B, (q + 1) + ∑ _x ∈ F \ B, q + 1 = #G + (q + 1) := by
    rw [sum_const, sum_const, ht, hm, smul_eq_mul, smul_eq_mul]
    nlinarith
  exact ⟨(sum_eq_sum_iff_of_le h3).1 (by omega), (sum_eq_sum_iff_of_le h4).1 (by omega)⟩

lemma full_of_mem {x : V} (hx : x ∈ B) : deg G x = q + 1 := by
  obtain ⟨F, hF, hxF, ht⟩ := hB.exists_tight hx
  exact (tight_eq hG hB h2 hq hb hm hF ht).1 x (mem_inter.2 ⟨hxF, hx⟩)

lemma excess_point {x : V} (hx : x ∈ B) :
    ∑ F ∈ G with x ∈ F, ((#(F ∩ B) : ℤ) - h) = q - h := by
  have hf := full_of_mem hG hB h2 hq hb hm hx
  have h1 := hG.sum_full_mem hf hB.1.1 hx
  rw [hb] at h1
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, show #{F ∈ G | x ∈ F} = q + 1 from hf]
  zify at h1
  push_cast
  linarith

/-- Every edge meets `B` in `h` or in `q` points. -/
lemma inter_eq_or {F : Finset V} (hF : F ∈ G) : #(F ∩ B) = h ∨ #(F ∩ B) = q := by
  have hle : ∀ E ∈ G, (#(E ∩ B) : ℤ) ≤ q := fun E hE => by
    obtain ⟨x, hx⟩ := card_pos.1 (lt_of_lt_of_le (by omega : 0 < h) (hB.1.2 E hE))
    rw [mem_inter] at hx
    have h1 := single_le_sum (s := {F ∈ G | x ∈ F}) (f := fun F => (#(F ∩ B) : ℤ) - h)
      (fun E hE => by have := hB.1.2 E (mem_filter.1 hE).1; omega) (mem_filter.2 ⟨hE, hx.1⟩)
    rw [excess_point hG hB h2 hq hb hm hx.2] at h1
    linarith
  have h0 : ∀ E ∈ G, (0 : ℤ) ≤ (q - #(E ∩ B)) * (#(E ∩ B) - h) := fun E hE => by
    have h1 := hle E hE
    have h3 := hB.1.2 E hE
    exact mul_nonneg (by linarith) (by omega)
  have h1 := sum_sum_edges G B (fun F => (#(F ∩ B) : ℤ) - h)
  rw [sum_congr rfl fun x hx => excess_point hG hB h2 hq hb hm hx, sum_const, nsmul_eq_mul,
    hb] at h1
  have h3 : ∑ F ∈ G, #(F ∩ B) = h * q * (q + 1) := by
    rw [← sum_deg, sum_congr rfl fun x hx => full_of_mem hG hB h2 hq hb hm hx, sum_const, hb,
      smul_eq_mul]
  have h4 : ∑ E ∈ G, ((q : ℤ) - #(E ∩ B)) * (#(E ∩ B) - h) = 0 := by
    have : ∀ E ∈ G, ((q : ℤ) - #(E ∩ B)) * (#(E ∩ B) - h) =
        q * #(E ∩ B) - q * h - #(E ∩ B) * ((#(E ∩ B) : ℤ) - h) := fun E _ => by ring
    rw [sum_congr rfl this, sum_sub_distrib, sum_sub_distrib, ← h1, ← mul_sum, sum_const,
      nsmul_eq_mul, hm]
    zify at h3
    rw [h3]
    push_cast
    ring
  have h5 := (sum_eq_zero_iff_of_nonneg h0).1 h4 F hF
  rcases mul_eq_zero.1 h5 with h6 | h6
  · right; omega
  · left; omega

/-- The edges with `q` points in `B` form a pencil: there are `h` of them, they share a point `o`
outside `B`, and every point of `B` lies on exactly one of them. -/
lemma exists_pencil : ∃ o ∈ points G, o ∉ B ∧ ∃ S ⊆ G, #S = h ∧ (∀ F ∈ G, o ∈ F ↔ F ∈ S) ∧
    (∀ F ∈ S, ∀ x ∈ F, x ≠ o → x ∈ B) ∧ (∀ x ∈ B, ∃ F ∈ S, x ∈ F) ∧
    ∀ F ∈ G, F ∉ S → #(F ∩ B) = h := by
  set S := {F ∈ G | #(F ∩ B) = q} with hSdef
  have hmem : ∀ {F}, F ∈ S ↔ F ∈ G ∧ #(F ∩ B) = q := by simp [hSdef]
  have hq' : (0 : ℤ) < q - h := by
    have : (h : ℤ) < q := by exact_mod_cast hq
    linarith
  have hval : ∀ F ∈ G, (#(F ∩ B) : ℤ) - h = if #(F ∩ B) = q then (q : ℤ) - h else 0 := by
    intro F hF
    rcases inter_eq_or hG hB h2 hq hb hm hF with h1 | h1
    · simp [h1, hq.ne]
    · simp [h1]
  have hcS : #S = h := by
    have h1 : ∑ F ∈ G, ((#(F ∩ B) : ℤ) - h) = h * (q - h) := by
      have h3 : ∑ F ∈ G, #(F ∩ B) = h * q * (q + 1) := by
        rw [← sum_deg, sum_congr rfl fun x hx => full_of_mem hG hB h2 hq hb hm hx, sum_const, hb,
          smul_eq_mul]
      zify at h3
      rw [sum_sub_distrib, h3, sum_const, nsmul_eq_mul, hm]
      push_cast; ring
    rw [sum_congr rfl hval, ← sum_filter, sum_const, nsmul_eq_mul] at h1
    exact_mod_cast mul_right_cancel₀ hq'.ne' h1
  have hone : ∀ x ∈ B, #{F ∈ S | x ∈ F} = 1 := by
    intro x hx
    have h1 := excess_point hG hB h2 hq hb hm hx
    rw [sum_congr rfl fun F hF => hval F (mem_filter.1 hF).1, ← sum_filter, sum_const,
      nsmul_eq_mul, filter_comm] at h1
    exact_mod_cast mul_right_cancel₀ hq'.ne' (h1.trans (one_mul _).symm)
  have hout : ∀ F ∈ S, #(F \ B) = 1 := fun F hF => by
    have h1 := card_inter_add_card_sdiff F B
    rw [hG.card_edge F (hmem.1 hF).1, (hmem.1 hF).2] at h1
    omega
  have hnB : ∀ E ∈ S, ∀ F ∈ S, E ≠ F → ∀ x ∈ E, x ∈ F → x ∉ B := fun E hE F hF hne x h1 h3 hx =>
    hne (card_le_one.1 (hone x hx).le E (mem_filter.2 ⟨hE, h1⟩) F (mem_filter.2 ⟨hF, h3⟩))
  obtain ⟨E₁, hE₁, E₂, hE₂, hne⟩ := one_lt_card.1 (by omega : 1 < #S)
  obtain ⟨o, ho⟩ := card_pos.1
    (by rw [hG.card_inter _ (hmem.1 hE₁).1 _ (hmem.1 hE₂).1 hne]; exact one_pos)
  rw [mem_inter] at ho
  have hoB := hnB E₁ hE₁ E₂ hE₂ hne o ho.1 ho.2
  have hoS : ∀ E ∈ S, o ∈ E := by
    intro E hE
    by_cases h1 : E = E₁
    · rw [h1]; exact ho.1
    · obtain ⟨p, hp⟩ := card_pos.1
        (by rw [hG.card_inter _ (hmem.1 hE).1 _ (hmem.1 hE₁).1 h1]; exact one_pos)
      rw [mem_inter] at hp
      have h3 := hnB E hE E₁ hE₁ h1 p hp.1 hp.2
      have h4 := card_le_one.1 (hout E₁ hE₁).le p (mem_sdiff.2 ⟨hp.2, h3⟩) o
        (mem_sdiff.2 ⟨ho.1, hoB⟩)
      exact h4 ▸ hp.1
  have hSB : ∀ F ∈ S, ∀ x ∈ F, x ≠ o → x ∈ B := by
    intro F hF x hx hxo
    by_contra hxB
    exact hxo (card_le_one.1 (hout F hF).le x (mem_sdiff.2 ⟨hx, hxB⟩) o
      (mem_sdiff.2 ⟨hoS F hF, hoB⟩))
  have hBS : ∀ x ∈ B, ∃ F ∈ S, x ∈ F := fun x hx => by
    obtain ⟨F, hF⟩ := card_pos.1 (by rw [hone x hx]; exact one_pos)
    exact ⟨F, mem_filter.1 hF⟩
  refine ⟨o, subset_points (hmem.1 hE₁).1 ho.1, hoB, S, filter_subset _ _, hcS,
    fun F hF => ⟨fun hoF => ?_, hoS F⟩, hSB, hBS, fun F hF hFS =>
      (inter_eq_or hG hB h2 hq hb hm hF).resolve_right fun h => hFS (hmem.2 ⟨hF, h⟩)⟩
  obtain ⟨x, hx⟩ := card_pos.1 (lt_of_lt_of_le (by omega : 0 < h) (hB.1.2 F hF))
  rw [mem_inter] at hx
  obtain ⟨E, hE, hxE⟩ := hBS x hx.2
  have hxo : x ≠ o := by rintro rfl; exact hoB hx.2
  rwa [hG.eq_of_mem hF (hmem.1 hE).1 hxo hx.1 hoF hxE (hoS E hE)]

/-- **Classification at equality.** If `#B = h q` and `#G = q² + h`, then the pair comes from a
projective plane of order `q` by restoring `h` lines of a deleted pencil. -/
theorem isPencilPair_of_eq : IsPencilPair q h G B := by
  have hR : #B * (q ^ 2 + h) ≤ #G * (h * q) := by rw [hb, hm, mul_comm]
  have hN := card_points_of_ratio hG hB h2 hq hR
  have hstar := not_star hG hB h2 (card_le_of_ratio h2 hq hR)
  have hfull := fun x hx => full_of_mem (x := x) hG hB h2 hq hb hm hx
  obtain ⟨o, ho, hoB, S, hSG, hS, hoS, hSB, hBS, htight⟩ := exists_pencil hG hB h2 hq hb hm
  -- points outside `B` other than `o`
  have hdeg : ∀ y ∈ points G, y ∉ B → y ≠ o → deg G y = q := by
    intro y hy hyB hyo
    obtain ⟨F, hF, hyF⟩ := mem_points.1 hy
    have hFS : F ∉ S := fun h => hyB (hSB F h y hyF hyo)
    exact (tight_eq hG hB h2 hq hb hm hF (htight F hF hFS)).2 y (mem_sdiff.2 ⟨hyF, hyB⟩)
  have hyo0 : ∀ y, y ∉ B → y ≠ o → codeg G y o = 0 := by
    intro y hyB hyo
    by_contra h0
    obtain ⟨F, hF, h1, h3⟩ := codeg_pos.1 (Nat.pos_of_ne_zero h0)
    exact hyB (hSB F ((hoS F hF).1 h3) y h1 hyo)
  set Y := (points G \ B).erase o with hY
  have hYmem : ∀ {y}, y ∈ Y ↔ y ≠ o ∧ y ∈ points G ∧ y ∉ B := by simp [hY]
  have hoL : ∀ y ∈ Y, o ∈ lineAt G y := fun y hy =>
    mem_lineAt.2 ⟨ho, .inr (hyo0 y (hYmem.1 hy).2.2 (hYmem.1 hy).1)⟩
  have hLY : ∀ y ∈ Y, ∀ z ∈ lineAt G y, z ≠ o → z ∈ Y := by
    intro y hy z hz hzo
    obtain ⟨-, hyG, hyB⟩ := hYmem.1 hy
    rw [mem_lineAt] at hz
    refine hYmem.2 ⟨hzo, hz.1, fun hzB => ?_⟩
    have hne : z ≠ y := by rintro rfl; exact hyB hzB
    have h1 := hG.codeg_eq_one (hfull z hzB) hyG hne
    rw [codeg_comm] at h1
    rcases hz.2 with h | h
    · exact hne h
    · omega
  have hcard : ∀ y ∈ Y, #(lineAt G y) = q + 1 := fun y hy =>
    hG.card_lineAt hN (hYmem.1 hy).2.1 (hdeg y (hYmem.1 hy).2.1 (hYmem.1 hy).2.2 (hYmem.1 hy).1)
  have hinter : ∀ y ∈ Y, ∀ F ∈ G, #(F ∩ lineAt G y) = 1 := fun y hy F hF =>
    hG.inter_lineAt (hdeg y (hYmem.1 hy).2.1 (hYmem.1 hy).2.2 (hYmem.1 hy).1) hF
  have hsame : ∀ y ∈ Y, ∀ z ∈ lineAt G y, z ≠ o → lineAt G y = lineAt G z := by
    intro y hy z hz hzo
    refine eq_of_subset_of_card_le (fun p hp => ?_)
      (by rw [hcard y hy, hcard z (hLY y hy z hz hzo)])
    refine mem_lineAt.2 ⟨(mem_lineAt.1 hp).1, ?_⟩
    by_contra! hc
    obtain ⟨F, hF, h1, h3⟩ := codeg_pos.1 (Nat.pos_of_ne_zero hc.2)
    exact hc.1 (card_le_one.1 (hinter y hy F hF).le p (mem_inter.2 ⟨h3, hp⟩) z
      (mem_inter.2 ⟨h1, hz⟩))
  have hnew : ∀ y ∈ Y, lineAt G y ∉ G := fun y hy hmem => by
    have h1 := hinter y hy _ hmem
    rw [inter_self, hcard y hy] at h1
    omega
  -- the completed family of lines
  set H := G ∪ Y.image (lineAt G) with hH
  have hGH : G ⊆ H := subset_union_left
  have hHmem : ∀ {E}, E ∈ H ↔ E ∈ G ∨ ∃ y ∈ Y, lineAt G y = E := by simp [hH]
  have hHb : IsBlock (q + 1) H := by
    refine ⟨hG.nonempty.mono hGH, fun E hE => ?_, fun E hE F hF hne => ?_⟩
    · rcases hHmem.1 hE with hE | ⟨y, hy, rfl⟩
      exacts [hG.card_edge E hE, hcard y hy]
    · rcases hHmem.1 hE with hE | ⟨y, hy, rfl⟩ <;> rcases hHmem.1 hF with hF | ⟨z, hz, rfl⟩
      · exact hG.card_inter E hE F hF hne
      · exact hinter z hz E hE
      · rw [inter_comm]; exact hinter y hy F hF
      · rw [card_eq_one]
        refine ⟨o, ?_⟩
        ext w
        rw [mem_inter, mem_singleton]
        refine ⟨fun hw => ?_, by rintro rfl; exact ⟨hoL y hy, hoL z hz⟩⟩
        by_contra hwo
        exact hne ((hsame y hy w hw.1 hwo).trans (hsame z hz w hw.2 hwo).symm)
  have hHstar : ∀ x, ∃ F ∈ H, x ∉ F := fun x => by
    obtain ⟨F, hF, hx⟩ := hstar x
    exact ⟨F, hGH hF, hx⟩
  have hHcard : #H = q ^ 2 + q + 1 := by
    obtain ⟨b, hbB⟩ := card_pos.1 (by rw [hb]; exact Nat.mul_pos (by omega) (by omega) : 0 < #B)
    obtain ⟨F, hF, -, ht⟩ := hB.exists_tight hbB
    have hoF : o ∉ F := fun h => by
      have h1 := (hoS F hF).1 h
      have h3 : F \ {o} ⊆ F ∩ B := fun x hx => by
        rw [mem_sdiff, mem_singleton] at hx
        exact mem_inter.2 ⟨hx.1, hSB F h1 x hx.1 hx.2⟩
      have h4 := card_le_card h3
      have h5 := card_sdiff_add_card_eq_card (singleton_subset_iff.2 h)
      rw [card_singleton, hG.card_edge F hF] at h5
      omega
    have h1 : ∀ x ∈ F, deg H x = q + 1 := fun x hx => by
      apply le_antisymm
      · obtain ⟨E, hE, hxE⟩ := hHstar x
        exact hHb.deg_le hE hxE
      · by_cases hxB : x ∈ B
        · rw [← hfull x hxB]
          exact card_le_card (filter_subset_filter _ hGH)
        · have hxo : x ≠ o := by rintro rfl; exact hoF hx
          have hxG := subset_points hF hx
          have hxY : x ∈ Y := hYmem.2 ⟨hxo, hxG, hxB⟩
          rw [← hdeg x hxG hxB hxo, deg, ← card_insert_of_notMem (a := lineAt G x)
            (fun h => hnew x hxY (mem_filter.1 h).1)]
          refine card_le_card fun E hE => ?_
          rcases mem_insert.1 hE with rfl | hE
          · exact mem_filter.2 ⟨hHmem.2 (.inr ⟨x, hxY, rfl⟩), self_mem_lineAt hxG⟩
          · exact mem_filter.2 ⟨hGH (mem_filter.1 hE).1, (mem_filter.1 hE).2⟩
    have h3 := hHb.sum_deg_edge (hGH hF)
    rw [sum_congr rfl h1, sum_const, hG.card_edge F hF, smul_eq_mul] at h3
    nlinarith
  have hHfull := hHb.full_of_card hHstar hHcard
  have hoH : o ∈ points H := by
    obtain ⟨F, hF, h⟩ := mem_points.1 ho
    exact mem_points.2 ⟨F, hGH hF, h⟩
  let _ := hHb.plane (by omega) ⟨o, hoH⟩ hHfull
  let o' : Pt H := ⟨o, hoH⟩
  let S' : Finset (Ln H) := {l | l.1 ∈ S}
  have hS'mem : ∀ {l}, l ∈ S' ↔ l.1 ∈ S := by simp [S']
  refine ⟨Pt H, Ln H, inferInstance, inferInstance, inferInstance, inferInstance, o', S', ptEmb H,
    hHb.plane_order (by omega) ⟨o, hoH⟩ hHfull, ?_, fun l hl => ?_, ?_, ?_⟩
  · rw [← hS]
    exact card_bij (fun l _ => l.1) (fun l hl => hS'mem.1 hl) (fun l _ l' _ h => Subtype.ext h)
      fun F hF => ⟨⟨F, hGH (hSG hF)⟩, hS'mem.2 hF, rfl⟩
  · exact (hoS l.1 (hSG (hS'mem.1 hl))).2 (hS'mem.1 hl)
  · ext E
    simp only [mem_relabel, mem_pencilBlock]
    constructor
    · intro hE
      refine ⟨_, ⟨⟨E, hGH hE⟩, ?_, rfl⟩, map_lineSet _⟩
      by_cases h1 : o ∈ E
      · exact .inr (hS'mem.2 ((hoS E hE).1 h1))
      · exact .inl h1
    · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
      rw [map_lineSet]
      rcases hHmem.1 l.2 with h1 | ⟨y, hy, h1⟩
      · exact h1
      · rcases hl with hl | hl
        · exact absurd (show o ∈ l.1 from h1 ▸ hoL y hy) hl
        · exact hSG (hS'mem.1 hl)
  · ext x
    simp only [mem_map, mem_pencilSet]
    constructor
    · intro hx
      obtain ⟨F, hF, hxF⟩ := hBS x hx
      refine ⟨⟨x, mem_points.2 ⟨F, hGH (hSG hF), hxF⟩⟩, ⟨fun h => ?_, ⟨F, hGH (hSG hF)⟩,
        hS'mem.2 hF, hxF⟩, rfl⟩
      have h1 : x = o := congrArg Subtype.val h
      exact hoB (h1 ▸ hx)
    · rintro ⟨p, ⟨hpo, l, hl, hpl⟩, rfl⟩
      exact hSB l.1 (hS'mem.1 hl) p.1 hpl fun h => hpo (Subtype.ext h)

end

/-- A pencil pair consists of a block with `q² + h` edges and a minimum `h`-fold transversal with
`h q` points. -/
theorem IsPencilPair.spec (hp : IsPencilPair q h G B) (hq : h ≤ q) :
    IsBlock (q + 1) G ∧ IsMinTransversal h G B ∧ #G = q ^ 2 + h ∧ #B = h * q := by
  classical
  obtain ⟨P, L, _, _, _, _, o, S, f, rfl, rfl, hS, rfl, rfl⟩ := hp
  exact ⟨isBlock_pencil.relabel f, (isMinTransversal_pencil hS subset_rfl hq).relabel f,
    by rw [card_relabel, card_pencilBlock hS], by rw [card_map, card_pencilSet hS]⟩

end RamaniCrownBlocks

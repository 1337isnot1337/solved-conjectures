import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Intersecting blocks and their incidence counts

An `r`-uniform block is a nonempty finite family of `r`-element sets, any two distinct members of
which share exactly one point. This file defines blocks, `h`-fold transversals and the transversal
number `τ_h`, and proves the double counts used everywhere else.
-/

open Finset

namespace RamaniCrownBlocks

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- The points of a family: the union of its edges. -/
def points (G : Finset (Finset V)) : Finset V := G.biUnion id

/-- An `r`-uniform block: a nonempty finite family of `r`-sets, any two distinct members of which
meet in exactly one point. -/
structure IsBlock (r : ℕ) (G : Finset (Finset V)) : Prop where
  nonempty : G.Nonempty
  card_edge : ∀ F ∈ G, #F = r
  card_inter : ∀ E ∈ G, ∀ F ∈ G, E ≠ F → #(E ∩ F) = 1

/-- `B` is an `h`-fold transversal of `G`: a set of points of `G` that meets every edge in at
least `h` points. -/
def IsTransversal (h : ℕ) (G : Finset (Finset V)) (B : Finset V) : Prop :=
  B ⊆ points G ∧ ∀ F ∈ G, h ≤ #(F ∩ B)

/-- `B` is an `h`-fold transversal of minimum size. -/
def IsMinTransversal (h : ℕ) (G : Finset (Finset V)) (B : Finset V) : Prop :=
  IsTransversal h G B ∧ ∀ C, IsTransversal h G C → #B ≤ #C

/-- The `h`-fold transversal number `τ_h(G)`. -/
noncomputable def tau (h : ℕ) (G : Finset (Finset V)) : ℕ :=
  sInf {n | ∃ B, IsTransversal h G B ∧ #B = n}

/-- The degree of a point. -/
def deg (G : Finset (Finset V)) (x : V) : ℕ := #{F ∈ G | x ∈ F}

/-- The number of edges containing both `x` and `z`. -/
def codeg (G : Finset (Finset V)) (x z : V) : ℕ := #{F ∈ G | x ∈ F ∧ z ∈ F}

variable {G : Finset (Finset V)} {B : Finset V} {r h : ℕ}

lemma mem_points {x : V} : x ∈ points G ↔ ∃ F ∈ G, x ∈ F := by simp [points]

lemma subset_points {F : Finset V} (hF : F ∈ G) : F ⊆ points G :=
  fun _ hx => mem_points.2 ⟨F, hF, hx⟩

lemma IsTransversal.exists_tau (hB : IsTransversal h G B) :
    ∃ C, IsTransversal h G C ∧ #C = tau h G :=
  have : {n | ∃ B, IsTransversal h G B ∧ #B = n}.Nonempty := ⟨#B, B, hB, rfl⟩
  Nat.sInf_mem this

lemma IsTransversal.tau_le (hB : IsTransversal h G B) : tau h G ≤ #B := Nat.sInf_le ⟨B, hB, rfl⟩

lemma IsMinTransversal.tau_eq (hB : IsMinTransversal h G B) : tau h G = #B := by
  apply le_antisymm hB.1.tau_le
  obtain ⟨C, hC, e⟩ := hB.1.exists_tau
  exact (hB.2 C hC).trans e.le

lemma isMinTransversal_iff : IsMinTransversal h G B ↔ IsTransversal h G B ∧ #B = tau h G :=
  ⟨fun hB => ⟨hB.1, hB.tau_eq.symm⟩, fun hB => ⟨hB.1, fun _ hC =>
    hB.2.trans_le hC.tau_le⟩⟩

lemma IsBlock.isTransversal_points (hG : IsBlock r G) (hr : h ≤ r) :
    IsTransversal h G (points G) := by
  refine ⟨subset_rfl, fun F hF => ?_⟩
  rwa [inter_eq_left.2 (subset_points hF), hG.card_edge F hF]

/-- A minimum transversal exists as soon as `h ≤ r`. -/
lemma IsBlock.exists_min (hG : IsBlock r G) (hr : h ≤ r) : ∃ B, IsMinTransversal h G B := by
  obtain ⟨C, hC, e⟩ := (hG.isTransversal_points hr).exists_tau
  exact ⟨C, isMinTransversal_iff.2 ⟨hC, e⟩⟩

/-! ### Double counting -/

/-- Weighted double counting of incidences between a family `A` and a point set `S`. -/
lemma sum_sum_inter {R : Type*} [CommSemiring R] (A : Finset (Finset V)) (S : Finset V)
    (g : V → R) : ∑ F ∈ A, ∑ x ∈ F ∩ S, g x = ∑ x ∈ S, (#{F ∈ A | x ∈ F} : R) * g x := by
  have : ∀ F ∈ A, ∑ x ∈ F ∩ S, g x = ∑ x ∈ S, if x ∈ F then g x else 0 := fun F _ => by
    rw [← sum_filter, filter_mem_eq_inter, inter_comm]
  rw [sum_congr rfl this, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- The dual weighted count: edge weights summed over the edges through the points of `S`. -/
lemma sum_sum_edges {R : Type*} [CommSemiring R] (A : Finset (Finset V)) (S : Finset V)
    (g : Finset V → R) : ∑ x ∈ S, ∑ F ∈ A with x ∈ F, g F = ∑ F ∈ A, (#(F ∩ S) : R) * g F := by
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun F _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, inter_comm]

lemma sum_card_inter (A : Finset (Finset V)) (S : Finset V) :
    ∑ F ∈ A, #(F ∩ S) = ∑ x ∈ S, #{F ∈ A | x ∈ F} := by
  simpa using sum_sum_inter A S (fun _ => (1 : ℕ))

lemma sum_deg (S : Finset V) : ∑ x ∈ S, deg G x = ∑ F ∈ G, #(F ∩ S) :=
  (sum_card_inter G S).symm

lemma filter_filter_mem (x z : V) : #{F ∈ {F ∈ G | x ∈ F} | z ∈ F} = codeg G x z := by
  rw [filter_filter, codeg]

lemma sum_codeg (x : V) (S : Finset V) :
    ∑ z ∈ S, codeg G x z = ∑ F ∈ G with x ∈ F, #(F ∩ S) := by
  rw [sum_card_inter]; exact sum_congr rfl fun z _ => (filter_filter_mem x z).symm

lemma codeg_self (x : V) : codeg G x x = deg G x := by simp [codeg, deg]

lemma codeg_comm (x z : V) : codeg G x z = codeg G z x := by simp [codeg, and_comm]

lemma codeg_pos {x z : V} : 0 < codeg G x z ↔ ∃ F ∈ G, x ∈ F ∧ z ∈ F := by
  simp [codeg, card_pos, Finset.Nonempty]

lemma deg_pos {x : V} : 0 < deg G x ↔ x ∈ points G := by
  simp [deg, card_pos, Finset.Nonempty, mem_points]

namespace IsBlock

lemma eq_of_mem (hG : IsBlock r G) {E F : Finset V} (hE : E ∈ G) (hF : F ∈ G) {x z : V}
    (hxz : x ≠ z) (h1 : x ∈ E) (h2 : z ∈ E) (h3 : x ∈ F) (h4 : z ∈ F) : E = F := by
  by_contra hne
  have := hG.card_inter E hE F hF hne
  exact hxz (card_le_one.1 this.le x (mem_inter.2 ⟨h1, h3⟩) z (mem_inter.2 ⟨h2, h4⟩))

lemma codeg_le_one (hG : IsBlock r G) {x z : V} (hxz : x ≠ z) : codeg G x z ≤ 1 := by
  refine card_le_one.2 fun E hE F hF => ?_
  simp only [mem_filter] at hE hF
  exact hG.eq_of_mem hE.1 hF.1 hxz hE.2.1 hE.2.2 hF.2.1 hF.2.2

/-- An edge missing `x` meets the edges through `x` in `deg x` incidences. -/
lemma sum_codeg_edge (hG : IsBlock r G) {x : V} {F : Finset V} (hF : F ∈ G) (hx : x ∉ F) :
    ∑ z ∈ F, codeg G x z = deg G x := by
  rw [sum_codeg, deg, card_eq_sum_ones]
  refine sum_congr rfl fun E hE => ?_
  rw [mem_filter] at hE
  exact hG.card_inter E hE.1 F hF (by rintro rfl; exact hx hE.2)

lemma deg_le (hG : IsBlock r G) {x : V} {F : Finset V} (hF : F ∈ G) (hx : x ∉ F) :
    deg G x ≤ r := by
  rw [← hG.sum_codeg_edge hF hx, ← hG.card_edge F hF, card_eq_sum_ones]
  exact sum_le_sum fun z hz => hG.codeg_le_one (by rintro rfl; exact hx hz)

/-- A full point shares exactly one edge with every other point. -/
lemma codeg_eq_one (hG : IsBlock r G) {x z : V} (hx : deg G x = r) (hz : z ∈ points G)
    (hxz : x ≠ z) : codeg G x z = 1 := by
  obtain ⟨F, hF, hzF⟩ := mem_points.1 hz
  refine le_antisymm (hG.codeg_le_one hxz) ?_
  by_cases hxF : x ∈ F
  · exact codeg_pos.2 ⟨F, hF, hxF, hzF⟩
  · have h1 := hG.sum_codeg_edge hF hxF
    rw [hx, ← hG.card_edge F hF, card_eq_sum_ones] at h1
    exact ((sum_eq_sum_iff_of_le fun w hw =>
      hG.codeg_le_one (by rintro rfl; exact hxF hw)).1 h1 z hzF).ge

/-- Equation (3): counting the edges where they meet `F`. -/
lemma sum_deg_edge (hG : IsBlock r G) {F : Finset V} (hF : F ∈ G) :
    ∑ x ∈ F, deg G x + 1 = #G + r := by
  rw [sum_deg, ← add_sum_erase G _ hF, inter_self, hG.card_edge F hF,
    sum_congr rfl fun E hE => hG.card_inter E (mem_of_mem_erase hE) F hF (ne_of_mem_erase hE),
    ← card_eq_sum_ones, card_erase_of_mem hF]
  have := card_pos.2 hG.nonempty
  omega

/-- Counting a point set on the edges through a full point outside it. -/
lemma sum_full_notMem (hG : IsBlock r G) {x : V} (hx : deg G x = r) {S : Finset V}
    (hS : S ⊆ points G) (hxS : x ∉ S) : ∑ F ∈ G with x ∈ F, #(F ∩ S) = #S := by
  rw [← sum_codeg, card_eq_sum_ones]
  exact sum_congr rfl fun z hz => hG.codeg_eq_one hx (hS hz) (by rintro rfl; exact hxS hz)

/-- Counting a point set on the edges through a full point of it. -/
lemma sum_full_mem (hG : IsBlock r G) {x : V} (hx : deg G x = r) {S : Finset V}
    (hS : S ⊆ points G) (hxS : x ∈ S) : ∑ F ∈ G with x ∈ F, #(F ∩ S) + 1 = #S + r := by
  rw [← sum_codeg, ← add_sum_erase S _ hxS, codeg_self, hx,
    sum_congr rfl fun z hz => hG.codeg_eq_one hx (hS (mem_of_mem_erase hz)) (ne_of_mem_erase hz).symm,
    ← card_eq_sum_ones, card_erase_of_mem hxS]
  have := card_pos.2 ⟨x, hxS⟩
  omega

/-- A point outside `S` sees at most `#S` incidences with `S`. -/
lemma sum_notMem_le (hG : IsBlock r G) {x : V} {S : Finset V} (hxS : x ∉ S) :
    ∑ F ∈ G with x ∈ F, #(F ∩ S) ≤ #S := by
  rw [← sum_codeg, card_eq_sum_ones]
  exact sum_le_sum fun z hz => hG.codeg_le_one (by rintro rfl; exact hxS hz)

/-- A block with a full point has `r² - r + 1` points. -/
lemma card_points (hG : IsBlock r G) {x : V} (hxG : x ∈ points G) (hx : deg G x = r) :
    #(points G) + r = r * r + 1 := by
  rw [← hG.sum_full_mem hx subset_rfl hxG]
  congr 1
  rw [sum_congr rfl fun F hF => by
    rw [inter_eq_left.2 (subset_points (mem_filter.1 hF).1), hG.card_edge F (mem_filter.1 hF).1],
    sum_const, smul_eq_mul]
  rw [← hx]; rfl

/-- If all edges of a block share a point, then an `h`-fold transversal has at least
`1 + (h - 1) m` points. -/
lemma star_bound (hG : IsBlock r G) (hB : ∀ F ∈ G, h ≤ #(F ∩ B)) (h1 : 1 ≤ h) {c : V}
    (hc : ∀ F ∈ G, c ∈ F) : 1 + (h - 1) * #G ≤ #B := by
  have hf : {F ∈ G | c ∈ F} = G := filter_true_of_mem hc
  have h2 : ∑ F ∈ G, #(F ∩ B.erase c) ≤ #(B.erase c) := by
    have := hG.sum_notMem_le (notMem_erase c B)
    rwa [hf] at this
  have hm := card_pos.2 hG.nonempty
  by_cases hcB : c ∈ B
  · have h3 : ∀ F ∈ G, h - 1 ≤ #(F ∩ B.erase c) := fun F hF => by
      rw [inter_erase, card_erase_of_mem (mem_inter.2 ⟨hc F hF, hcB⟩)]
      have := hB F hF
      omega
    have h4 := sum_le_sum h3
    rw [sum_const, smul_eq_mul, mul_comm] at h4
    rw [card_erase_of_mem hcB] at h2
    have := card_pos.2 ⟨c, hcB⟩
    omega
  · rw [erase_eq_of_notMem hcB] at h2
    have h4 := sum_le_sum hB
    rw [sum_const, smul_eq_mul] at h4
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
    simp only [Nat.add_sub_cancel_left]
    nlinarith

end IsBlock

/-- Every point of a minimum transversal lies on an edge that meets it in exactly `h` points. -/
lemma IsMinTransversal.exists_tight (hB : IsMinTransversal h G B) {x : V} (hx : x ∈ B) :
    ∃ F ∈ G, x ∈ F ∧ #(F ∩ B) = h := by
  by_contra! hcon
  have : IsTransversal h G (B.erase x) := by
    refine ⟨(erase_subset _ _).trans hB.1.1, fun F hF => ?_⟩
    have h1 := hB.1.2 F hF
    rw [inter_erase]
    by_cases hxF : x ∈ F
    · rw [card_erase_of_mem (mem_inter.2 ⟨hxF, hx⟩)]
      have := hcon F hF hxF
      omega
    · rwa [erase_eq_of_notMem (by simp [hxF])]
  have h2 := hB.2 _ this
  rw [card_erase_of_mem hx] at h2
  have := card_pos.2 ⟨x, hx⟩
  omega

/-! ### Relabelling -/

/-- The image of a family under an injective relabelling of the points. -/
def relabel (f : V ↪ W) (G : Finset (Finset V)) : Finset (Finset W) :=
  G.map (mapEmbedding f).toEmbedding

omit [DecidableEq V] [DecidableEq W] in
lemma mem_relabel {f : V ↪ W} {E : Finset W} : E ∈ relabel f G ↔ ∃ F ∈ G, F.map f = E := by
  simp [relabel]

omit [DecidableEq V] [DecidableEq W] in
lemma card_relabel (f : V ↪ W) : #(relabel f G) = #G := card_map _

lemma points_relabel (f : V ↪ W) : points (relabel f G) = (points G).map f := by
  ext x
  simp only [mem_points, mem_relabel, mem_map]
  constructor
  · rintro ⟨_, ⟨F, hF, rfl⟩, hx⟩
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hx
    exact ⟨a, ⟨F, hF, ha⟩, rfl⟩
  · rintro ⟨a, ⟨F, hF, ha⟩, rfl⟩
    exact ⟨_, ⟨F, hF, rfl⟩, mem_map_of_mem _ ha⟩

lemma IsBlock.relabel (hG : IsBlock r G) (f : V ↪ W) : IsBlock r (relabel f G) := by
  refine ⟨hG.nonempty.map, fun E hE => ?_, fun E hE F hF hne => ?_⟩
  · obtain ⟨F, hF, rfl⟩ := mem_relabel.1 hE
    rw [card_map, hG.card_edge F hF]
  · obtain ⟨E, hE', rfl⟩ := mem_relabel.1 hE
    obtain ⟨F, hF', rfl⟩ := mem_relabel.1 hF
    rw [← map_inter, card_map, hG.card_inter E hE' F hF' (by rintro rfl; exact hne rfl)]

lemma isTransversal_relabel (f : V ↪ W) :
    IsTransversal h (relabel f G) (B.map f) ↔ IsTransversal h G B := by
  simp only [IsTransversal, points_relabel, map_subset_map, mem_relabel, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, ← map_inter, card_map]

lemma IsMinTransversal.relabel (hB : IsMinTransversal h G B) (f : V ↪ W) :
    IsMinTransversal h (relabel f G) (B.map f) := by
  refine ⟨(isTransversal_relabel f).2 hB.1, fun C hC => ?_⟩
  obtain ⟨C, rfl⟩ : ∃ D : Finset V, D.map f = C := by
    refine ⟨{x ∈ points G | f x ∈ C}, ?_⟩
    ext y
    simp only [mem_map, mem_filter]
    refine ⟨by rintro ⟨x, hx, rfl⟩; exact hx.2, fun hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := mem_map.1 (points_relabel f ▸ hC.1 hy)
    exact ⟨x, ⟨hx, hy⟩, rfl⟩
  rw [card_map, card_map]
  exact hB.2 C ((isTransversal_relabel f).1 hC)

lemma IsBlock.of_relabel (f : V ↪ W) (hG : IsBlock r (RamaniCrownBlocks.relabel f G)) :
    IsBlock r G := by
  refine ⟨by simpa [RamaniCrownBlocks.relabel] using hG.nonempty, fun F hF => ?_,
    fun E hE F hF hne => ?_⟩
  · rw [← card_map f, hG.card_edge _ (mem_relabel.2 ⟨F, hF, rfl⟩)]
  · rw [← card_map f, map_inter, hG.card_inter _ (mem_relabel.2 ⟨E, hE, rfl⟩) _
      (mem_relabel.2 ⟨F, hF, rfl⟩) fun h => hne (map_injective f h)]

lemma IsMinTransversal.of_relabel (f : V ↪ W)
    (hB : IsMinTransversal h (RamaniCrownBlocks.relabel f G) (B.map f)) :
    IsMinTransversal h G B := by
  refine ⟨(isTransversal_relabel f).1 hB.1, fun C hC => ?_⟩
  have := hB.2 _ ((isTransversal_relabel f).2 hC)
  rwa [card_map, card_map] at this

end RamaniCrownBlocks

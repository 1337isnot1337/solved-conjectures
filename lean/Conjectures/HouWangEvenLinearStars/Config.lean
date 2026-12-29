import Conjectures.HouWangEvenLinearStars.Defs
import Conjectures.HouWangEvenLinearStars.Core
import Conjectures.HouWangSharedNeighbors.Cores

/-!
# The construction in terms of its parts

A configuration consists of the core graph on a set `S`, its parts and the vertex `c` that plays the
role of `v_*`. We translate the definition of the construction, count its members, and count the
pairs and triples among the permitted traces.
-/

open Finset

namespace HouWangEvenLinearStars

open scoped Classical
open HouWangSharedNeighbors

set_option linter.unusedSectionVars false

noncomputable section

/-- The core graph with its parts and the chosen vertex `c`. -/
structure Cfg (n l : ℕ) where
  G : SimpleGraph (Fin n)
  S : Finset (Fin n)
  z : Fin n
  c : Fin n
  P₁ : Finset (Fin n)
  P₀ : Finset (Fin n)
  Q₁ : Finset (Fin n)
  Q₀ : Finset (Fin n)
  parts : Parts G S l z P₁ P₀ Q₁ Q₀
  hc : c ∈ Q₀

namespace Cfg

variable {n l : ℕ} (C : Cfg n l)

/-- The permitted traces. -/
def Ok (Q : Finset (Fin n)) : Prop :=
  Tr C.G Q ∨ (C.z ∈ Q ∧ Q.erase C.z ⊆ C.P₀ ∪ C.Q₀ ∧ (∃ u ∈ Q, u ∈ C.P₀) ∧ (∃ v ∈ Q, v ∈ C.Q₀) ∧
    (C.c ∈ Q ∨ C.P₀ ⊆ Q))

/-- The members of the construction, with all sets meeting `W` added. -/
def fam (r : ℕ) (W : Finset (Fin n)) : Family n :=
  (univ.powersetCard r).filter fun X => ¬ Disjoint X W ∨ C.Ok (X ∩ C.S)

/-- The members off `W`. -/
def off (r : ℕ) (W : Finset (Fin n)) : Family n :=
  (univ.powersetCard r).filter fun X => Disjoint X W ∧ C.Ok (X ∩ C.S)

lemma P₀_sub : C.P₀ ⊆ C.S := fun _ h => (C.parts.cover _).mpr (Or.inr (Or.inl (Or.inr h)))
lemma Q₀_sub : C.Q₀ ⊆ C.S := fun _ h => (C.parts.cover _).mpr (Or.inr (Or.inr (Or.inr h)))
lemma z_mem : C.z ∈ C.S := (C.parts.cover _).mpr (Or.inl rfl)

lemma Ok.sub {Q : Finset (Fin n)} (h : C.Ok Q) : Q ⊆ C.S := by
  intro x hx
  rcases h with h | h
  · obtain ⟨y, -, h⟩ := h.2 x hx; exact C.parts.sup _ _ h
  · by_cases e : x = C.z
    · exact e ▸ C.z_mem
    · exact (mem_union.mp (h.2.1 (mem_erase.mpr ⟨e, hx⟩))).elim (C.P₀_sub ·) (C.Q₀_sub ·)

lemma P₀_ne {u : Fin n} (hu : u ∈ C.P₀) : u ≠ C.z :=
  fun e => C.parts.zP (e ▸ mem_union_right _ hu)
lemma Q₀_ne {u : Fin n} (hu : u ∈ C.Q₀) : u ≠ C.z :=
  fun e => C.parts.zQ (e ▸ mem_union_right _ hu)

lemma Ok.two_le {Q : Finset (Fin n)} (h : C.Ok Q) : 2 ≤ Q.card := by
  rcases h with h | ⟨hz, -, ⟨u, hu, hu'⟩, -⟩
  · exact h.two_le
  · rw [← card_pair (C.P₀_ne hu')]
    exact card_le_card (insert_subset hu (singleton_subset_iff.mpr hz))

/-- The size of the core. -/
lemma card_S : C.S.card = 4 * l + 3 := by
  have h : C.S = insert C.z ((C.P₁ ∪ C.P₀) ∪ (C.Q₁ ∪ C.Q₀)) := by
    ext v; simp only [mem_insert, mem_union]; exact C.parts.cover v
  rw [h, card_insert_of_notMem fun h => (mem_union.mp h).elim C.parts.zP C.parts.zQ,
    card_union_of_disjoint C.parts.dPQ, card_union_of_disjoint C.parts.dP,
    card_union_of_disjoint C.parts.dQ, C.parts.cP₁, C.parts.cP₀, C.parts.cQ₁, C.parts.cQ₀]
  omega

lemma nb_z : nb C.G C.z = C.P₁ ∪ C.Q₁ := by
  ext v; rw [mem_nb, C.parts.zadj, mem_union]

lemma deg_z : (nb C.G C.z).card = 2 * l := by
  rw [C.nb_z, card_union_of_disjoint, C.parts.cP₁, C.parts.cQ₁]
  · omega
  · exact disjoint_of_subset_left subset_union_left
      (disjoint_of_subset_right subset_union_left C.parts.dPQ)

/-- The degrees on the first side. -/
lemma _root_.HouWangEvenLinearStars.Parts.deg {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {z : Fin n} {P₁ P₀ Q₁ Q₀ : Finset (Fin n)} (D : Parts G S l z P₁ P₀ Q₁ Q₀) {u : Fin n}
    (hu : u ∈ P₁ ∪ P₀) : (nb G u).card = 2 * l + 1 := by
  have hside : ∀ {v}, G.Adj u v → v = z ∨ v ∈ Q₁ ∪ Q₀ := by
    intro v h
    rcases (D.cover v).mp (D.sup _ _ h.symm) with h' | h' | h'
    exacts [Or.inl h', absurd h (D.indP u hu v (mem_union.mpr h')), Or.inr (mem_union.mpr h')]
  have cQ : (Q₁ ∪ Q₀).card = 2 * l + 1 := by
    rw [card_union_of_disjoint D.dQ, D.cQ₁, D.cQ₀]; omega
  rcases mem_union.mp hu with h | h
  · obtain ⟨v, hv, h1, h2⟩ := D.misP u h
    have hvQ : v ∈ Q₁ ∪ Q₀ := mem_union_left _ hv
    have : nb G u = insert z ((Q₁ ∪ Q₀).erase v) := by
      ext w; rw [mem_nb, mem_insert, mem_erase]
      constructor
      · intro hw
        exact (hside hw).imp id fun h => ⟨fun e => h1 (e ▸ hw), h⟩
      · rintro (rfl | ⟨h3, h4⟩)
        · exact ((D.zadj u).mpr (Or.inl h)).symm
        · by_contra h5
          rcases mem_union.mp h4 with h4 | h4
          exacts [h3 (h2 w h4 h5), h5 (D.comQ u hu w h4)]
    rw [this, card_insert_of_notMem fun h => D.zQ (mem_of_mem_erase h), card_erase_of_mem hvQ, cQ]
    omega
  · have : nb G u = Q₁ ∪ Q₀ := by
      ext w; rw [mem_nb]
      refine ⟨fun hw => (hside hw).resolve_left ?_, D.comP u h w⟩
      rintro rfl
      rcases (D.zadj u).mp hw.symm with h' | h'
      · exact disjoint_left.mp D.dP h' h
      · exact disjoint_left.mp D.dPQ hu (mem_union_left _ h')
    rw [this, cQ]

lemma deg {u : Fin n} (hu : u ∈ C.S) (hz : u ≠ C.z) : (nb C.G u).card = 2 * l + 1 := by
  rcases (C.parts.cover u).mp hu with h | h | h
  exacts [absurd h hz, C.parts.deg (mem_union.mpr h), C.parts.swap.deg (mem_union.mpr h)]

lemma deg_le (u : Fin n) : (nb C.G u).card ≤ 2 * l + 1 := by
  by_cases hu : u ∈ C.S
  · by_cases hz : u = C.z
    · rw [hz, C.deg_z]; omega
    · exact (C.deg hu hz).le
  · have : nb C.G u = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv =>
      hu (C.parts.sup _ _ (mem_nb.mp hv))
    rw [this]; simp

lemma sum_S (f : ℕ → ℕ) (hf : f 0 = 0) :
    ∑ v, f (nb C.G v).card = (4 * l + 2) * f (2 * l + 1) + f (2 * l) := by
  rw [← sum_subset (subset_univ C.S) fun v _ hv => ?_, ← sum_erase_add _ _ C.z_mem, C.deg_z,
    sum_congr rfl fun v hv => by rw [C.deg (mem_of_mem_erase hv) (ne_of_mem_erase hv)], sum_const,
    smul_eq_mul, card_erase_of_mem C.z_mem, C.card_S]
  · rfl
  · have : nb C.G v = ∅ := eq_empty_iff_forall_notMem.mpr fun w hw =>
      hv (C.parts.sup _ _ (mem_nb.mp hw))
    rw [this]; exact hf

/-- The core graph has `(2l + 1)² + l = k² - 3k / 2` edges. -/
lemma edges : (prs C.G).card = (2 * l + 1) * (2 * l + 1) + l := by
  have h1 := handshake C.G
  have h2 := C.sum_S id rfl
  simp only [id] at h2
  rw [h2] at h1
  nlinarith

lemma matching (hn : 4 * l + 2 ≤ n) : HasMatching C.G (2 * l + 1) :=
  matching_of_edges C.deg_le (by rw [Fintype.card_fin]; omega) C.edges.ge

/-- All triangles pass through `z`. -/
lemma tri_le : (tri C.G).card ≤ l * (l - 1) := by
  have D := C.parts
  have hz : ∀ P ∈ tri C.G, C.z ∈ P := by
    intro P hP
    obtain ⟨h3, had⟩ := mem_tri.mp hP
    by_contra hz
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp h3
    have e1 := had a (by simp) b (by simp) hab
    have e2 := had a (by simp) c (by simp) hac
    have e3 := had b (by simp) c (by simp) hbc
    have side : ∀ {x y}, C.G.Adj x y → x ∈ ({a, b, c} : Finset (Fin n)) →
        x ∈ C.P₁ ∪ C.P₀ ∨ x ∈ C.Q₁ ∪ C.Q₀ := fun h hx => by
      rcases (D.cover _).mp (D.sup _ _ h) with h' | h' | h'
      exacts [absurd (h' ▸ hx) hz, Or.inl (mem_union.mpr h'), Or.inr (mem_union.mpr h')]
    have s1 := side e1 (by simp)
    have s2 := side e3 (by simp)
    have s3 := side e2.symm (by simp)
    have := D.indP; have := D.indQ
    rcases s1 with s1 | s1 <;> rcases s2 with s2 | s2
    · exact D.indP _ s1 _ s2 e1
    · rcases s3 with s3 | s3
      exacts [D.indP _ s1 _ s3 e2, D.indQ _ s2 _ s3 e3]
    · rcases s3 with s3 | s3
      exacts [D.indP _ s2 _ s3 e3, D.indQ _ s1 _ s3 e2]
    · exact D.indQ _ s1 _ s2 e1
  have h1 : (tri C.G).card ≤ (prsIn C.G (nb C.G C.z)).card := by
    refine card_le_card_of_injOn (fun P => P.erase C.z) (fun P hP => ?_) fun P hP Q hQ h => ?_
    · obtain ⟨h3, had⟩ := mem_tri.mp hP
      have hzP := hz P hP
      obtain ⟨a, b, hab, he⟩ := card_eq_two.mp (show (P.erase C.z).card = 2 by
        rw [card_erase_of_mem hzP, h3])
      have ha : a ∈ P.erase C.z := by rw [he]; simp
      have hb : b ∈ P.erase C.z := by rw [he]; simp
      exact mem_filter.mpr ⟨mem_prs.mpr ⟨a, b, had a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
        hab, he⟩, fun x hx => mem_nb.mpr (had _ hzP x (mem_of_mem_erase hx) (ne_of_mem_erase hx).symm)⟩
    · rw [← insert_erase (hz P hP), ← insert_erase (hz Q hQ)]
      exact congrArg (insert C.z) h
  have h2 := handshakeIn C.G (nb C.G C.z)
  have key : ∀ {P₁ P₀ Q₁ Q₀ : Finset (Fin n)}, Parts C.G C.S l C.z P₁ P₀ Q₁ Q₀ →
      ∀ x ∈ P₁, (nbIn C.G (P₁ ∪ Q₁) x).card ≤ l - 1 := by
    intro P₁ P₀ Q₁ Q₀ D x hx
    obtain ⟨v, hv, h3, -⟩ := D.misP x hx
    have h4 := card_erase_of_mem hv
    rw [D.cQ₁] at h4
    refine (card_le_card fun y hy => ?_).trans h4.le
    obtain ⟨hy, h⟩ := mem_filter.mp hy
    refine mem_erase.mpr ⟨fun e => h3 (e ▸ h), (mem_union.mp hy).resolve_left fun hy =>
      D.indP x (mem_union_left _ hx) y (mem_union_left _ hy) h⟩
  have h3 : ∑ v ∈ nb C.G C.z, (nbIn C.G (nb C.G C.z) v).card ≤ 2 * l * (l - 1) := by
    rw [← C.deg_z, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun v hv => ?_
    rw [C.nb_z] at hv ⊢
    rcases mem_union.mp hv with hv | hv
    · exact key D v hv
    · rw [union_comm]; exact key D.swap v hv
  have : 2 * l * (l - 1) = 2 * (l * (l - 1)) := by ring
  omega

/-- The permitted traces with three points. -/
def ok3 : Finset (Finset (Fin n)) := univ.filter fun Q => Q.card = 3 ∧ C.Ok Q

lemma extra_mem {u : Fin n} (hu : u ∈ C.P₀) : ({C.z, C.c, u} : Finset (Fin n)) ∈ C.ok3 := by
  have h1 := C.P₀_ne hu
  have h2 := C.Q₀_ne C.hc
  have h3 : C.c ≠ u := fun e => disjoint_left.mp C.parts.dPQ (mem_union_right _ hu)
    (mem_union_right _ (e ▸ C.hc))
  refine mem_filter.mpr ⟨mem_univ _, card_eq_three.mpr ⟨_, _, _, h2.symm, h1.symm, h3, rfl⟩,
    Or.inr ⟨by simp, fun x hx => ?_, ⟨u, by simp, hu⟩, ⟨C.c, by simp, C.hc⟩, Or.inl (by simp)⟩⟩
  obtain ⟨hx, hx'⟩ := mem_erase.mp hx
  simp only [mem_insert, mem_singleton] at hx'
  rcases hx' with rfl | rfl | rfl
  exacts [absurd rfl hx, mem_union_right _ C.hc, mem_union_left _ hu]

lemma z_iso {u : Fin n} (hu : u ∈ C.P₀ ∪ C.Q₀) : ¬ C.G.Adj C.z u := fun h => by
  have D := C.parts
  rcases (D.zadj u).mp h with h' | h' <;> rcases mem_union.mp hu with hu | hu
  · exact disjoint_left.mp D.dP h' hu
  · exact disjoint_left.mp D.dPQ (mem_union_left _ h') (mem_union_right _ hu)
  · exact disjoint_left.mp D.dPQ (mem_union_right _ hu) (mem_union_left _ h')
  · exact disjoint_left.mp D.dQ h' hu

lemma ok3_card (hl : 1 ≤ l) : bb l ≤ C.ok3.card := by
  have h1 : tr3 C.G ∪ C.P₀.image (fun u => {C.z, C.c, u}) ⊆ C.ok3 := by
    refine union_subset (fun Q hQ => ?_) fun Q hQ => ?_
    · obtain ⟨-, h3, hT⟩ := mem_filter.mp hQ
      exact mem_filter.mpr ⟨mem_univ _, h3, Or.inl hT⟩
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp hQ
      exact C.extra_mem hu
  have h2 : Disjoint (tr3 C.G) (C.P₀.image (fun u => {C.z, C.c, u})) := by
    rw [disjoint_left]; intro Q hQ hQ'
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hQ'
    obtain ⟨y, hy, h⟩ := (mem_filter.mp hQ).2.2.2 C.z (by simp)
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    exacts [h.ne rfl, C.z_iso (mem_union_right _ C.hc) h, C.z_iso (mem_union_left _ hu) h]
  have h3 := card_le_card h1
  rw [card_union_of_disjoint h2, card_image_of_injOn, C.parts.cP₀] at h3
  · have h4 := sum_choose_deg C.G
    rw [C.sum_S (fun d => d.choose 2) rfl, Nat.choose_two_right, Nat.choose_two_right] at h4
    have h5 := C.tri_le
    obtain ⟨p, rfl⟩ : ∃ p, l = p + 1 := ⟨l - 1, by omega⟩
    rw [Nat.add_sub_cancel] at h5
    have e1 : (2 * (p + 1) + 1) * (2 * (p + 1) + 1 - 1) / 2 = (2 * p + 3) * (p + 1) := by
      rw [show (2 * (p + 1) + 1) * (2 * (p + 1) + 1 - 1) = (2 * p + 3) * (p + 1) * 2 by
        rw [Nat.add_sub_cancel]; ring, Nat.mul_div_cancel _ (by omega)]
    have e2 : 2 * (p + 1) * (2 * (p + 1) - 1) / 2 = (p + 1) * (2 * p + 1) := by
      rw [show 2 * (p + 1) * (2 * (p + 1) - 1) = (p + 1) * (2 * p + 1) * 2 by
        rw [show 2 * (p + 1) - 1 = 2 * p + 1 by omega]; ring, Nat.mul_div_cancel _ (by omega)]
    rw [e1, e2] at h4
    unfold bb
    nlinarith
  · intro u hu v hv h
    have : u ∈ ({C.z, C.c, v} : Finset (Fin n)) := by
      rw [← show ({C.z, C.c, u} : Finset (Fin n)) = {C.z, C.c, v} from h]; simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with e | e | e
    · exact absurd e (C.P₀_ne hu)
    · exact absurd (mem_union_right _ (e ▸ C.hc)) (disjoint_left.mp C.parts.dPQ (mem_union_right _ hu))
    · exact e

/-! ### Sizes -/

/-- The traces of `r`-sets. -/
def oks (r : ℕ) : Finset (Finset (Fin n)) := C.S.powerset.filter fun Q => C.Ok Q ∧ Q.card ≤ r

lemma off_card {r : ℕ} {W : Finset (Fin n)} (hWS : Disjoint W C.S) :
    (C.off r W).card = ∑ Q ∈ C.oks r, (n - W.card - (4 * l + 3)).choose (r - Q.card) := by
  have h := card_traces (W ∪ C.S) (C.oks r) (r := r) (fun I hI => by
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp hI
    exact ⟨(mem_powerset.mp h1).trans subset_union_right, h3⟩)
  rw [card_union_of_disjoint hWS, Fintype.card_fin, ← Nat.sub_sub, C.card_S] at h
  rw [← h]
  congr 1; ext X
  simp only [off, mem_filter, oks, mem_powerset]
  refine and_congr_right fun hX => ?_
  have hc := (mem_powersetCard.mp hX).2
  constructor
  · rintro ⟨h1, h2⟩
    have : X ∩ (W ∪ C.S) = X ∩ C.S := by
      rw [inter_union_distrib_left, disjoint_iff_inter_eq_empty.mp h1, empty_union]
    rw [this]; exact ⟨inter_subset_right, h2, hc ▸ card_le_card inter_subset_left⟩
  · rintro ⟨h1, h2, -⟩
    have hd : Disjoint X W := disjoint_left.mpr fun z hz hz' =>
      disjoint_left.mp hWS hz' (h1 (mem_inter.mpr ⟨hz, mem_union_left _ hz'⟩))
    refine ⟨hd, ?_⟩
    rwa [inter_union_distrib_left, disjoint_iff_inter_eq_empty.mp hd, empty_union] at h2

/-- The two leading terms. -/
lemma off_ge {r x : ℕ} (hr : 4 ≤ r) (hl : 1 ≤ l) :
    ((2 * l + 1) * (2 * l + 1) + l) * x.choose (r - 2) + bb l * x.choose (r - 3) ≤
      ∑ Q ∈ C.oks r, x.choose (r - Q.card) := by
  have h1 : prs C.G ∪ C.ok3 ⊆ C.oks r := by
    refine union_subset (fun Q hQ => ?_) fun Q hQ => ?_
    · obtain ⟨h2, hT⟩ := tr_card_two.mpr hQ
      have hO : C.Ok Q := Or.inl hT
      exact mem_filter.mpr ⟨mem_powerset.mpr hO.sub, hO, by omega⟩
    · obtain ⟨-, h3, hO⟩ := mem_filter.mp hQ
      exact mem_filter.mpr ⟨mem_powerset.mpr hO.sub, hO, by omega⟩
  refine le_trans ?_ (sum_le_sum_of_subset h1)
  rw [sum_union, sum_congr rfl fun Q hQ => by rw [prs_card_two hQ], sum_const, C.edges, smul_eq_mul,
    sum_congr rfl fun Q hQ => by rw [(mem_filter.mp hQ).2.1], sum_const, smul_eq_mul]
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (C.ok3_card hl)) _
  · rw [disjoint_left]; intro Q h h'
    have := prs_card_two h
    have := (mem_filter.mp h').2.1
    omega

/-! ### The definition through the core graph -/

/-- `u` identifies the core graph on `Fin (4l + 3)` with the configuration. -/
structure Fits (u : Fin (4 * l + 3) ↪ Fin n) : Prop where
  im : univ.image u = C.S
  adj : ∀ i j, C.G.Adj (u i) (u j) ↔ Core (2 * l + 2) false i.val j.val
  z : ∀ i, u i = C.z ↔ i.val = 4 * l + 2
  c : ∀ i, u i = C.c ↔ i.val = 4 * l + 1
  P₀ : ∀ i, u i ∈ C.P₀ ↔ l ≤ i.val ∧ i.val < 2 * l + 1
  Q₀ : ∀ i, u i ∈ C.Q₀ ↔ 3 * l + 1 ≤ i.val ∧ i.val < 4 * l + 2

lemma exists_fits : ∃ u, C.Fits u := by
  obtain ⟨u, h1, h2, h3, h4, h5, h6⟩ := C.parts.embed C.hc
  exact ⟨u, h1, h2, h3, h4, h5, h6⟩

variable {C}

lemma Fits.ok_iff {u : Fin (4 * l + 3) ↪ Fin n} (hu : C.Fits u) (Q : Finset (Fin (4 * l + 3))) :
    C.Ok (Q.image u) ↔ Allowed (2 * l + 2) Q := by
  have h1 : 2 * l + 2 - 1 = 2 * l + 1 := by omega
  have h2 : (2 * l + 1) / 2 = l := by omega
  have e1 : 2 * (2 * l + 1) = 4 * l + 2 := by ring
  have e2 : 2 * l + 1 + l = 3 * l + 1 := by ring
  simp only [Allowed, h1, h2, e1, e2]
  refine or_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (or_congr ?_ ?_)))))
  · simp only [Tr, image_nonempty, mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, exists_exists_and_eq_and, hu.adj]
  · simp only [mem_image, hu.z]
  · simp only [subset_iff, mem_erase, mem_image, mem_union]
    constructor
    · intro h i hi
      by_cases hz : u i = C.z
      · exact Or.inl ((hu.z i).mp hz)
      · exact Or.inr ((h ⟨hz, i, hi, rfl⟩).imp (hu.P₀ i).mp (hu.Q₀ i).mp)
    · rintro h _ ⟨hz, i, hi, rfl⟩
      exact ((h i hi).resolve_left fun e => hz ((hu.z i).mpr e)).imp (hu.P₀ i).mpr (hu.Q₀ i).mpr
  · simp only [mem_image, exists_exists_and_eq_and, hu.P₀]
  · simp only [mem_image, exists_exists_and_eq_and, hu.Q₀]
  · simp only [mem_image, hu.c, show 4 * l + 2 - 1 = 4 * l + 1 by omega]
  · constructor
    · intro h i h3 h4
      obtain ⟨j, hj, e⟩ := mem_image.mp (h ((hu.P₀ i).mpr ⟨h3, h4⟩))
      rwa [← u.injective e]
    · intro h x hx
      have hxS := C.P₀_sub hx
      rw [← hu.im] at hxS
      obtain ⟨i, -, rfl⟩ := mem_image.mp hxS
      obtain ⟨h3, h4⟩ := (hu.P₀ i).mp hx
      exact mem_image_of_mem _ (h i h3 h4)

lemma Fits.ok_inter {u : Fin (4 * l + 3) ↪ Fin n} (hu : C.Fits u) (X : Finset (Fin n)) :
    C.Ok (X ∩ C.S) ↔ Allowed (2 * l + 2) (univ.filter fun i => u i ∈ X) := by
  rw [← hu.ok_iff]
  have : X ∩ C.S = (univ.filter fun i => u i ∈ X).image u := by
    rw [← hu.im]
    ext z; simp only [mem_inter, mem_image, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨h, i, rfl⟩; exact ⟨i, h, rfl⟩
    · rintro ⟨i, h, rfl⟩; exact ⟨h, i, rfl⟩
  rw [this]

variable (C)

/-- The size of the part off `W` is `c_r(n - |W|)`. -/
lemma off_card_core {r : ℕ} {W : Finset (Fin n)} (hWS : Disjoint W C.S) :
    (C.off r W).card = coreSize r (2 * l + 2) (n - W.card) := by
  obtain ⟨u, hu⟩ := C.exists_fits
  rw [C.off_card hWS]
  have key : ∀ h, h = 4 * l + 3 → ∑ Q ∈ C.oks r, (n - W.card - (4 * l + 3)).choose (r - Q.card) =
      ∑ Q ∈ (univ : Finset (Finset (Fin h))).filter (fun Q => Allowed (2 * l + 2) Q ∧ Q.card ≤ r),
        (n - W.card - h).choose (r - Q.card) := by
    rintro _ rfl
    have h1 : C.oks r = ((univ : Finset (Finset (Fin (4 * l + 3)))).filter
        (fun Q => Allowed (2 * l + 2) Q ∧ Q.card ≤ r)).image (image u) := by
      ext I
      simp only [oks, mem_filter, mem_powerset, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2, h3⟩
        rw [← hu.im] at h1
        obtain ⟨I', -, rfl⟩ := subset_image_iff.mp h1
        rw [card_image_of_injective _ u.injective] at h3
        exact ⟨I', ⟨(hu.ok_iff I').mp h2, h3⟩, rfl⟩
      · rintro ⟨I', ⟨h2, h3⟩, rfl⟩
        exact ⟨hu.im ▸ image_subset_image (subset_univ _), (hu.ok_iff I').mpr h2,
          by rwa [card_image_of_injective _ u.injective]⟩
    rw [h1, sum_image fun I _ I' _ h => image_injective u.injective h]
    exact sum_congr rfl fun I _ => by rw [card_image_of_injective _ u.injective]
  exact key _ (by omega)

/-- The core graph on the image of `u` as a configuration. -/
lemma exists_of_embedding (hl : 1 ≤ l) (u : Fin (4 * l + 3) ↪ Fin n) :
    ∃ C : Cfg n l, C.Fits u := by
  let rg : ℕ → ℕ → Finset (Fin n) := fun a b =>
    (univ.filter fun i : Fin (4 * l + 3) => a ≤ i.val ∧ i.val < b).image u
  have mrg : ∀ {a b i}, u i ∈ rg a b ↔ a ≤ i.val ∧ i.val < b := fun {a b i} => by
    simp only [rg, mem_image, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨j, h, e⟩ => u.injective e ▸ h, fun h => ⟨i, h, rfl⟩⟩
  have mrg' : ∀ {a b x}, x ∈ rg a b → ∃ i, u i = x ∧ a ≤ i.val ∧ i.val < b := fun {a b x} h => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    exact ⟨i, rfl, (mem_filter.mp hi).2⟩
  have crg : ∀ a b, b ≤ 4 * l + 3 → (rg a b).card = b - a := by
    intro a b hb
    rw [card_image_of_injective _ u.injective, ← Nat.card_Ico, ← card_image_of_injective
      (univ.filter fun i : Fin (4 * l + 3) => a ≤ i.val ∧ i.val < b) Fin.val_injective]
    congr 1; ext i
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_Ico]
    exact ⟨fun ⟨j, h, e⟩ => e ▸ h, fun h => ⟨⟨i, by omega⟩, h, rfl⟩⟩
  let G := img u (coreGr (2 * l + 2) false (4 * l + 3))
  have hG : ∀ i j, G.Adj (u i) (u j) ↔ Core (2 * l + 2) false i.val j.val := fun i j => img_adj
  have hdis : ∀ {a b a' b'}, b ≤ a' → Disjoint (rg a b) (rg a' b') := fun h => by
    rw [disjoint_left]; intro x hx hx'
    obtain ⟨i, rfl, hi⟩ := mrg' hx
    have := mrg.mp hx'; omega
  have side1 : rg 0 l ∪ rg l (2 * l + 1) = rg 0 (2 * l + 1) := by
    ext x; rw [mem_union]
    constructor
    · rintro (h | h) <;> obtain ⟨i, rfl, hi⟩ := mrg' h <;> exact mrg.mpr (by omega)
    · intro h; obtain ⟨i, rfl, hi⟩ := mrg' h
      by_cases h : i.val < l
      exacts [Or.inl (mrg.mpr (by omega)), Or.inr (mrg.mpr (by omega))]
  have side2 : rg (2 * l + 1) (3 * l + 1) ∪ rg (3 * l + 1) (4 * l + 2) =
      rg (2 * l + 1) (4 * l + 2) := by
    ext x; rw [mem_union]
    constructor
    · rintro (h | h) <;> obtain ⟨i, rfl, hi⟩ := mrg' h <;> exact mrg.mpr (by omega)
    · intro h; obtain ⟨i, rfl, hi⟩ := mrg' h
      by_cases h : i.val < 3 * l + 1
      exacts [Or.inl (mrg.mpr (by omega)), Or.inr (mrg.mpr (by omega))]
  have D : Parts G (univ.image u) l (u ⟨4 * l + 2, by omega⟩) (rg 0 l) (rg l (2 * l + 1))
      (rg (2 * l + 1) (3 * l + 1)) (rg (3 * l + 1) (4 * l + 2)) := by
    refine ⟨by rw [crg _ _ (by omega)]; omega, by rw [crg _ _ (by omega)]; omega,
      by rw [crg _ _ (by omega)]; omega, by rw [crg _ _ (by omega)]; omega, fun v => ?_,
      fun v => ?_, ?_, ?_, fun x hx y hy => ?_, ?_, fun x hx => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_,
      hdis le_rfl, hdis le_rfl⟩
    · constructor
      · intro h; obtain ⟨i, -, rfl⟩ := mem_image.mp h
        rw [u.injective.eq_iff, Fin.ext_iff, mrg, mrg, mrg, mrg]
        show i.val = 4 * l + 2 ∨ _
        omega
      · rintro (rfl | (h | h) | (h | h))
        · exact mem_image_of_mem _ (mem_univ _)
        all_goals obtain ⟨i, rfl, -⟩ := mrg' h; exact mem_image_of_mem _ (mem_univ _)
    · constructor
      · rintro ⟨i, j, h, e, rfl⟩
        obtain rfl := u.injective e
        have : Core (2 * l + 2) false (4 * l + 2) j.val := h
        rw [mrg, mrg]; rw [core_iff] at this; omega
      · rintro (h | h) <;> obtain ⟨i, rfl, hi⟩ := mrg' h <;>
          exact (hG _ _).mpr (core_iff.mpr (by simp only [true_and]; omega))
    · rw [side1]; intro x hx y hy
      obtain ⟨i, rfl, hi⟩ := mrg' hx; obtain ⟨j, rfl, hj⟩ := mrg' hy
      rw [hG, core_iff]; omega
    · rw [side2]; intro x hx y hy
      obtain ⟨i, rfl, hi⟩ := mrg' hx; obtain ⟨j, rfl, hj⟩ := mrg' hy
      rw [hG, core_iff]; omega
    · rw [side2] at hy
      obtain ⟨i, rfl, hi⟩ := mrg' hx; obtain ⟨j, rfl, hj⟩ := mrg' hy
      rw [hG, core_iff]; omega
    · rw [side1]; intro x hx y hy
      obtain ⟨i, rfl, hi⟩ := mrg' hx; obtain ⟨j, rfl, hj⟩ := mrg' hy
      rw [hG, core_iff]; omega
    · obtain ⟨i, rfl, hi⟩ := mrg' hx
      refine ⟨u ⟨2 * l + 1 + i.val, by omega⟩, mrg.mpr (by simp only; omega), ?_, fun y hy h => ?_⟩
      · rw [hG, core_iff]; simp only [and_true]; omega
      · obtain ⟨j, rfl, hj⟩ := mrg' hy
        rw [hG, core_iff] at h
        congr 1; apply Fin.ext; simp only; omega
    · obtain ⟨i, rfl, hi⟩ := mrg' hx
      refine ⟨u ⟨i.val - (2 * l + 1), by omega⟩, mrg.mpr (by simp only; omega), ?_, fun y hy h => ?_⟩
      · rw [hG, core_iff]; simp only; omega
      · obtain ⟨j, rfl, hj⟩ := mrg' hy
        rw [hG, core_iff] at h
        congr 1; apply Fin.ext; simp only; omega
    · rintro x y ⟨i, j, -, rfl, -⟩; exact mem_image_of_mem _ (mem_univ _)
    · rw [side1, mrg]; simp only; omega
    · rw [side2, mrg]; simp only; omega
    · rw [side1, side2]; exact hdis le_rfl
  refine ⟨⟨G, _, _, u ⟨4 * l + 1, by omega⟩, _, _, _, _, D, mrg.mpr (by simp only; omega)⟩, rfl, hG,
    fun i => ?_, fun i => ?_, fun i => mrg, fun i => mrg⟩
  · rw [u.injective.eq_iff, Fin.ext_iff]
  · rw [u.injective.eq_iff, Fin.ext_iff]

end Cfg

end

end HouWangEvenLinearStars

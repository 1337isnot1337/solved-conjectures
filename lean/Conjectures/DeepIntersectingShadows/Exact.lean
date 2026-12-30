import Conjectures.DeepIntersectingShadows.Close
import Conjectures.IntersectingFamilyDegree.Shadow

/-!
# Removing the last discrepancies

A nonempty sparse family between the middle levels has a larger shadow, so an optimal family that is
close to a family on finitely many coordinates agrees with it on the lower level.
-/

open Finset

namespace DeepIntersectingShadows

/-- A sparse family of `w`-sets has at least as many subsets of size `u`, and more if it is not
empty. -/
lemma sparse_shadow {E : Finset ℕ} {𝒜 ℬ : Finset (Finset ℕ)} {w x u : ℕ}
    (h𝒜 : 𝒜 ⊆ powersetCard w E) (hx : #𝒜 ≤ x.choose w ∨ #ℬ ≤ x.choose w) (hwx : w ≤ x)
    (hxE : x ≤ #E) (hu : u < w) (hux : x < u + w) (hB : ∀ A ∈ 𝒜, ∀ B ⊆ A, #B = u → B ∈ ℬ) :
    #𝒜 ≤ #ℬ ∧ (𝒜.Nonempty → #𝒜 < #ℬ) := by
  have h1 : x.choose w < x.choose u := by
    have h2 : ch x w < ch x u := by
      have h3 := ch_mul x (w : ℤ)
      have h4 : ch x (w - 1) ≤ ch x u := ch_anti (by omega) (by omega)
      have h5 : 0 < ch x (w - 1) := ch_pos (by omega) (by omega)
      have h6 : 0 < ch x w := ch_pos (by omega) (by omega)
      refine lt_of_lt_of_le ?_ h4
      refine lt_of_mul_lt_mul_left (a := (w : ℤ)) ?_ (by omega)
      rw [h3]
      exact mul_lt_mul_of_pos_right (by omega) h5
    rw [ch_natCast, ch_natCast] at h2
    exact_mod_cast h2
  have p : 0 < x.choose w := Nat.choose_pos hwx
  have key : ∀ 𝒞 ⊆ 𝒜, #𝒞 ≤ x.choose w → #𝒞 * x.choose u ≤ #ℬ * x.choose w := fun 𝒞 hC h =>
    IntersectingFamilyDegree.shadow_ratio (hC.trans h𝒜) h hwx hxE hu.le
      fun A hA => hB A (hC hA)
  have h2 : #𝒜 ≤ x.choose w := by
    by_contra h
    obtain ⟨𝒞, hC, hCc⟩ := exists_subset_card_eq (not_le.1 h).le
    have h3 := key 𝒞 hC hCc.le
    rw [hCc, mul_comm] at h3
    have h4 := Nat.le_of_mul_le_mul_right h3 p
    have := hx.resolve_left h
    omega
  have h3 := key 𝒜 Subset.rfl h2
  have h4 : 𝒜.Nonempty → #𝒜 < #ℬ := fun h => by
    have h5 := Nat.mul_lt_mul_of_pos_left h1 (card_pos.2 h)
    exact Nat.lt_of_mul_lt_mul_right (h5.trans_le h3)
  refine ⟨?_, h4⟩
  rcases 𝒜.eq_empty_or_nonempty with h | h
  · simp [h]
  · exact (h4 h).le

/-- The section of a family at a trace. -/
def sect (n m d : ℕ) (F : Finset (Finset ℕ)) (X : Finset ℕ) : Finset (Finset ℕ) :=
  (powersetCard d (range n \ range m)).filter fun Y => X ∪ Y ∈ F

lemma mem_sect {n m d : ℕ} {F : Finset (Finset ℕ)} {X Y : Finset ℕ} :
    Y ∈ sect n m d F X ↔ (Y ⊆ range n \ range m ∧ #Y = d) ∧ X ∪ Y ∈ F := by
  rw [sect, mem_filter, mem_powersetCard]

lemma card_union_trace {n m : ℕ} {X Y : Finset ℕ} (hX : X ⊆ range m)
    (hY : Y ⊆ range n \ range m) : #(X ∪ Y) = #X + #Y ∧ (X ∪ Y) ∩ range m = X := by
  have hd : Disjoint X Y := disjoint_left.2 fun x h1 h2 => (mem_sdiff.1 (hY h2)).2 (hX h1)
  refine ⟨card_union_of_disjoint hd, ?_⟩
  rw [union_inter_distrib_right, inter_eq_left.2 hX, union_eq_left]
  intro x hx
  rw [mem_inter] at hx
  exact absurd hx.2 (mem_sdiff.1 (hY hx.1)).2

lemma phi_lvl {n m j : ℕ} {F : Finset (Finset ℕ)} (hF : ∀ S ∈ F, S ⊆ range n) {X : Finset ℕ}
    (hX : X ⊆ range m) (hj : #X ≤ j) : phi (lvl j F) m X = #(sect n m (j - #X) F X) := by
  rw [phi]
  refine card_nbij' (fun S => S \ range m) (fun Y => X ∪ Y) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [coe_filter, mem_lvl, Set.mem_ofPred_eq] at hS
    refine mem_coe.2 (mem_sect.2 ⟨⟨sdiff_subset_sdiff (hF S hS.1.1) Subset.rfl, ?_⟩, ?_⟩)
    · have := card_sdiff_add_card_inter S (range m)
      rw [hS.2, hS.1.2] at this
      simp only; omega
    · rw [← hS.2, union_comm, sdiff_union_inter]; exact hS.1.1
  · intro Y hY
    obtain ⟨⟨h1, h2⟩, h3⟩ := mem_sect.1 (mem_coe.1 hY)
    obtain ⟨h4, h5⟩ := card_union_trace hX h1
    refine mem_coe.2 (mem_filter.2 ⟨mem_lvl.2 ⟨h3, by rw [h4]; omega⟩, h5⟩)
  · intro S hS
    simp only [coe_filter, Set.mem_ofPred_eq] at hS
    simp only
    rw [← hS.2, union_comm, sdiff_union_inter]
  · intro Y hY
    have h1 := (mem_sect.1 (mem_coe.1 hY)).1.1
    ext x
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨h2 | h2, h3⟩
      · exact absurd (hX h2) h3
      · exact h2
    · intro h2
      exact ⟨Or.inr h2, (mem_sdiff.1 (h1 h2)).2⟩

/-- A sparse lower section scores at most zero, and a section with few missing lower sets scores at
most as much as the full section. -/
lemma sect_score {t n m a k x : ℕ} {F : Finset (Finset ℕ)} (hF : Adm t (range n) F) {X : Finset ℕ}
    (hX : X ⊆ range m) (hmn : m ≤ n) (hk : 1 ≤ k) (ha : #X ≤ a) (hx : x ≤ n - m)
    (h1 : n - m + m ≤ x + a) (h2 : x + 2 * (a - #X) + k < 2 * (n - m))
    (h3 : a - #X + k ≤ x) (h4 : x < 2 * (a - #X) + k) :
    (phi (lvl a F) m X ≤ x.choose (n - m - (a - #X)) →
      phi (lvl a F) m X ≤ phi (lvl (a + k) F) m X ∧
      (phi (lvl a F) m X = phi (lvl (a + k) F) m X → phi (lvl a F) m X = 0)) ∧
    ((n - m).choose (a - #X) ≤ phi (lvl a F) m X + x.choose (a - #X + k) →
      (phi (lvl a F) m X : ℤ) - phi (lvl (a + k) F) m X ≤
        (n - m).choose (a - #X) - (n - m).choose (a - #X + k) ∧
      ((phi (lvl a F) m X : ℤ) - phi (lvl (a + k) F) m X =
        (n - m).choose (a - #X) - (n - m).choose (a - #X + k) →
          phi (lvl a F) m X = (n - m).choose (a - #X))) := by
  have hXm := card_le_card hX
  rw [card_range] at hXm
  set d := a - #X with hd
  set s := n - m with hs
  set E := range n \ range m with hE
  have hEc : #E = s := by
    rw [hE, card_sdiff_of_subset (range_mono hmn), card_range, card_range]
  rw [phi_lvl hF.sub hX ha, phi_lvl hF.sub hX (by omega : #X ≤ a + k),
    show a + k - #X = d + k by omega, ← hd]
  set L := sect n m d F X
  set U := sect n m (d + k) F X
  have hmono : ∀ Y ∈ L, ∀ Z ⊆ E, Y ⊆ Z → #Z = d + k → Z ∈ U := fun Y hY Z hZ hYZ hc => by
    rw [mem_sect] at hY ⊢
    refine ⟨⟨hZ, hc⟩, hF.up _ hY.2 _ (union_subset_union_right hYZ) ?_⟩
    exact union_subset (hX.trans (range_mono hmn)) (hZ.trans sdiff_subset)
  have hLs : L ⊆ powersetCard d E := filter_subset _ _
  have hUs : U ⊆ powersetCard (d + k) E := filter_subset _ _
  constructor
  · intro hsm
    have hi : ∀ {𝒞 : Finset (Finset ℕ)} {j}, 𝒞 ⊆ powersetCard j E →
        #(𝒞.image (E \ ·)) = #𝒞 := fun {𝒞 j} h => card_image_of_injOn fun Y hY Z hZ he => by
      have h1 := (mem_powersetCard.1 (h (mem_coe.1 hY))).1
      have h2 := (mem_powersetCard.1 (h (mem_coe.1 hZ))).1
      rw [← Finset.sdiff_sdiff_eq_self h1, he, Finset.sdiff_sdiff_eq_self h2]
    have key := sparse_shadow (E := E) (𝒜 := L.image (E \ ·)) (ℬ := U.image (E \ ·))
      (w := s - d) (x := x) (u := s - d - k) (fun Z hZ => by
        obtain ⟨Y, hY, rfl⟩ := mem_image.1 hZ
        obtain ⟨h5, h6⟩ := mem_powersetCard.1 (hLs hY)
        exact mem_powersetCard.2 ⟨sdiff_subset, by rw [card_sdiff_of_subset h5, h6, hEc]⟩)
      (Or.inl (by rwa [hi hLs])) (by omega) (by omega) (by omega) (by omega) (fun A hA B hBA hBc => by
        obtain ⟨Y, hY, rfl⟩ := mem_image.1 hA
        obtain ⟨h5, h6⟩ := mem_powersetCard.1 (hLs hY)
        have hBE : B ⊆ E := hBA.trans sdiff_subset
        refine mem_image.2 ⟨E \ B, hmono Y hY _ sdiff_subset (fun y hy => ?_) ?_,
          Finset.sdiff_sdiff_eq_self hBE⟩
        · exact mem_sdiff.2 ⟨h5 hy, fun h => (mem_sdiff.1 (hBA h)).2 hy⟩
        · rw [card_sdiff_of_subset hBE, hBc, hEc]; omega)
    rw [hi hLs, hi hUs] at key
    refine ⟨key.1, fun h => ?_⟩
    by_contra h0
    have := key.2 ((card_pos.1 (Nat.pos_of_ne_zero h0)).image _)
    omega
  · intro hsm
    have e1 : #(powersetCard d E \ L) + #L = s.choose d := by
      rw [card_sdiff_add_card_eq_card hLs, card_powersetCard, hEc]
    have e2 : #(powersetCard (d + k) E \ U) + #U = s.choose (d + k) := by
      rw [card_sdiff_add_card_eq_card hUs, card_powersetCard, hEc]
    have key := sparse_shadow (E := E) (𝒜 := powersetCard (d + k) E \ U)
      (ℬ := powersetCard d E \ L) (w := d + k) (x := x) (u := d) sdiff_subset
      (Or.inr (by omega)) h3 (by omega) (by omega) (by omega) (fun A hA B hBA hBc => by
        rw [mem_sdiff, mem_powersetCard] at hA
        refine mem_sdiff.2 ⟨mem_powersetCard.2 ⟨hBA.trans hA.1.1, hBc⟩, fun h => hA.2 ?_⟩
        exact hmono B h A hA.1.1 hBA hA.1.2)
    refine ⟨by omega, fun h => ?_⟩
    by_contra h0
    rcases (powersetCard (d + k) E \ U).eq_empty_or_nonempty with h5 | h5
    · rw [h5, card_empty] at e2; omega
    · have := key.2 h5; omega

/-- A family close to `H` in the sense of `dist` scores at most as much as `H`, and equality forces
the lower levels to agree. -/
theorem eq_of_close {t n m a k x : ℕ} {F H : Finset (Finset ℕ)} (hF : Adm t (range n) F)
    (hH : Adm t (range m) H) (hmn : m ≤ n) (hk : 1 ≤ k) (hma : m ≤ a) (hx : x ≤ n - m)
    (h1 : n - m + m ≤ x + a) (h2 : x + 2 * a + k < 2 * (n - m))
    (h3 : a + k ≤ x) (h4 : x + 2 * m < 2 * a + k)
    (hd : ∀ p ≤ m, dist a (n - m) m (lvl a F) H ≤ x.choose (n - m - (a - p)) ∧
      dist a (n - m) m (lvl a F) H ≤ x.choose (a - p + k)) :
    W a k 0 F ≤ W a k (n - m) H ∧
      (W a k 0 F = W a k (n - m) H → lvl a F = lvl a (full n m H)) := by
  set P := lvl a F with hP
  have hPs : P ⊆ powersetCard a (range n) := fun S hS =>
    mem_powersetCard.2 ⟨hF.sub _ (mem_lvl.1 hS).1, (mem_lvl.1 hS).2⟩
  have hHs : H ⊆ (range m).powerset := fun X hX => mem_powerset.2 (hH.sub X hX)
  have hsum : ∀ j, (#(lvl j F) : ℤ) = ∑ X ∈ (range m).powerset, (phi (lvl j F) m X : ℤ) := fun j => by
    rw [card_eq_sum_card_fiberwise (f := fun S => S ∩ range m) (t := (range m).powerset)
      (fun S _ => mem_coe.2 (mem_powerset.2 inter_subset_right))]
    push_cast; rfl
  have hch : ∀ X ∈ (range m).powerset, ∀ i : ℕ, ch (n - m) (((a + i : ℕ) : ℤ) - #X) =
      (n - m).choose (a - #X + i) := fun X hX i => by
    have := card_le_card (mem_powerset.1 hX)
    rw [card_range] at this
    rw [show ((a + i : ℕ) : ℤ) - #X = ((a - #X + i : ℕ) : ℤ) by omega, ch_natCast]
  have hle : ∀ X ∈ (range m).powerset, (phi P m X : ℤ) ≤ (n - m).choose (a - #X) := fun X hX => by
    have := phi_le hPs hmn (mem_powerset.1 hX)
    have h5 := hch X hX 0
    rw [add_zero, add_zero] at h5
    rwa [h5] at this
  -- the distance as a sum of nonnegative terms
  have hdist : dist a (n - m) m P H = ∑ X ∈ (range m).powerset,
      if X ∈ H then ((n - m).choose (a - #X) : ℤ) - phi P m X else phi P m X := by
    rw [dist, hsum a, ← hP, ← inter_eq_right.2 hHs, ← sum_ite_mem, ← sum_add_distrib]
    refine sum_congr rfl fun X hX => ?_
    have h5 := hch X hX 0
    rw [add_zero, add_zero] at h5
    rw [h5, inter_eq_right.2 hHs]
    split_ifs <;> ring
  have hterm : ∀ X ∈ (range m).powerset, (if X ∈ H then ((n - m).choose (a - #X) : ℤ) - phi P m X
      else phi P m X) ≤ dist a (n - m) m P H := fun X hX => by
    rw [hdist]
    refine single_le_sum (f := fun X => if X ∈ H then ((n - m).choose (a - #X) : ℤ) - phi P m X
      else phi P m X) (fun Y hY => ?_) hX
    split_ifs
    · exact sub_nonneg.2 (hle Y hY)
    · positivity
  let v : Finset ℕ → ℤ := fun X => if X ∈ H then
    ((n - m).choose (a - #X) : ℤ) - (n - m).choose (a - #X + k) else 0
  have hWH : W a k (n - m) H = ∑ X ∈ (range m).powerset, v X := by
    have e : W a k (n - m) H = ∑ X ∈ (range m).powerset, if X ∈ H then wt a k (n - m) #X else 0 := by
      rw [sum_ite_mem, inter_eq_right.2 hHs, W]
    rw [e]
    refine sum_congr rfl fun X hX => ?_
    have h5 := hch X hX 0
    have h6 := hch X hX k
    rw [add_zero, add_zero] at h5
    push_cast at h5 h6
    simp only [v, wt]
    rw [h5, h6]
  have hWF : W a k 0 F = ∑ X ∈ (range m).powerset, ((phi P m X : ℤ) - phi (lvl (a + k) F) m X) := by
    rw [W_full, hsum a, hsum (a + k), sum_sub_distrib]
  have key : ∀ X ∈ (range m).powerset, (phi P m X : ℤ) - phi (lvl (a + k) F) m X ≤ v X ∧
      ((phi P m X : ℤ) - phi (lvl (a + k) F) m X = v X →
        (phi P m X : ℤ) = if X ∈ H then ((n - m).choose (a - #X) : ℤ) else 0) := fun X hX => by
    have hc := card_le_card (mem_powerset.1 hX)
    rw [card_range] at hc
    obtain ⟨s1, s2⟩ := sect_score (x := x) (k := k) hF (mem_powerset.1 hX) hmn hk (by omega) hx h1
      (by omega) (by omega) (by omega)
    rw [← hP] at s1 s2
    have h5 := hterm X hX
    obtain ⟨d1, d2⟩ := hd #X hc
    simp only [v]
    split_ifs with h
    · rw [ite_eq_left h] at h5
      obtain ⟨s3, s4⟩ := s2 (by omega)
      exact ⟨s3, fun h => by exact_mod_cast s4 h⟩
    · rw [ite_eq_right h] at h5
      obtain ⟨s3, s4⟩ := s1 (by omega)
      exact ⟨by omega, fun h => by exact_mod_cast s4 (by omega)⟩
  rw [hWF, hWH]
  refine ⟨sum_le_sum fun X hX => (key X hX).1, fun h => ?_⟩
  have heq := (sum_eq_sum_iff_of_le fun X hX => (key X hX).1).1 h
  have h5 : ∀ X ∈ (range m).powerset, (phi P m X : ℤ) =
      if X ∈ H then ((n - m).choose (a - #X) : ℤ) else 0 := fun X hX => (key X hX).2 (heq X hX)
  ext S
  rw [mem_lvl (T := full n m H), mem_full]
  constructor
  · intro hS
    refine ⟨⟨hF.sub _ (mem_lvl.1 hS).1, ?_⟩, (mem_lvl.1 hS).2⟩
    by_contra h6
    have h7 := h5 (S ∩ range m) (mem_powerset.2 inter_subset_right)
    rw [ite_eq_right h6] at h7
    have h8 : phi P m (S ∩ range m) = 0 := by exact_mod_cast h7
    rw [phi, card_eq_zero, filter_eq_empty_iff] at h8
    exact h8 hS rfl
  · rintro ⟨⟨h6, h7⟩, h8⟩
    have h9 := h5 (S ∩ range m) (mem_powerset.2 inter_subset_right)
    rw [ite_eq_left h7] at h9
    have h10 := card_fiber hmn (j := a) (inter_subset_right : S ∩ range m ⊆ range m)
    have h11 := hch (S ∩ range m) (mem_powerset.2 inter_subset_right) 0
    rw [add_zero, add_zero] at h11
    rw [h11, ← h9, phi] at h10
    have h12 := eq_of_subset_of_card_le (filter_subset_filter (fun T => T ∩ range m = S ∩ range m) hPs)
      (by exact_mod_cast h10.le)
    have h13 : S ∈ (powersetCard a (range n)).filter fun T => T ∩ range m = S ∩ range m :=
      mem_filter.2 ⟨mem_powersetCard.2 ⟨h6, h8⟩, rfl⟩
    rw [← h12] at h13
    exact (mem_filter.1 h13).1

end DeepIntersectingShadows

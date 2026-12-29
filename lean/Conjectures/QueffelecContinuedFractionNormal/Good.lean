import Conjectures.QueffelecContinuedFractionNormal.Grid

/-!
# Good words

A word is good when it is long and all its prefixes from a fixed length on have small discrepancy.
On a pair of translated grids of spacing `1 / H`, one for the words and one for their reversals, at
most `2 H / 25` words are not good. The length threshold depends only on the tests.
-/

namespace QueffelecContinuedFractionNormal

open Finset

/-- The word is long and its prefixes from length `L` on have discrepancy at most `ε` times their
length for the tests in `F`. -/
def Good (F : Finset (List ℕ)) (ε : ℝ) (L N : ℕ) (W : List ℕ) : Prop :=
  N ≤ W.length ∧ ∀ Y, Y <+: W → L ≤ Y.length → ∀ w ∈ F, |disc w Y| ≤ ε * Y.length

/-- The conclusion of the grid count at one end of a word. -/
def Entry (F : Finset (List ℕ)) (ε : ℝ) (C L R T : ℕ) (W : List ℕ) : Prop :=
  ∃ U V, W = U ++ V ∧ den U ≤ T ∧ T ≤ 1000 * den U ∧ ∀ Y, Y <+: U → ¬ Bad F ε C L R Y

/-- All but a small proportion of the grid satisfies the conclusion at the initial end. -/
theorem card_not_entry {q H c T C L R : ℕ} (hq : 0 < q) {G : Finset (List ℕ)} {ε : ℝ}
    {F : Finset (List ℕ)} (hG : Fam q H c G) (hT : 1000 ≤ T) (hTH : 400 * T ^ 2 ≤ H)
    (hs : ∀ K : Finset (List ℕ), (∀ U ∈ K, U ∈ firsts (Bad F ε C L R)) →
      ∑ U ∈ K, clen U ≤ 1 / 500) [DecidablePred fun W => ¬ Entry F ε C L R T W] :
    (#(G.filter fun W => ¬ Entry F ε C L R T W) : ℝ) ≤ H / 25 := by
  classical
  have hH : 0 < H := by nlinarith
  set E1 : List ℕ → Prop := fun W => ∃ U, U <+: W ∧ den U ≤ T ∧ Bad F ε C L R U
  set E2 : List ℕ → Prop := fun W => ∃ U a V, W = U ++ a :: V ∧ den U ≤ T / 1000 ∧ T < den (U ++ [a])
  have hsub : (G.filter fun W => ¬ Entry F ε C L R T W) ⊆ G.filter E1 ∪ G.filter E2 := by
    intro W hW
    rw [mem_filter] at hW
    rw [mem_union, mem_filter, mem_filter]
    by_contra hcon
    simp only [not_or, not_and] at hcon
    refine hW.2 ?_
    have n1 := hcon.1 hW.1
    have n2 := hcon.2 hW.1
    have hp := hG.pos W hW.1
    have hd := hG.den W hW.1
    have hdT : T < den W := by
      rw [hd]
      have := Nat.le_mul_of_pos_left H hq
      nlinarith
    have hex : ∃ n, T < den (W.take n) := ⟨W.length, by rwa [List.take_length]⟩
    set n := Nat.find hex
    have hn : T < den (W.take n) := Nat.find_spec hex
    have hn0 : n ≠ 0 := by intro h; rw [h, List.take_zero, den_nil] at hn; omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hmd : den (W.take m) ≤ T := not_lt.1 (Nat.find_min hex (by omega : m < n))
    have hmW : m < W.length := by
      by_contra h
      rw [List.take_of_length_le (not_lt.1 h)] at hmd
      omega
    refine ⟨W.take m, W.drop m, (List.take_append_drop _ _).symm, hmd, ?_, fun Y hY hb => ?_⟩
    · by_contra h
      refine n2 ⟨W.take m, W[m], W.drop (m + 1), take_append_cons hmW, by omega, ?_⟩
      rw [List.take_append_getElem]
      rwa [hm] at hn
    · obtain ⟨X, hX⟩ := hY
      have hpY : Pos Y ∧ Pos X := by
        have h1 : Pos (W.take m) := fun a ha => hp a (List.mem_of_mem_take ha)
        rw [← hX] at h1
        exact ⟨h1.left, h1.right⟩
      refine n1 ⟨Y, (hX ▸ List.prefix_append Y X : Y <+: W.take m).trans (List.take_prefix _ _), ?_, hb⟩
      refine le_trans ?_ hmd
      rw [← hX]; exact den_le_append_left hpY.2
  have h1 := card_bad_prefix hq hH hG T (Bad F ε C L R) hs E1 fun W _ h => h
  have h2 := card_jump hq hH hG (by omega : 0 < T) (Nat.div_le_self T 1000) E2 fun W _ h => h
  have h3 : (#(G.filter fun W => ¬ Entry F ε C L R T W) : ℝ) ≤ #(G.filter E1) + #(G.filter E2) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have h4 : ((T / 1000 : ℕ) : ℝ) ≤ T / 1000 := by exact_mod_cast Nat.cast_div_le (α := ℝ)
  have h5 : 8 * (H : ℝ) * ((T / 1000 : ℕ) : ℝ) / T ≤ 8 * H / 1000 := by
    rw [div_le_iff₀ hT0]
    calc 8 * (H : ℝ) * ((T / 1000 : ℕ) : ℝ) ≤ 8 * H * (T / 1000) := by gcongr
      _ = _ := by ring
  have h6 : 400 * (T : ℝ) ^ 2 ≤ H := by exact_mod_cast hTH
  linarith

theorem abs_disc_le_of_not_bad {F : Finset (List ℕ)} {ε : ℝ} {C L R : ℕ} {Y : List ℕ}
    (h : ¬ Bad F ε C L R Y) (hL : L ≤ Y.length) {w : List ℕ} (hw : w ∈ F) :
    |disc w Y| ≤ ε * Y.length := by
  by_contra hc
  exact h (Or.inl ⟨hL, w, hw, not_le.1 hc⟩)

theorem abs_disc_le_add {F : Finset (List ℕ)} {ε : ℝ} (hε : 0 < ε) {C L R : ℕ} {Y : List ℕ}
    (h : ¬ Bad F ε C L R Y) {w : List ℕ} (hw : w ∈ F) (hwp : Pos w) :
    |disc w Y| ≤ ε * Y.length + L := by
  rcases le_or_gt L Y.length with hL | hL
  · have := abs_disc_le_of_not_bad h hL hw
    have : (0 : ℝ) ≤ L := by positivity
    linarith
  · have h1 := abs_disc_le hwp Y
    have h2 : (Y.length : ℝ) ≤ L := by exact_mod_cast hL.le
    have : 0 ≤ ε * Y.length := by positivity
    linarith

/-- Entry conditions at both ends control all long prefixes. -/
theorem good_of_entry {F : Finset (List ℕ)} (hF : ∀ w ∈ F, Pos w ∧ w ≠ [] ∧ w.reverse ∈ F)
    {ε : ℝ} (hε : 0 < ε) {C L R T r h M : ℕ} (hh : ∀ w ∈ F, w.length ≤ h)
    (hr : 1000 * (R + 1) ≤ 2 ^ r) {W : List ℕ} (hW : Pos W)
    (hT : 2 * T ^ 2 < den W) (hM : den W * 1000000 ≤ 2 ^ M * T ^ 2) {N : ℕ}
    (hN : 2 * r + 1 ≤ N) (hN' : (2 * M + 1 + 3 * L + 3 * h : ℝ) ≤ ε * N)
    (hTN : 2 ^ (r + C * N) < T)
    (h1 : Entry F ε C L R T W) (h2 : Entry F ε C L R T W.reverse) :
    Good F ((4 * C + 4) * ε) L N W := by
  obtain ⟨U, X, hUX, hU1, hU2, hU3⟩ := h1
  obtain ⟨V0, Z, hVZ, hV1, hV2, hV3⟩ := h2
  have hWV : W = Z.reverse ++ V0.reverse := by
    rw [← List.reverse_append, ← hVZ, List.reverse_reverse]
  set V := V0.reverse with hV
  have pUX : Pos (U ++ X) := hUX ▸ hW
  have pZV : Pos (Z.reverse ++ V) := hWV ▸ hW
  have pU := pUX.left
  have pV := pZV.right
  have dV : den V = den V0 := den_reverse V0
  -- the two ends do not overlap
  have hlen : V.length ≤ X.length := by
    by_contra hcon
    have hs : X <:+ V := by
      refine List.suffix_of_suffix_length_le (l₃ := W) ?_ ?_ (not_le.1 hcon).le
      · rw [hUX]; exact List.suffix_append _ _
      · rw [hWV]; exact List.suffix_append _ _
    obtain ⟨X', hX'⟩ := hs
    have h3 : den X ≤ den V := by
      rw [← hX'] at pV ⊢
      exact den_le_append_right pV.left
    have h4 := den_append_le pU pUX.right
    rw [← hUX] at h4
    have h5 : den U * den X ≤ T * T := Nat.mul_le_mul hU1 (h3.trans (dV.le.trans hV1))
    nlinarith
  obtain ⟨Mid, hMid⟩ : V <:+ X := by
    refine List.suffix_of_suffix_length_le (l₃ := W) ?_ ?_ hlen
    · rw [hWV]; exact List.suffix_append _ _
    · rw [hUX]; exact List.suffix_append _ _
  have pX := pUX.right
  rw [← hMid] at pX hUX
  have pM := pX.left
  -- the middle is short
  have lM : Mid.length ≤ 2 * M + 1 := by
    refine length_le pM ?_
    have h3 := den_mul_le U (Mid ++ V)
    have h4 := den_mul_le Mid V
    rw [← hUX] at h3
    have h5 : den U * (den Mid * den V) ≤ den W := (Nat.mul_le_mul_left _ h4).trans h3
    have h6 : T * T ≤ (1000 * den U) * (1000 * den V) := Nat.mul_le_mul hU2 (by rw [dV]; exact hV2)
    have hT0 : 0 < T := lt_of_le_of_lt (Nat.zero_le _) hTN
    have h7 : den Mid * T ^ 2 ≤ 2 ^ M * T ^ 2 := by
      calc den Mid * T ^ 2 ≤ den Mid * ((1000 * den U) * (1000 * den V)) := by
            rw [pow_two]; exact Nat.mul_le_mul_left _ h6
        _ = den U * (den Mid * den V) * 1000000 := by ring
        _ ≤ den W * 1000000 := Nat.mul_le_mul_right _ h5
        _ ≤ _ := hM
    exact Nat.le_of_mul_le_mul_right h7 (by positivity)
  -- the first end is long
  have hexp : T ≤ 2 ^ (r + C * U.length) := by
    have h3 : den U ≤ R * 2 ^ (C * U.length) := by
      by_contra hc
      exact hU3 U List.prefix_rfl (Or.inr (not_le.1 hc))
    calc T ≤ 1000 * den U := hU2
      _ ≤ 1000 * (R * 2 ^ (C * U.length)) := Nat.mul_le_mul_left _ h3
      _ ≤ 1000 * (R + 1) * 2 ^ (C * U.length) := by
          rw [← mul_assoc]; gcongr; omega
      _ ≤ 2 ^ r * 2 ^ (C * U.length) := Nat.mul_le_mul_right _ hr
      _ = _ := (pow_add _ _ _).symm
  have lU : N ≤ U.length := by
    by_contra hc
    have : 2 ^ (r + C * U.length) ≤ 2 ^ (r + C * N) := by gcongr; omega
    omega
  have lV : V.length ≤ (2 * C + 1) * U.length := by
    have := length_le pV (n := r + C * U.length) ((dV.le.trans hV1).trans hexp)
    nlinarith
  have hεn : (0 : ℝ) ≤ ε := hε.le
  have hU0 : ε * N ≤ ε * U.length := by gcongr
  refine ⟨?_, fun Y hY hYL w hw => ?_⟩
  · rw [hUX, List.length_append]; omega
  obtain ⟨hwp, hwn, hwr⟩ := hF w hw
  have hwh : (w.length : ℝ) ≤ h := by exact_mod_cast hh w hw
  have hC0 : (0 : ℝ) ≤ C := by positivity
  have hL0 : (0 : ℝ) ≤ L := by positivity
  have hh0 : (0 : ℝ) ≤ h := by positivity
  have hM0 : (0 : ℝ) ≤ M := by positivity
  rcases le_or_gt Y.length U.length with hYU | hYU
  · have hYp : Y <+: U := List.prefix_of_prefix_length_le hY (hUX ▸ List.prefix_append _ _) hYU
    refine (abs_disc_le_of_not_bad (hU3 Y hYp) hYL hw).trans ?_
    have : (0 : ℝ) ≤ Y.length := by positivity
    have : 0 ≤ ε * Y.length := by positivity
    nlinarith
  · obtain ⟨Y', rfl⟩ : U <+: Y :=
      List.prefix_of_prefix_length_le (hUX ▸ List.prefix_append _ _) hY hYU.le
    have hY' : Y' <+: Mid ++ V := by
      rw [hUX, List.prefix_append_right_inj] at hY; exact hY
    have dU : |disc w U| ≤ ε * U.length + L := abs_disc_le_add hε (hU3 U List.prefix_rfl) hw hwp
    have dUY := abs_disc_append w U Y'
    have hgoal : ε * U.length * (4 * C + 4) ≤ (4 * C + 4) * ε * (U ++ Y').length := by
      rw [List.length_append]; push_cast
      have : (0 : ℝ) ≤ Y'.length := by positivity
      have : 0 ≤ ε * Y'.length * (4 * C + 4) := by positivity
      nlinarith
    refine le_trans ?_ hgoal
    have lM' : (Mid.length : ℝ) ≤ 2 * M + 1 := by exact_mod_cast lM
    have lV' : (V.length : ℝ) ≤ (2 * C + 1) * U.length := by exact_mod_cast lV
    have eV : ε * V.length ≤ ε * U.length * (2 * C + 1) := by
      calc ε * V.length ≤ ε * ((2 * C + 1) * U.length) := by gcongr
        _ = _ := by ring
    have eU : 0 ≤ ε * U.length := by positivity
    have eC : 0 ≤ ε * U.length * C := by positivity
    rcases le_or_gt Y'.length Mid.length with hYM | hYM
    · have dY := abs_disc_le hwp Y'
      have : (Y'.length : ℝ) ≤ Mid.length := by exact_mod_cast hYM
      rw [abs_le] at dU dUY dY ⊢
      constructor <;> linarith [dU.1, dU.2, dUY.1, dUY.2, dY.1, dY.2]
    · obtain ⟨V1, rfl⟩ : Mid <+: Y' :=
        List.prefix_of_prefix_length_le (List.prefix_append _ _) hY' hYM.le
      obtain ⟨V2, hV2'⟩ : V1 <+: V := by
        rw [List.prefix_append_right_inj] at hY'; exact hY'
      have rev : ∀ {B : List ℕ}, B.reverse <+: V0 → |disc w B| ≤ ε * B.length + L := by
        intro B hB
        have := abs_disc_le_add hε (hV3 _ hB) hwr hwp.reverse
        rwa [disc_reverse hwn hwp, List.length_reverse] at this
      have dV' := rev (B := V) (by rw [hV, List.reverse_reverse])
      have dV2 := rev (B := V2) (by
        have : V0 = V2.reverse ++ V1.reverse := by
          rw [← List.reverse_append, hV2', hV, List.reverse_reverse]
        rw [this]; exact List.prefix_append _ _)
      have lV2 : (V2.length : ℝ) ≤ V.length := by
        rw [← hV2', List.length_append]; push_cast
        have : (0 : ℝ) ≤ V1.length := by positivity
        linarith
      have eV2 : ε * V2.length ≤ ε * V.length := by gcongr
      have j1 := abs_disc_append w Mid V1
      have j2 := abs_disc_append w V1 V2
      rw [hV2'] at j2
      have dM := abs_disc_le hwp Mid
      rw [abs_le] at dU dUY dV' dV2 j1 j2 dM ⊢
      constructor <;> linarith [dU.1, dU.2, dUY.1, dUY.2, dV'.1, dV'.2, dV2.1, dV2.2, j1.1, j1.2,
        j2.1, j2.2, dM.1, dM.2]

/-- For a fixed test list and tolerance there is a length threshold so that, for any modulus and any
required length, at most `2 H / 25` words on a pair of grids are not good. -/
theorem exists_good (F : Finset (List ℕ)) (hF : ∀ w ∈ F, Pos w ∧ w ≠ [] ∧ w.reverse ∈ F)
    {ε : ℝ} (hε : 0 < ε) : ∃ L : ℕ, ∀ q : ℕ, 0 < q → ∀ N : ℕ, ∃ H0 : ℕ, ∀ H, H0 ≤ H →
      ∀ (G : Finset (List ℕ)) (c c' : ℕ), Fam q H c G → (∀ W ∈ G, den' W % q = c') →
      ∀ [DecidablePred fun W => ¬ Good F ε L N W],
        (#(G.filter fun W => ¬ Good F ε L N W) : ℝ) ≤ 2 * H / 25 := by
  classical
  obtain ⟨C, hC⟩ := exists_small
  set ε' := ε / (4 * C + 4) with hε'
  have hC4 : (0 : ℝ) < 4 * C + 4 := by positivity
  have hε0 : 0 < ε' := by positivity
  obtain ⟨L, R, hLR⟩ := hC F (fun w hw => (hF w hw).1) ε' hε0 (1 / 1000) (by norm_num)
  refine ⟨L, fun q hq N0 => ?_⟩
  set h := F.sup List.length
  obtain ⟨r, hr⟩ : ∃ r, 1000 * (R + 1) ≤ 2 ^ r := ⟨_, Nat.lt_two_pow_self.le⟩
  obtain ⟨M, hM⟩ : ∃ M, 3600 * q * 1000000 ≤ 2 ^ M := ⟨_, Nat.lt_two_pow_self.le⟩
  obtain ⟨N1, hN1⟩ := exists_nat_ge ((2 * M + 1 + 3 * L + 3 * h : ℝ) / ε')
  set N := max N0 (max (2 * r + 1) N1)
  have hN1' : (2 * M + 1 + 3 * L + 3 * h : ℝ) ≤ ε' * N := by
    rw [div_le_iff₀ hε0] at hN1
    have : (N1 : ℝ) ≤ N := by exact_mod_cast (le_max_right _ _).trans (le_max_right _ _)
    nlinarith
  set T0 := 2 ^ (r + C * N) + 1000
  refine ⟨400 * (T0 + 1) ^ 2, fun H hH G c c' hG hG' _ => ?_⟩
  obtain ⟨T, hT1, hT2⟩ : ∃ T, 400 * T ^ 2 ≤ H ∧ H < 400 * (T + 1) ^ 2 := by
    refine ⟨Nat.sqrt (H / 400), ?_, ?_⟩
    · have := Nat.sqrt_le' (H / 400); omega
    · have := Nat.lt_succ_sqrt' (H / 400); rw [Nat.succ_eq_add_one] at this; omega
  have hTT : T0 ≤ T := by
    by_contra hc
    have : (T + 1) ^ 2 ≤ (T0 + 1) ^ 2 := by gcongr; omega
    omega
  have hT1000 : 1000 ≤ T := le_trans (Nat.le_add_left _ _) hTT
  have hTN : 2 ^ (r + C * N) < T := by omega
  have hs := fun K hK => sum_clen_le (Bad F ε' C L R) (by norm_num) hLR K hK
  norm_num at hs
  set G' := G.image List.reverse
  have hG'f : Fam q H c' G' := by
    constructor <;>
    · intro W hW
      obtain ⟨V, hV, rfl⟩ := mem_image.1 hW
      first
      | exact (hG.pos V hV).reverse
      | simpa using hG.even V hV
      | simpa using hG.den V hV
      | simpa using hG' V hV
  have c1 := card_not_entry (T := T) hq hG hT1000 hT1 (by simpa using hs)
  have c2 := card_not_entry (T := T) hq hG'f hT1000 hT1 (by simpa using hs)
  have hsub : (G.filter fun W => ¬ Good F ε L N0 W) ⊆
      (G.filter fun W => ¬ Entry F ε' C L R T W) ∪
        (G'.filter fun W => ¬ Entry F ε' C L R T W).image List.reverse := by
    intro W hW
    rw [mem_filter] at hW
    by_contra hcon
    rw [mem_union, not_or, mem_filter, mem_image] at hcon
    simp only [not_and, not_not, not_exists] at hcon
    refine hW.2 ?_
    have e1 := hcon.1 hW.1
    have e2 : Entry F ε' C L R T W.reverse := by
      by_contra h
      exact hcon.2 W.reverse (mem_filter.2 ⟨mem_image_of_mem _ hW.1, h⟩) (List.reverse_reverse _)
    have hd := hG.den W hW.1
    have hgood := good_of_entry (M := M) hF hε0 (fun w hw => le_sup (f := List.length) hw) hr
      (hG.pos W hW.1)
      (by
        rw [hd]
        have := Nat.le_mul_of_pos_left H hq
        nlinarith)
      (by
        rw [hd]
        have h3 : H ≤ 3600 * T ^ 2 := by nlinarith
        calc q * H * 1000000 ≤ q * (3600 * T ^ 2) * 1000000 := by gcongr
          _ = 3600 * q * 1000000 * T ^ 2 := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ hM)
      ((le_max_left _ _).trans (le_max_right _ _)) hN1' hTN e1 e2
    have e3 : (4 * C + 4) * ε' = ε := by rw [hε']; field_simp
    rw [e3] at hgood
    exact ⟨(le_max_left _ _).trans hgood.1, hgood.2⟩
  have c3 : (#(G.filter fun W => ¬ Good F ε L N0 W) : ℝ) ≤
      #(G.filter fun W => ¬ Entry F ε' C L R T W) + #(G'.filter fun W => ¬ Entry F ε' C L R T W) := by
    exact_mod_cast (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _))
  linarith

end QueffelecContinuedFractionNormal

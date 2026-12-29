import Conjectures.QueffelecContinuedFractionNormal.Arith
import Conjectures.QueffelecContinuedFractionNormal.Good

/-!
# One step of the construction

Four new base-`b` digits append two single partial quotients and two words to the even continued
fraction word of a rational. As the integer `v` varies, the two words and their reversals run
through translated grids, so many choices give good words.
-/

namespace QueffelecContinuedFractionNormal

open Finset

theorem isCoprime_den' {W : List ℕ} : IsCoprime (den' W : ℤ) (den W) :=
  Nat.isCoprime_iff_coprime.2 (coprime' W)

theorem det_even {W : List ℕ} (h : W.length % 2 = 0) :
    (den W : ℤ) * num' W - den' W * num W = 1 := by
  rw [det_eq, (Nat.even_iff.2 h).neg_one_pow]

/-- The even word of a reduced fraction given as a quotient of integers, with its integer part. -/
theorem split_word {x : ℤ} {D : ℕ} (hD : 1 < D) (hx : (D : ℤ) ≤ x) (hc : IsCoprime x D) :
    ∃ (a : ℕ) (U : List ℕ), 0 < a ∧ Pos U ∧ U.length % 2 = 0 ∧ den U = D ∧
      x = a * D + num U := by
  have hD0 : (0 : ℤ) < D := by exact_mod_cast (by omega : 0 < D)
  have h1 := Int.emod_nonneg x hD0.ne'
  have h2 := Int.emod_lt_of_pos x hD0
  have h3 := Int.mul_ediv_add_emod x D
  have h4 : 1 ≤ x / D := by rw [Int.le_ediv_iff_mul_le hD0]; linarith
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (by linarith : 0 ≤ x / D)
  obtain ⟨h, hh⟩ := Int.eq_ofNat_of_zero_le h1
  rw [ha, hh] at h3
  rw [hh] at h2
  rw [ha] at h4
  have hcop : Nat.Coprime h D := by
    rw [← Nat.isCoprime_iff_coprime]
    have : x = h + a * D := by linear_combination -h3
    rw [this] at hc
    exact hc.of_add_mul_right_left
  have hpos : 0 < h := by
    rcases Nat.eq_zero_or_pos h with rfl | h0
    · rw [Nat.coprime_zero_left] at hcop; omega
    · exact h0
  obtain ⟨U, u1, u2, u3, u4⟩ := word_exists 0 hpos (by exact_mod_cast h2) hcop
  exact ⟨a, U, by omega, u1, by simpa using u2, u4, by rw [u3]; linear_combination -h3⟩

/-- The appended words of display (9), from the integers `e` and `J`. -/
theorem step_words {W0 : List ℕ} (h0 : Pos W0) (he0 : W0.length % 2 = 0) {q H : ℕ}
    (hq : den W0 = q) (hq2 : 2 ≤ q) (hH : 0 < H) {J e : ℤ}
    (hc : IsCoprime ((q : ℤ) * e - den' W0 * H) (q * H)) (hJq : IsCoprime J q)
    (hHJ : (H : ℤ) ∣ J) (h1 : 2 * (H : ℤ) ≤ e) (h2 : 2 * (q : ℤ) ^ 2 * H ≤ J) :
    ∃ (a : ℕ) (U1 : List ℕ) (a' : ℕ) (U2 : List ℕ), 0 < a ∧ 0 < a' ∧ Pos U1 ∧ Pos U2 ∧
      U1.length % 2 = 0 ∧ U2.length % 2 = 0 ∧ den U1 = q * H ∧ den U2 = q ^ 2 * H ∧
      ((q * H : ℕ) : ℤ) ∣ num U1 - (q * e - den' W0 * H) ∧
      ((q ^ 2 * H : ℕ) : ℤ) ∣ num U2 - (J - q * den' U1) ∧
      (den (W0 ++ (a :: U1 ++ a' :: U2)) : ℤ) = q ^ 2 * (J * e + 1) ∧
      (num (W0 ++ (a :: U1 ++ a' :: U2)) : ℤ) = num W0 * q * (J * e + 1) + J * H := by
  have hq0 : (2 : ℤ) ≤ q := by exact_mod_cast hq2
  have hH0 : (1 : ℤ) ≤ H := by exact_mod_cast hH
  have hl0 : (den' W0 : ℤ) ≤ q := by rw [← hq]; exact_mod_cast den'_le_den h0
  obtain ⟨a, U1, a0, p1, l1, d1, e1⟩ := split_word (x := (q : ℤ) * e - den' W0 * H) (D := q * H)
    (by nlinarith) (by push_cast; nlinarith) (by push_cast; exact hc)
  have hdet1 := det_even l1
  have hl1 : (den' U1 : ℤ) ≤ q * H := by
    have := den'_le_den p1
    rw [d1] at this
    exact_mod_cast this
  have hlc : IsCoprime (den' U1 : ℤ) (q * H) := by
    have := isCoprime_den' (W := U1)
    rw [d1] at this
    exact_mod_cast this
  have c2 : IsCoprime (J - q * den' U1) ((q ^ 2 * H : ℕ) : ℤ) := by
    push_cast
    refine IsCoprime.mul_right (IsCoprime.pow_right ?_) ?_
    · have := (IsCoprime.add_mul_left_left_iff (z := -(den' U1 : ℤ))).2 hJq
      convert this using 1; ring
    · obtain ⟨j, hj⟩ := hHJ
      have h3 : IsCoprime ((q : ℤ) * den' U1) H := by
        refine IsCoprime.mul_left ?_ hlc.of_mul_right_right
        have h4 := hc.of_mul_right_right
        have h5 : IsCoprime ((q : ℤ) * e) H := by
          have := (IsCoprime.add_mul_right_left_iff (z := (den' W0 : ℤ))).2 h4
          convert this using 1; ring
        exact h5.of_mul_left_left
      have h4 := (IsCoprime.add_mul_left_left_iff (z := j)).2 h3.neg_left
      convert h4 using 1; rw [hj]; ring
  obtain ⟨a', U2, a0', p2, l2, d2, e2⟩ := split_word (x := J - q * den' U1) (D := q ^ 2 * H)
    (by nlinarith [Nat.mul_le_mul hq2 hq2]) (by
      push_cast
      have : (q : ℤ) * den' U1 ≤ q * (q * H) := by gcongr
      nlinarith) c2
  have hd1 : (den U1 : ℤ) = q * H := by rw [d1]; push_cast; ring
  have hd2 : (den U2 : ℤ) = q ^ 2 * H := by rw [d2]; push_cast; ring
  have hd0 : (den W0 : ℤ) = q := by rw [hq]
  have hdet0 := det_even he0
  rw [hd0] at hdet0
  rw [hd1] at hdet1
  push_cast at e1 e2
  -- the first column of the last three pieces
  have t1 : (den (a' :: U2) : ℤ) = J - q * den' U1 := by
    rw [den_cons]; push_cast; rw [hd2, e2]
  have t2 : (den (U1 ++ a' :: U2) : ℤ) = q * (J * H) := by
    rw [den_append]; push_cast; rw [t1, num_cons, hd1, hd2]; ring
  have t3 : (num (U1 ++ a' :: U2) : ℤ) = J * num U1 + q := by
    rw [num_append]; push_cast; rw [t1, num_cons, hd2]
    linear_combination q * hdet1
  have t4 : (den (a :: U1 ++ a' :: U2) : ℤ) = J * (q * e - den' W0 * H) + q := by
    rw [List.cons_append, den_cons]; push_cast; rw [t2, t3, e1]; ring
  have t5 : (num (a :: U1 ++ a' :: U2) : ℤ) = q * (J * H) := by
    rw [List.cons_append, num_cons, t2]
  refine ⟨a, U1, a', U2, a0, a0', p1, p2, l1, l2, d1, d2, ?_, ?_, ?_, ?_⟩
  · refine ⟨-a, ?_⟩; rw [e1]; push_cast; ring
  · refine ⟨-a', ?_⟩; rw [e2]; push_cast; ring
  · rw [den_append]; push_cast; rw [t4, t5, hd0]; ring
  · rw [num_append]; push_cast; rw [t4, t5]
    linear_combination J * H * hdet0

/-! ### Discrepancy of the appended word -/

/-- Every prefix has discrepancy at most `ε` times its length plus a constant. -/
def Ctl (F : Finset (List ℕ)) (ε K : ℝ) (B : List ℕ) : Prop :=
  ∀ Y, Y <+: B → ∀ w ∈ F, |disc w Y| ≤ ε * Y.length + K

theorem Ctl.append {F : Finset (List ℕ)} {ε K K' : ℝ} {B B' : List ℕ} {h : ℕ}
    (hh : ∀ w ∈ F, w.length ≤ h) (hK' : 0 ≤ K')
    (h1 : Ctl F ε K B) (h2 : Ctl F ε K' B') : Ctl F ε (K + K' + h) (B ++ B') := by
  intro Y hY w hw
  have hh0 : (0 : ℝ) ≤ h := by positivity
  rcases le_or_gt Y.length B.length with hl | hl
  · have := h1 Y (List.prefix_of_prefix_length_le hY (List.prefix_append _ _) hl) w hw
    linarith
  · obtain ⟨Z, rfl⟩ : B <+: Y := List.prefix_of_prefix_length_le (List.prefix_append _ _) hY hl.le
    rw [List.prefix_append_right_inj] at hY
    have a1 := h1 B List.prefix_rfl w hw
    have a2 := h2 Z hY w hw
    have a3 := abs_disc_append w B Z
    have a4 : (w.length : ℝ) ≤ h := by exact_mod_cast hh w hw
    rw [List.length_append]
    push_cast
    rw [abs_le] at a1 a2 a3 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

theorem ctl_single {F : Finset (List ℕ)} (hF : ∀ w ∈ F, Pos w) {ε : ℝ} (hε : 0 ≤ ε) (a : ℕ) :
    Ctl F ε 1 [a] := by
  intro Y hY w hw
  have h1 := abs_disc_le (hF w hw) Y
  have h2 : (Y.length : ℝ) ≤ 1 := by exact_mod_cast hY.length_le
  have : 0 ≤ ε * Y.length := by positivity
  linarith

theorem Good.ctl {F : Finset (List ℕ)} (hF : ∀ w ∈ F, Pos w) {ε : ℝ} (hε : 0 ≤ ε) {L N : ℕ}
    {B : List ℕ} (h : Good F ε L N B) : Ctl F ε L B := by
  intro Y hY w hw
  have hL : (0 : ℝ) ≤ L := by positivity
  rcases le_or_gt L Y.length with hl | hl
  · linarith [h.2 Y hY hl w hw]
  · have h1 := abs_disc_le (hF w hw) Y
    have h2 : (Y.length : ℝ) ≤ L := by exact_mod_cast hl.le
    have : 0 ≤ ε * Y.length := by positivity
    linarith

/-! ### Counting the choices -/

theorem inv_dvd {D l l' h h' : ℤ} (h1 : D ∣ l * h + 1) (h2 : D ∣ l' * h' + 1) (h3 : D ∣ h - h') :
    D ∣ l - l' := by
  have : l - l' = l * (l' * h' + 1) - l' * (l * h + 1) + l * l' * (h - h') := by ring
  rw [this]
  exact dvd_add (dvd_sub (h2.mul_left _) (h1.mul_left _)) (h3.mul_left _)

theorem det_dvd {W : List ℕ} (h : W.length % 2 = 0) : (den W : ℤ) ∣ den' W * num W + 1 :=
  ⟨num' W, by linear_combination -det_even h⟩

theorem mod_eq_of_dvd {q a b : ℕ} (h : (q : ℤ) ∣ a - b) : a % q = b % q :=
  (Nat.modEq_iff_dvd.2 h).symm

/-- Two of the parameters give good words. The parameters are the units in an interval of length
`H`, and the words have the residues of display (9). -/
theorem exists_two_good {q H : ℕ} (hq : 0 < q) (hH : 100 ≤ H) {l0 k J : ℤ} {e : ℕ → ℤ}
    (hk : IsCoprime k H)
    (he : ∀ v ∈ (Ico H (2 * H)).filter fun v => Nat.Coprime v H, (H : ℤ) ∣ e v + k * v)
    (hcard : (#{v ∈ Ico H (2 * H) | ¬ Nat.Coprime v H} : ℝ) ≤ H / 25)
    {U1 U2 : ℕ → List ℕ}
    (hU : ∀ v ∈ (Ico H (2 * H)).filter fun v => Nat.Coprime v H, Pos (U1 v) ∧ Pos (U2 v) ∧
      (U1 v).length % 2 = 0 ∧ (U2 v).length % 2 = 0 ∧ den (U1 v) = q * H ∧ den (U2 v) = q ^ 2 * H ∧
      ((q * H : ℕ) : ℤ) ∣ num (U1 v) - (q * e v - l0 * H) ∧
      ((q ^ 2 * H : ℕ) : ℤ) ∣ num (U2 v) - (J - q * den' (U1 v)))
    (P1 P2 : List ℕ → Prop)
    (h1 : ∀ (G : Finset (List ℕ)) (c c' : ℕ), Fam q H c G → (∀ W ∈ G, den' W % q = c') →
      ∀ [DecidablePred fun W => ¬ P1 W], (#(G.filter fun W => ¬ P1 W) : ℝ) ≤ 2 * H / 25)
    (h2 : ∀ (G : Finset (List ℕ)) (c c' : ℕ), Fam (q ^ 2) H c G →
      (∀ W ∈ G, den' W % (q ^ 2) = c') →
      ∀ [DecidablePred fun W => ¬ P2 W], (#(G.filter fun W => ¬ P2 W) : ℝ) ≤ 2 * H / 25) :
    ∃ v1 v2, v1 ≠ v2 ∧ ∀ v, v = v1 ∨ v = v2 →
      v ∈ (Ico H (2 * H)).filter (fun v => Nat.Coprime v H) ∧ P1 (U1 v) ∧ P2 (U2 v) := by
  classical
  have hH0 : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  set V := (Ico H (2 * H)).filter fun v => Nat.Coprime v H with hV
  -- residues
  have r1 : ∀ v ∈ V, ∀ v' ∈ V, (q : ℤ) ∣ num (U1 v) - num (U1 v') := by
    intro v hv v' hv'
    have a1 := (Int.natCast_dvd_natCast.2 (dvd_mul_right q H)).trans (hU v hv).2.2.2.2.2.2.1
    have a2 := (Int.natCast_dvd_natCast.2 (dvd_mul_right q H)).trans (hU v' hv').2.2.2.2.2.2.1
    have a3 : (q : ℤ) ∣ q * (e v - e v') := dvd_mul_right _ _
    convert (dvd_sub a1 a2).add a3 using 1; ring
  have dd1 : ∀ v ∈ V, ((q * H : ℕ) : ℤ) ∣ den' (U1 v) * num (U1 v) + 1 := fun v hv => by
    have := det_dvd (hU v hv).2.2.1
    rwa [(hU v hv).2.2.2.2.1] at this
  have dd2 : ∀ v ∈ V, ((q ^ 2 * H : ℕ) : ℤ) ∣ den' (U2 v) * num (U2 v) + 1 := fun v hv => by
    have := det_dvd (hU v hv).2.2.2.1
    rwa [(hU v hv).2.2.2.2.2.1] at this
  have r2 : ∀ v ∈ V, ∀ v' ∈ V, (q : ℤ) ∣ den' (U1 v) - den' (U1 v') := fun v hv v' hv' =>
    inv_dvd ((Int.natCast_dvd_natCast.2 (dvd_mul_right q H)).trans (dd1 v hv))
      ((Int.natCast_dvd_natCast.2 (dvd_mul_right q H)).trans (dd1 v' hv')) (r1 v hv v' hv')
  have r3 : ∀ v ∈ V, ∀ v' ∈ V, ((q ^ 2 : ℕ) : ℤ) ∣ num (U2 v) - num (U2 v') := by
    intro v hv v' hv'
    have a1 := (Int.natCast_dvd_natCast.2 (dvd_mul_right (q ^ 2) H)).trans (hU v hv).2.2.2.2.2.2.2
    have a2 := (Int.natCast_dvd_natCast.2 (dvd_mul_right (q ^ 2) H)).trans
      (hU v' hv').2.2.2.2.2.2.2
    have a3 : ((q ^ 2 : ℕ) : ℤ) ∣ q * (den' (U1 v) - den' (U1 v')) := by
      rw [pow_two]; push_cast; exact mul_dvd_mul_left _ (r2 v hv v' hv')
    convert dvd_sub (dvd_sub a1 a2) a3 using 1; ring
  have r4 : ∀ v ∈ V, ∀ v' ∈ V, ((q ^ 2 : ℕ) : ℤ) ∣ den' (U2 v) - den' (U2 v') := fun v hv v' hv' =>
    inv_dvd ((Int.natCast_dvd_natCast.2 (dvd_mul_right (q ^ 2) H)).trans (dd2 v hv))
      ((Int.natCast_dvd_natCast.2 (dvd_mul_right (q ^ 2) H)).trans (dd2 v' hv')) (r3 v hv v' hv')
  -- injectivity
  have inj0 : ∀ v ∈ V, ∀ v' ∈ V, ((q * H : ℕ) : ℤ) ∣ num (U1 v) - num (U1 v') → v = v' := by
    intro v hv v' hv' h
    have a1 := (hU v hv).2.2.2.2.2.2.1
    have a2 := (hU v' hv').2.2.2.2.2.2.1
    have a3 : ((q * H : ℕ) : ℤ) ∣ q * (e v - e v') := by
      convert (dvd_sub a2 a1).add h using 1; ring
    push_cast at a3
    have a4 : (H : ℤ) ∣ e v - e v' :=
      (mul_dvd_mul_iff_left (by exact_mod_cast hq.ne')).1 a3
    have a5 : (H : ℤ) ∣ k * ((v : ℤ) - v') := by
      convert dvd_sub (dvd_sub (he v hv) (he v' hv')) a4 using 1; ring
    have a6 : (H : ℤ) ∣ (v : ℤ) - v' := hk.symm.dvd_of_dvd_mul_left a5
    rw [hV, mem_filter, mem_Ico] at hv hv'
    have a7 := mod_eq_of_dvd a6
    have b1 := Nat.mod_eq_sub_mod hv.1.1
    have b2 := Nat.mod_eq_sub_mod hv'.1.1
    rw [Nat.mod_eq_of_lt (by omega : v - H < H)] at b1
    rw [Nat.mod_eq_of_lt (by omega : v' - H < H)] at b2
    omega
  have inj1 : Set.InjOn U1 V := by
    intro v hv v' hv' h
    exact inj0 v hv v' hv' (by rw [h, sub_self]; exact dvd_zero _)
  have inj2 : Set.InjOn U2 V := by
    intro v hv v' hv' h
    have a1 := (hU v hv).2.2.2.2.2.2.2
    have a2 := (hU v' hv').2.2.2.2.2.2.2
    rw [h] at a1
    have a3 : ((q ^ 2 * H : ℕ) : ℤ) ∣ q * (den' (U1 v) - den' (U1 v')) := by
      convert dvd_sub a1 a2 using 1; ring
    have a4 : ((q * H : ℕ) : ℤ) ∣ den' (U1 v) - den' (U1 v') := by
      have e1 : ((q ^ 2 * H : ℕ) : ℤ) = q * ((q * H : ℕ) : ℤ) := by push_cast; ring
      rw [e1] at a3
      exact (mul_dvd_mul_iff_left (by exact_mod_cast hq.ne')).1 a3
    refine inj0 v hv v' hv' (inv_dvd ?_ ?_ a4)
    · have := dd1 v hv; rwa [mul_comm (den' (U1 v) : ℤ)] at this
    · have := dd1 v' hv'; rwa [mul_comm (den' (U1 v') : ℤ)] at this
  have hVc : (H : ℝ) - H / 25 ≤ #V := by
    have h : #V + #{v ∈ Ico H (2 * H) | ¬ Nat.Coprime v H} = #(Ico H (2 * H)) :=
      card_filter_add_card_filter_not (s := Ico H (2 * H)) (fun v => Nat.Coprime v H)
    rw [Nat.card_Ico, (by omega : 2 * H - H = H)] at h
    have h' : (#V : ℝ) + #{v ∈ Ico H (2 * H) | ¬ Nat.Coprime v H} = H := by exact_mod_cast h
    linarith
  have hVne : V.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < #V := by linarith
    exact_mod_cast this
  obtain ⟨v0, hv0⟩ := hVne
  have b1 := h1 (V.image U1) (num (U1 v0) % q) (den' (U1 v0) % q)
    ⟨by simpa using fun v hv => (hU v hv).1, by simpa using fun v hv => (hU v hv).2.2.1,
      by simpa using fun v hv => (hU v hv).2.2.2.2.1,
      by simpa using fun v hv => mod_eq_of_dvd (r1 v hv v0 hv0)⟩
    (by simpa using fun v hv => mod_eq_of_dvd (r2 v hv v0 hv0))
  have b2 := h2 (V.image U2) (num (U2 v0) % q ^ 2) (den' (U2 v0) % q ^ 2)
    ⟨by simpa using fun v hv => (hU v hv).2.1, by simpa using fun v hv => (hU v hv).2.2.2.1,
      by simpa using fun v hv => (hU v hv).2.2.2.2.2.1,
      by simpa using fun v hv => mod_eq_of_dvd (r3 v hv v0 hv0)⟩
    (by simpa using fun v hv => mod_eq_of_dvd (r4 v hv v0 hv0))
  rw [filter_image, card_image_of_injOn (inj1.mono fun x hx => (mem_filter.1 (mem_coe.1 hx)).1)] at b1
  rw [filter_image, card_image_of_injOn (inj2.mono fun x hx => (mem_filter.1 (mem_coe.1 hx)).1)] at b2
  have hcov : V ⊆ (V.filter fun v => P1 (U1 v) ∧ P2 (U2 v)) ∪
      ((V.filter fun v => ¬ P1 (U1 v)) ∪ V.filter fun v => ¬ P2 (U2 v)) := by
    intro v hv
    simp only [mem_union, mem_filter]
    tauto
  have hc := (card_le_card hcov).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  have hc' : (#V : ℝ) ≤ #(V.filter fun v => P1 (U1 v) ∧ P2 (U2 v)) +
      (#(V.filter fun v => ¬ P1 (U1 v)) + #(V.filter fun v => ¬ P2 (U2 v))) := by exact_mod_cast hc
  have hH100 : (100 : ℝ) ≤ H := by exact_mod_cast hH
  have h2' : (1 : ℝ) < #(V.filter fun v => P1 (U1 v) ∧ P2 (U2 v)) := by linarith
  obtain ⟨v1, hv1, v2, hv2, hne⟩ := one_lt_card.1 (by exact_mod_cast h2' :
    1 < #(V.filter fun v => P1 (U1 v) ∧ P2 (U2 v)))
  refine ⟨v1, v2, hne, ?_⟩
  rintro v (rfl | rfl)
  · exact mem_filter.1 hv1
  · exact mem_filter.1 hv2

theorem size_C {X q C : ℤ} {r s : ℕ} (hq : 2 ≤ q) (hX : 4 * q ≤ X) (hrs : 4 ≤ r + s)
    (h : C * (X + 1) ^ 2 = (X ^ r + 1) * (X ^ s + 1)) : 2 * q ^ 2 ≤ C := by
  have hX1 : (1 : ℤ) ≤ X := by linarith
  have h2 : X ^ 4 ≤ (X ^ r + 1) * (X ^ s + 1) := by
    calc X ^ 4 ≤ X ^ (r + s) := pow_le_pow_right₀ hX1 hrs
      _ = X ^ r * X ^ s := pow_add _ _ _
      _ ≤ _ := by gcongr <;> linarith
  by_contra hcon
  have h5 : C * (X + 1) ^ 2 ≤ 2 * q ^ 2 * (X + 1) ^ 2 :=
    mul_le_mul_of_nonneg_right (not_le.1 hcon).le (by positivity)
  have h6 : (4 * q) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith) hX 2
  have h7 : (X + 1) ^ 2 ≤ (2 * X) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h8 : 2 * q ^ 2 * (X + 1) ^ 2 ≤ 2 * q ^ 2 * (2 * X) ^ 2 :=
    mul_le_mul_of_nonneg_left h7 (by positivity)
  have h9 : (4 * q) ^ 2 * X ^ 2 ≤ X ^ 2 * X ^ 2 := mul_le_mul_of_nonneg_right h6 (by positivity)
  have h10 : 0 < q ^ 2 * X ^ 2 := by positivity
  linarith

theorem size_e {X J H e : ℤ} {r s v : ℕ} (hX : 4 ≤ X) (hr : 1 ≤ r) (hs : 1 ≤ s) (hv : 2 ≤ v)
    (hJ : 0 < J) (h : J * H = (X ^ r + 1) * (X ^ s + 1))
    (he : X ^ (2 * (r * s) * v) - 1 = J * e) : 2 * H ≤ e := by
  have h1 : 2 * (J * H) + 1 ≤ X ^ (2 * (r * s) * v) := by
    rw [h]
    have a1 : (1 : ℤ) ≤ X ^ r := one_le_pow₀ (by linarith)
    have a2 : (1 : ℤ) ≤ X ^ s := one_le_pow₀ (by linarith)
    have a3 : (X ^ r + 1) * (X ^ s + 1) ≤ 4 * X ^ (r + s) := by rw [pow_add]; nlinarith
    have a4 : X ^ (r + s + 2) ≤ X ^ (2 * (r * s) * v) := by
      refine pow_le_pow_right₀ (by linarith) ?_
      have : 2 * (r * s) * 2 ≤ 2 * (r * s) * v := Nat.mul_le_mul_left _ hv
      nlinarith
    have a5 : (1 : ℤ) ≤ X ^ (r + s) := one_le_pow₀ (by linarith)
    have a6 : X ^ (r + s) * 4 ^ 2 ≤ X ^ (r + s + 2) := by
      rw [pow_add _ (r + s) 2]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hX 2) (by linarith)
    linarith
  by_contra hcon
  have h3 : J * e < J * (2 * H) := mul_lt_mul_of_pos_left (not_le.1 hcon) hJ
  linarith

/-- The step of the construction. The constant `K` depends only on the tests and the tolerance. The
two parameters `v` give the two branches. -/
theorem exists_step (F : Finset (List ℕ)) (hF : ∀ w ∈ F, Pos w ∧ w ≠ [] ∧ w.reverse ∈ F)
    {ε : ℝ} (hε : 0 < ε) : ∃ K : ℕ, ∀ (b : ℕ) (W0 : List ℕ) (m r s N0 : ℕ), 2 ≤ b → Pos W0 →
      W0.length % 2 = 0 → den W0 = b ^ m → 0 < m → Odd r → Odd s → Nat.Coprime r s → r < s →
      ∃ d v1 v2, N0 ≤ d ∧ v1 ≠ v2 ∧ ∀ v, v = v1 ∨ v = v2 → N0 ≤ v ∧ ∃ B, N0 ≤ B.length ∧ Pos B ∧
        B.length % 2 = 0 ∧ Ctl F ε K B ∧ den (W0 ++ B) = b ^ (2 * m + 2 * (r * s) * d * v) ∧
        num (W0 ++ B) = num W0 * b ^ (m + 2 * (r * s) * d * v) +
          (b ^ (d * r) + 1) * (b ^ (d * s) + 1) := by
  classical
  obtain ⟨L, hL⟩ := exists_good F hF hε
  set h := F.sup List.length
  have hh : ∀ w ∈ F, w.length ≤ h := fun w hw => le_sup (f := List.length) hw
  refine ⟨1 + (L + (1 + L + h) + h) + h, ?_⟩
  intro b W0 m r s N0 hb hp0 he0 hd0 hm hr hs hrs hlt
  set q := b ^ m with hq
  have hq2 : 2 ≤ q := hb.trans (Nat.le_self_pow hm.ne' b)
  obtain ⟨Ha, hHa⟩ := hL q (by omega) N0
  obtain ⟨Hb, hHb⟩ := hL (q ^ 2) (by positivity) N0
  obtain ⟨k, hk⟩ : ∃ k, b ^ 25 + 4 * q + r * s + 2 * Ha + 2 * Hb + 2 * N0 + 200 ≤ 2 ^ k :=
    ⟨_, Nat.lt_two_pow_self.le⟩
  set d := 2 ^ k with hd
  set X := b ^ d with hX
  have hXd : d < X := (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hb d)
  set g := Nat.gcd (X + 1) 2 with hg
  obtain ⟨H, hH⟩ : g ∣ X + 1 := Nat.gcd_dvd_left _ _
  obtain ⟨κ, hκ⟩ : g ∣ 2 := Nat.gcd_dvd_right _ _
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ two_pos
  have hg2 : g ≤ 2 := Nat.le_of_dvd two_pos (Nat.gcd_dvd_right _ _)
  have hHX : X + 1 ≤ 2 * H := by rw [hH]; exact Nat.mul_le_mul_right _ hg2
  have hHodd : Odd H := by
    rcases (by omega : g = 1 ∨ g = 2) with h1 | h1
    · rw [h1, one_mul] at hH
      rw [← hH, ← Nat.coprime_two_right]
      exact h1
    · have hbo : Odd b := by
        rw [← Nat.not_even_iff_odd]
        intro hbe
        have h2 : 2 ∣ X := (even_iff_two_dvd.1 hbe).trans (dvd_pow_self b (by positivity))
        have h3 : 2 ∣ X + 1 := h1 ▸ Nat.gcd_dvd_left (X + 1) 2
        omega
      have h4 : X % 4 = 1 := by
        have : d = 2 * 2 ^ (k - 1) := by
          rw [hd, ← pow_succ', Nat.sub_add_cancel]
          by_contra hk0
          have : k = 0 := by omega
          rw [this] at hd
          omega
        rw [hX, this, pow_mul, Nat.pow_mod]
        have : b ^ 2 % 4 = 1 := by
          obtain ⟨c, rfl⟩ := hbo
          have : (2 * c + 1) ^ 2 = 4 * (c * c + c) + 1 := by ring
          omega
        rw [this, one_pow]
        rfl
      rw [h1] at hH
      rw [Nat.odd_iff]
      omega
  have hHb' : Nat.Coprime b H := by
    have h1 : Nat.Coprime X (X + 1) := by simp
    exact (Nat.Coprime.coprime_dvd_left (dvd_pow_self b (by positivity)) h1).coprime_dvd_right
      ⟨g, by rw [hH, mul_comm]⟩
  have hbX : ((b : ℕ) : ℤ) ∣ X := Int.natCast_dvd_natCast.2 (dvd_pow_self b (by positivity))
  have hqHc : IsCoprime (q : ℤ) H := Nat.isCoprime_iff_coprime.2 (hHb'.pow_left m)
  have hκH : IsCoprime (κ : ℤ) H := by
    refine Nat.isCoprime_iff_coprime.2 (Nat.Coprime.coprime_dvd_left (Dvd.intro_left g hκ.symm) ?_)
    exact Nat.coprime_two_left.2 hHodd
  -- the pattern
  have hAZ : (X : ℤ) + 1 = g * H := by exact_mod_cast hH
  have hgκ : (g : ℤ) * κ = 2 := by exact_mod_cast hκ.symm
  have hrsA : IsCoprime ((r * s : ℕ) : ℤ) ((X : ℤ) + 1) := by
    have h0 : Nat.Coprime (r * s) (X + 1) := by
      refine Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp h1 h2 => ?_)
      have hrs0 : 0 < r * s := Nat.mul_pos hr.pos hs.pos
      have hp2 : p ≠ 2 := by
        rintro rfl
        exact (Nat.not_even_iff_odd.2 (hr.mul hs)) (even_iff_two_dvd.2 h2)
      have := prime_factor_large hp hp2 h1
      have := Nat.le_of_dvd hrs0 h2
      omega
    exact_mod_cast Nat.isCoprime_iff_coprime.2 h0
  have hX0 : (0 : ℤ) < X := by exact_mod_cast (by omega : 0 < X)
  choose e he1 he2 using fun v => pow_pattern hX0 hAZ hgκ hr hs hrs hrsA v
  set J : ℤ := alt X r * alt X s * g ^ 2 * H with hJ
  have hPi : J * H = (X ^ r + 1) * (X ^ s + 1) := by
    rw [← mul_alt _ hr, ← mul_alt _ hs, hAZ, hJ]; ring
  have hH0 : (0 : ℤ) < H := by exact_mod_cast (by omega : 0 < H)
  have hg0' : (1 : ℤ) ≤ g := by exact_mod_cast hg0
  have hX4 : (4 * q : ℤ) ≤ X := by exact_mod_cast (by omega : 4 * q ≤ X)
  have hr1 : 1 ≤ r := hr.pos
  have hs3 : 3 ≤ s := by obtain ⟨u, rfl⟩ := hs; obtain ⟨u', rfl⟩ := hr; omega
  have hJ0 : 0 < J := by
    have : 0 < J * H := by rw [hPi]; positivity
    exact (mul_pos_iff_of_pos_right hH0).1 this
  have hC2 : 2 * (q : ℤ) ^ 2 ≤ alt X r * alt X s := by
    refine size_C (by exact_mod_cast hq2) hX4 (by omega : 4 ≤ r + s) ?_
    rw [← mul_alt _ hr, ← mul_alt _ hs]; ring
  have hJbig : 2 * (q : ℤ) ^ 2 * H ≤ J := by
    have h0 : (0 : ℤ) ≤ alt X r * alt X s := le_trans (by positivity) hC2
    have h1 : (1 : ℤ) ≤ g ^ 2 := one_le_pow₀ hg0'
    have h2 : alt X r * alt X s * 1 ≤ alt X r * alt X s * (g : ℤ) ^ 2 :=
      mul_le_mul_of_nonneg_left h1 h0
    exact mul_le_mul_of_nonneg_right (hC2.trans (by linarith)) hH0.le
  have hJq : IsCoprime J q := by
    have h1 : IsCoprime (J * H) (b : ℤ) := by
      rw [hPi]
      have h2 : ∀ {n : ℕ}, 0 < n → IsCoprime ((X : ℤ) ^ n + 1) b := by
        intro n hn
        obtain ⟨u, hu⟩ := hbX.trans (dvd_pow_self (X : ℤ) hn.ne')
        rw [hu]
        exact ⟨1, -u, by ring⟩
      exact (h2 hr1).mul_left (h2 (by omega))
    rw [hq]; push_cast
    exact h1.of_mul_left_left.pow_right
  have hHJ : (H : ℤ) ∣ J := dvd_mul_left _ _
  have hebig : ∀ v, 2 ≤ v → 2 * (H : ℤ) ≤ e v := fun v hv =>
    size_e (by have : (2 : ℤ) ≤ q := by exact_mod_cast hq2
               linarith) hr1 (by omega) hv hJ0 hPi (he1 v)
  -- the words
  have hwords : ∀ v ∈ (Ico H (2 * H)).filter fun v => Nat.Coprime v H, _ := fun v hv => by
    rw [mem_filter, mem_Ico] at hv
    refine step_words hp0 he0 hd0 hq2 (by omega : 0 < H) (J := J) (e := e v) ?_ hJq hHJ
      (hebig v (by omega)) hJbig
    refine IsCoprime.mul_right ?_ ?_
    · have h1 : IsCoprime (den' W0 : ℤ) q := by have := isCoprime_den' (W := W0); rwa [hd0] at this
      have h2 := (IsCoprime.add_mul_left_left_iff (z := e v)).2 (h1.mul_left hqHc.symm).neg_left
      convert h2 using 1; ring
    · obtain ⟨u, hu⟩ := he2 v
      have h1 : IsCoprime ((v : ℕ) : ℤ) H := Nat.isCoprime_iff_coprime.2 hv.2
      have h2 := (IsCoprime.add_mul_left_left_iff (z := q * u - den' W0)).2
        (hqHc.mul_left (hκH.mul_left h1)).neg_left
      convert h2 using 1
      linear_combination q * hu
  choose! a U1 a' U2 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 using hwords
  obtain ⟨v1, v2, hne, hv⟩ := exists_two_good (q := q) (H := H) (l0 := den' W0) (k := κ) (J := J)
    (e := e) (by omega) (by omega) hκH (fun v _ => he2 v)
    (card_not_coprime (k := k) hb (by omega) (by omega) ⟨g, by rw [← hX, hH, mul_comm]⟩ hHodd)
    (fun v hv => ⟨w3 v hv, w4 v hv, w5 v hv, w6 v hv, w7 v hv, w8 v hv, w9 v hv, w10 v hv⟩)
    (Good F ε L N0) (Good F ε L N0)
    (hHa H (by omega)) (hHb H (by omega))
  refine ⟨d, v1, v2, by omega, hne, fun v hvv => ?_⟩
  obtain ⟨hvV, g1, g2⟩ := hv v hvv
  have hvH := mem_Ico.1 (mem_filter.1 hvV).1
  have hpw : (J * e v + 1) = ((b ^ (2 * (r * s) * d * v) : ℕ) : ℤ) := by
    have := he1 v
    rw [show (J * e v + 1) = (X : ℤ) ^ (2 * (r * s) * v) by linarith, hX]
    push_cast
    rw [← pow_mul]
    congr 1; ring
  refine ⟨by omega, a v :: U1 v ++ a' v :: U2 v, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := g1.1
    simp only [List.length_append, List.length_cons]; omega
  · exact (Pos.cons (w1 v hvV) (w3 v hvV)).append (Pos.cons (w2 v hvV) (w4 v hvV))
  · have := w5 v hvV
    have := w6 v hvV
    simp only [List.length_append, List.length_cons]; omega
  · have hFp : ∀ w ∈ F, Pos w := fun w hw => (hF w hw).1
    have c1 := ctl_single hFp hε.le (a v)
    have c2 := ctl_single hFp hε.le (a' v)
    have hL0 : (0 : ℝ) ≤ L := by positivity
    have hh0 : (0 : ℝ) ≤ h := by positivity
    have c3 := Ctl.append hh hL0 c2 (g2.ctl hFp hε.le)
    have c4 := Ctl.append hh (by positivity) (g1.ctl hFp hε.le) c3
    have c5 := Ctl.append hh (by positivity) c1 c4
    have e1 : a v :: U1 v ++ a' v :: U2 v = [a v] ++ (U1 v ++ ([a' v] ++ U2 v)) := by simp
    rw [e1]
    push_cast
    exact c5
  · have h1 := w11 v hvV
    rw [hpw] at h1
    have h2 : den (W0 ++ (a v :: U1 v ++ a' v :: U2 v)) = q ^ 2 * b ^ (2 * (r * s) * d * v) := by
      exact_mod_cast h1
    rw [h2, hq, ← pow_mul, ← pow_add]
    congr 1; ring
  · have h1 := w12 v hvV
    rw [hpw, hPi, hX] at h1
    have h2 : num (W0 ++ (a v :: U1 v ++ a' v :: U2 v)) =
        num W0 * q * b ^ (2 * (r * s) * d * v) + ((b ^ d) ^ r + 1) * ((b ^ d) ^ s + 1) := by
      exact_mod_cast h1
    rw [h2, hq, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]

end QueffelecContinuedFractionNormal

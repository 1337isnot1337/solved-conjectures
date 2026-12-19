import Conjectures.FuTangHanZengGamma.Groups
import Conjectures.FuTangHanZengGamma.Weights

/-!
# The excedance polynomial of a group

Fix a key `(r, D, K)` realised by a good pair `x₀`. The words with this key are in bijection
(`encT`, `dec`) with the triples `(S, λ, ρ)` where `S` is a set of mixed central indices (the
indices where the position word has the letter A), and `λ`, `ρ` are ballot paths of length `r`
ending at heights `a + M - #S` and `a + #S` (`Tset`). On a group the excedance number is
`(n - L)/2` plus the number of active indices of a fixed colour (`excW_eq`). Hence the group
polynomial is `X^{(n-L)/2} · binPoly L (forgetN (M - L) w)` with `w = ballotWeight r a M`
(`group_sum_eq`), which is γ-positive with centre `n/2` (`group_gammaNonneg`).
-/

namespace FtzGamma

open Finset Polynomial

variable {n : ℕ}

/-- The words of a group, with all the data of the key. -/
structure GroupCtx (x : Word n) (r : ℕ) (D : ℕ → ℕ) (K : ℤ) : Prop where
  good : x ∈ goodWords n
  hr : rr x = r
  hD : central x r = D
  hK : Hh x r + Jh x r = K

/-- The orientation of `x`: the mixed central indices where the position word has letter A. -/
noncomputable def orient (n r : ℕ) (D : ℕ → ℕ) (x : Word n) : Finset ℕ := by
  classical exact (mixedSet n r D).filter fun j => bit x.1 j = 1

lemma mem_orient {r : ℕ} {D : ℕ → ℕ} {x : Word n} {j : ℕ} :
    j ∈ orient n r D x ↔ j ∈ mixedSet n r D ∧ bit x.1 j = 1 := by
  classical
  simp [orient]

lemma orient_subset {r : ℕ} {D : ℕ → ℕ} (x : Word n) : orient n r D x ⊆ mixedSet n r D :=
  fun _ hj => (mem_orient.mp hj).1

lemma sum_bit_eq_card (p : Fin n → Bool) (A : Finset ℕ) :
    ∑ j ∈ A, bit p j = (A.filter fun j => bit p j = 1).card := by
  rw [card_filter]
  refine sum_congr rfl fun j _ => ?_
  rcases bit_eq_zero_or_one p j with h | h <;> simp [h]

lemma sum_one_sub_bit_eq_card (p : Fin n → Bool) (A : Finset ℕ) :
    ∑ j ∈ A, (1 - bit p j) = (A.filter fun j => ¬bit p j = 1).card := by
  rw [card_filter]
  refine sum_congr rfl fun j _ => ?_
  rcases bit_eq_zero_or_one p j with h | h <;> simp [h]

lemma mixedSet_le {r : ℕ} {D : ℕ → ℕ} {j : ℕ} (h : j ∈ mixedSet n r D) :
    (r ≤ j ∧ j < n - r) ∧ D (j - r) = 1 := by
  simpa [mixedSet] using h

namespace GroupCtx

variable {x y : Word n} {r : ℕ} {D : ℕ → ℕ} {K : ℤ}

lemma of_key (hx : x ∈ goodWords n) (h : key x = (r, D, K)) : GroupCtx x r D K := by
  simp only [key, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  subst h1
  exact ⟨hx, rfl, h2, h3⟩

lemma key_eq (c : GroupCtx x r D K) : key x = (r, D, K) := by
  obtain ⟨_, h1, h2, h3⟩ := c
  subst h1
  simp [key, h2, h3]

lemma two_r (c : GroupCtx x r D K) : 2 * r ≤ n := by
  have := two_rr_le x; rwa [c.hr] at this

lemma r_le (c : GroupCtx x r D K) : r ≤ n / 2 := by
  have := rr_le x; rwa [c.hr] at this

lemma bal (c : GroupCtx x r D K) : Balanced x := (mem_goodWords.mp c.good).1

lemma dyck (c : GroupCtx x r D K) : Dyck x := (mem_goodWords.mp c.good).2.1

lemma nofix (c : GroupCtx x r D K) : NoFix x := (mem_goodWords.mp c.good).2.2

lemma D_le (c : GroupCtx x r D K) (l : ℕ) : D l ≤ 2 := by
  rw [← c.hD]; exact central_le_two x r l

lemma D_zero (c : GroupCtx x r D K) {l : ℕ} (h : n - 2 * r ≤ l) : D l = 0 := by
  rw [← c.hD]; unfold central; rw [ite_eq_right (by omega)]

lemma D_eq (c : GroupCtx x r D K) {j : ℕ} (h1 : r ≤ j) (h2 : j < n - r) : D (j - r) = sv x j := by
  rw [← c.hD, central_sub h1 h2]

lemma bounds' (c : GroupCtx x r D K) :
    Phi x r ≤ 0 ∧ 0 ≤ Psi x r ∧ 0 ≤ Phi x (n - r) ∧ Psi x (n - r) ≤ 0 := by
  have := bounds c.good; rwa [c.hr] at this

lemma not_cut' (c : GroupCtx x r D K) {i : ℕ} (h1 : r < i) (h2 : i ≤ n / 2) :
    ¬(Phi x i ≤ 0 ∧ Psi x (n - i) ≤ 0) :=
  not_cut (by rw [c.hr]; exact h1) h2

lemma M_le_K (c : GroupCtx x r D K) : ((mixedSet n r D).card : ℤ) ≤ K := by
  have hk := K_cases c.good
  rw [c.hr, c.hK] at hk
  have hm := card_mixed_le x (Ico r (n - r))
  rw [filter_mixed c.hD] at hm
  rcases hk with h | h
  · rw [h]; exact hm.1
  · rw [h]; exact hm.2

lemma balance (c : GroupCtx x r D K) :
    2 * Hh x r = K + (mixedSet n r D).card - 2 * (orient n r D x).card := by
  classical
  have h1 := cnt_diff_eq x c.two_r
  have hb := c.bal
  unfold Balanced at hb
  rw [hb, sub_self, sum_bit_sub_eq, filter_mixed c.hD, filter_mixed' c.hD] at h1
  have := c.hK
  have ho : orient n r D x = (mixedSet n r D).filter fun j => bit x.1 j = 1 := by
    ext j; rw [mem_orient, mem_filter]
  rw [ho]
  linarith

lemma exists_a (c : GroupCtx x r D K) : ∃ a : ℕ, (2 * a : ℤ) = K - (mixedSet n r D).card := by
  have h1 := c.balance
  have h2 := c.M_le_K
  have h3 : (orient n r D x).card ≤ (mixedSet n r D).card := card_le_card (orient_subset x)
  refine ⟨(Hh x r + (orient n r D x).card - (mixedSet n r D).card).toNat, ?_⟩
  have : 0 ≤ Hh x r + (orient n r D x).card - (mixedSet n r D).card := by linarith
  rw [Int.toNat_of_nonneg this]
  linarith

lemma agree (c : GroupCtx x r D K) (c' : GroupCtx y r D K) {i : ℕ} (h1 : r ≤ i)
    (h2 : i ≤ n - r) : Phi y i = Phi x i ∧ Psi y i = Psi x i := by
  have hs : ∀ j, r ≤ j → j < n - r → sv y j = sv x j :=
    fun j a b => (c'.D_eq a b).symm.trans (c.D_eq a b)
  have hK : Hh y r + Jh y r = Hh x r + Jh x r := by rw [c.hK, c'.hK]
  exact ⟨Phi_agree c'.bal c.bal c.two_r hK hs h1 h2, Psi_agree c'.bal c.bal c.two_r hK hs h1 h2⟩

lemma act_eq (c : GroupCtx x r D K) (c' : GroupCtx y r D K) : act y = act x := by
  ext j
  obtain ⟨a1, a2, a3, a4⟩ := c.bounds'
  obtain ⟨b1, b2, b3, b4⟩ := c'.bounds'
  rw [mem_act_iff c'.two_r b1 b2 b3 b4, mem_act_iff c.two_r a1 a2 a3 a4]
  constructor
  · rintro ⟨hj, hs, hne⟩
    obtain ⟨e1, e2⟩ := c.agree c' (i := j + 1) (by omega) (by omega)
    refine ⟨hj, ?_, ?_⟩
    · rw [← c.D_eq hj.1 hj.2, c'.D_eq hj.1 hj.2]; exact hs
    · rwa [e1, e2] at hne
  · rintro ⟨hj, hs, hne⟩
    obtain ⟨e1, e2⟩ := c.agree c' (i := j + 1) (by omega) (by omega)
    refine ⟨hj, ?_, ?_⟩
    · rw [← c'.D_eq hj.1 hj.2, c.D_eq hj.1 hj.2]; exact hs
    · rwa [e1, e2]

lemma act_sub (c : GroupCtx x r D K) : act x ⊆ mixedSet n r D := by
  intro j hj
  obtain ⟨a1, a2, a3, a4⟩ := c.bounds'
  rw [mem_act_iff c.two_r a1 a2 a3 a4] at hj
  obtain ⟨⟨h1, h2⟩, hs, -⟩ := hj
  simp only [mixedSet, mem_filter, mem_Ico]
  exact ⟨⟨h1, h2⟩, by rw [c.D_eq h1 h2, hs]⟩

end GroupCtx

lemma card_act_le (x : Word n) : (act x).card ≤ n := by
  classical
  calc (act x).card ≤ (range n).card := card_le_card (by unfold act; exact filter_subset _ _)
    _ = n := card_range n

/-! ### The excedance number on a group -/

/-- All active indices use colour A (`Φ(j+1) ≤ 0`). -/
def alphaP (x : Word n) : Prop := ∀ j ∈ act x, Phi x (j + 1) ≤ 0

/-- The number of excedances among the active indices, as a function of the orientation. -/
noncomputable def eS (x₀ : Word n) (S : Finset ℕ) : ℕ := by
  classical exact if alphaP x₀ then (act x₀ ∩ S).card else (act x₀ \ S).card

section exc

variable {x x₀ : Word n} {r : ℕ} {D : ℕ → ℕ} {K : ℤ}

open Classical in
lemma ePos_act (c : GroupCtx x r D K) (c₀ : GroupCtx x₀ r D K) {j : ℕ} (hj : j ∈ act x₀) :
    ePos x j = if alphaP x₀ then bit x.1 j else 1 - bit x.1 j := by
  have hj' := hj
  obtain ⟨a1, a2, a3, a4⟩ := c₀.bounds'
  rw [mem_act_iff c₀.two_r a1 a2 a3 a4] at hj'
  obtain ⟨hjr, -, hne⟩ := hj'
  obtain ⟨e1, e2⟩ := c₀.agree c (i := j + 1) (by omega) (by omega)
  unfold ePos
  rw [e1, e2]
  by_cases hα : alphaP x₀
  · have hP := hα j hj
    have hQ : ¬0 ≤ Psi x₀ (j + 1) := fun h => hne ⟨fun _ => h, fun _ => hP⟩
    rw [ite_eq_left hα]
    rcases bit_eq_zero_or_one x.1 j with h | h <;> simp [h, hP, hQ]
  · have hP : ¬Phi x₀ (j + 1) ≤ 0 := by
      intro hP
      apply hα
      intro j' hj'
      exact (act_uniform hj hj').mp hP
    have hQ : 0 ≤ Psi x₀ (j + 1) := by
      by_contra hQ; exact hne ⟨fun h => absurd h hP, fun h => absurd h hQ⟩
    rw [ite_eq_right hα]
    rcases bit_eq_zero_or_one x.1 j with h | h <;> simp [h, hP, hQ]

lemma sum_ePos_act (c : GroupCtx x r D K) (c₀ : GroupCtx x₀ r D K) :
    ∑ j ∈ act x₀, ePos x j = eS x₀ (orient n r D x) := by
  classical
  rw [sum_congr rfl fun j hj => ePos_act c c₀ hj]
  have hsub := c₀.act_sub
  unfold eS
  by_cases hα : alphaP x₀
  · simp only [ite_eq_left hα]
    rw [sum_bit_eq_card]
    congr 1
    ext j
    simp only [mem_filter, mem_inter, mem_orient]
    exact ⟨fun h => ⟨h.1, hsub h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  · simp only [ite_eq_right hα]
    rw [sum_one_sub_bit_eq_card]
    congr 1
    ext j
    simp only [mem_filter, mem_sdiff, mem_orient]
    exact ⟨fun h => ⟨h.1, fun h' => h.2 h'.2⟩, fun h => ⟨h.1, fun h' => h.2 ⟨hsub h.1, h'⟩⟩⟩

lemma excW_eq (c : GroupCtx x r D K) (c₀ : GroupCtx x₀ r D K) :
    2 * excW x + (act x₀).card = n + 2 * eS x₀ (orient n r D x) := by
  have h := two_mul_excW_add_card_act c.bal c.nofix
  rw [c₀.act_eq c, sum_ePos_act c c₀] at h
  exact h

lemma excW_eq' (c : GroupCtx x r D K) (c₀ : GroupCtx x₀ r D K) :
    excW x = (n - (act x₀).card) / 2 + eS x₀ (orient n r D x) := by
  have := excW_eq c c₀; have := card_act_le x₀; omega

end exc

/-! ### Decoding a triple -/

/-- A triple: orientation set, left path, right path. -/
abbrev Triple (r : ℕ) := Finset ℕ × (Fin r → Step) × (Fin r → Step)

/-- The position word decoded from a triple. -/
noncomputable def decP (n r : ℕ) (D : ℕ → ℕ) (t : Triple r) (j : ℕ) : Bool := by
  classical exact
    if j < r then (stepAt t.2.1 j).2
    else if n - r ≤ j then (stepAt t.2.2 (n - 1 - j)).1
    else decide (D (j - r) = 2 ∨ (D (j - r) = 1 ∧ j ∈ t.1))

/-- The value word decoded from a triple. -/
noncomputable def decW (n r : ℕ) (D : ℕ → ℕ) (t : Triple r) (j : ℕ) : Bool := by
  classical exact
    if j < r then (stepAt t.2.2 j).2
    else if n - r ≤ j then (stepAt t.2.1 (n - 1 - j)).1
    else decide (D (j - r) = 2 ∨ (D (j - r) = 1 ∧ j ∉ t.1))

/-- The pair of words decoded from a triple. -/
noncomputable def dec (n r : ℕ) (D : ℕ → ℕ) (t : Triple r) : Word n :=
  (fun j => decP n r D t j, fun j => decW n r D t j)

/-- The triple of a pair of words. -/
noncomputable def encT (x : Word n) (r : ℕ) (D : ℕ → ℕ) : Triple r :=
  (orient n r D x, lam x r, rho x r)

lemma bget_fin (p : Fin n → Bool) (j : Fin n) : bget p j = p j := by
  unfold bget bit; simp only [j.isLt, dite_true]; cases p j <;> rfl

section dec

variable {r : ℕ} {D : ℕ → ℕ} {t : Triple r}

lemma bit_dec1 {j : ℕ} (hj : j < n) : bit (dec n r D t).1 j = (decP n r D t j).toNat := by
  simp [bit, hj, dec]

lemma bit_dec2 {j : ℕ} (hj : j < n) : bit (dec n r D t).2 j = (decW n r D t j).toNat := by
  simp [bit, hj, dec]

lemma bget_dec1 {j : ℕ} (hj : j < n) : bget (dec n r D t).1 j = decP n r D t j := by
  unfold bget; rw [bit_dec1 hj]; cases decP n r D t j <;> simp

lemma bget_dec2 {j : ℕ} (hj : j < n) : bget (dec n r D t).2 j = decW n r D t j := by
  unfold bget; rw [bit_dec2 hj]; cases decW n r D t j <;> simp

lemma lam_dec (hr : 2 * r ≤ n) : lam (dec n r D t) r = t.2.1 := by
  funext l
  have hl := l.isLt
  simp only [lam]
  rw [bget_dec2 (by omega), bget_dec1 (by omega)]
  unfold decW decP
  rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left hl, show n - 1 - (n - 1 - l) = l by omega]
  simp [stepAt, hl]

lemma rho_dec (hr : 2 * r ≤ n) : rho (dec n r D t) r = t.2.2 := by
  funext l
  have hl := l.isLt
  simp only [rho]
  rw [bget_dec1 (by omega), bget_dec2 (by omega)]
  unfold decW decP
  rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left hl, show n - 1 - (n - 1 - l) = l by omega]
  simp [stepAt, hl]

lemma bit_dec1_central {j : ℕ} (h1 : r ≤ j) (h2 : j < n - r) :
    bit (dec n r D t).1 j = if D (j - r) = 2 ∨ (D (j - r) = 1 ∧ j ∈ t.1) then 1 else 0 := by
  classical
  rw [bit_dec1 (by omega)]
  unfold decP
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  split_ifs with h <;> simp [h]

lemma sv_dec {j : ℕ} (h1 : r ≤ j) (h2 : j < n - r) (hD : D (j - r) ≤ 2) :
    sv (dec n r D t) j = D (j - r) := by
  classical
  unfold sv
  rw [bit_dec1 (by omega), bit_dec2 (by omega)]
  unfold decP decW
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  generalize D (j - r) = d at hD ⊢
  interval_cases d <;> by_cases h : j ∈ t.1 <;> simp [h]

lemma orient_dec (hsub : t.1 ⊆ mixedSet n r D) : orient n r D (dec n r D t) = t.1 := by
  ext j
  rw [mem_orient]
  constructor
  · rintro ⟨hm, hb⟩
    obtain ⟨⟨h1, h2⟩, hD⟩ := mixedSet_le hm
    rw [bit_dec1_central h1 h2, hD] at hb
    by_contra hj
    simp [hj] at hb
  · intro hj
    obtain ⟨⟨h1, h2⟩, hD⟩ := mixedSet_le (hsub hj)
    refine ⟨hsub hj, ?_⟩
    rw [bit_dec1_central h1 h2, hD]
    simp [hj]

lemma central_dec (hD2 : ∀ l, D l ≤ 2) (hD0 : ∀ l, n - 2 * r ≤ l → D l = 0) :
    central (dec n r D t) r = D := by
  funext l
  unfold central
  split_ifs with h
  · rw [sv_dec (by omega) (by omega) (hD2 _), show r + l - r = l by omega]
  · exact (hD0 l (by omega)).symm

end dec

/-! ### The set of triples -/

open Classical in
/-- The triples of a group: `S ⊆ mixed`, two ballot paths ending at `a + M - #S` and `a + #S`. -/
noncomputable def Tset (n r : ℕ) (D : ℕ → ℕ) (a M : ℕ) : Finset (Triple r) :=
  ((mixedSet n r D).powerset ×ˢ (univ ×ˢ univ)).filter fun t =>
    Nonneg t.2.1 ∧ height t.2.1 r = ((a + M - t.1.card : ℕ) : ℤ) ∧
      Nonneg t.2.2 ∧ height t.2.2 r = ((a + t.1.card : ℕ) : ℤ)

lemma mem_Tset {r : ℕ} {D : ℕ → ℕ} {a M : ℕ} {t : Triple r} :
    t ∈ Tset n r D a M ↔ t.1 ⊆ mixedSet n r D ∧ Nonneg t.2.1 ∧
      height t.2.1 r = ((a + M - t.1.card : ℕ) : ℤ) ∧ Nonneg t.2.2 ∧
      height t.2.2 r = ((a + t.1.card : ℕ) : ℤ) := by
  classical
  simp [Tset]

section bij

variable {x x₀ : Word n} {r : ℕ} {D : ℕ → ℕ} {K : ℤ} {a : ℕ}

lemma encT_mem (c : GroupCtx x r D K) (ha : (2 * a : ℤ) = K - (mixedSet n r D).card) :
    encT x r D ∈ Tset n r D a (mixedSet n r D).card := by
  have hr := c.two_r
  have h1 := c.balance
  have h2 := c.hK
  have h3 : (orient n r D x).card ≤ (mixedSet n r D).card := card_le_card (orient_subset x)
  rw [mem_Tset]
  refine ⟨orient_subset x, (nonneg_lam_iff x (by omega)).mpr fun i hi => c.dyck i (by omega),
    ?_, (nonneg_rho_iff x (by omega)).mpr fun i hi => dyckAt'_of_dyck x c.bal c.dyck (by omega),
    ?_⟩
  · simp only [encT]
    rw [height_lam x (by omega) le_rfl]
    push_cast [show (orient n r D x).card ≤ a + (mixedSet n r D).card by omega]
    linarith
  · simp only [encT]
    rw [height_rho x (by omega) le_rfl]
    push_cast
    linarith

lemma dec_encT (c : GroupCtx x r D K) : dec n r D (encT x r D) = x := by
  have hr := c.two_r
  have hP : ∀ j : Fin n, decP n r D (encT x r D) j = x.1 j := by
    intro j
    have hj := j.isLt
    rw [← bget_fin x.1 j]
    unfold decP
    split_ifs with h1 h2
    · simp only [encT]; rw [stepAt_lam x h1]
    · simp only [encT]; rw [stepAt_rho x (by omega), show n - 1 - (n - 1 - j) = j by omega]
    · have hs := c.D_eq (j := j) (by omega) (by omega)
      have b1 := bit_le_one x.1 j
      have b2 := bit_le_one x.2 j
      simp only [encT, mem_orient, mixedSet, mem_filter, mem_Ico, bget]
      rw [hs]
      unfold sv at hs ⊢
      rcases bit_eq_zero_or_one x.1 j with h | h <;> rcases bit_eq_zero_or_one x.2 j with h' | h' <;>
        (simp [h, h']; try omega)
  have hW : ∀ j : Fin n, decW n r D (encT x r D) j = x.2 j := by
    intro j
    have hj := j.isLt
    rw [← bget_fin x.2 j]
    unfold decW
    split_ifs with h1 h2
    · simp only [encT]; rw [stepAt_rho x h1]
    · simp only [encT]; rw [stepAt_lam x (by omega), show n - 1 - (n - 1 - j) = j by omega]
    · have hs := c.D_eq (j := j) (by omega) (by omega)
      simp only [encT, mem_orient, mixedSet, mem_filter, mem_Ico, bget]
      rw [hs]
      unfold sv at hs ⊢
      rcases bit_eq_zero_or_one x.1 j with h | h <;> rcases bit_eq_zero_or_one x.2 j with h' | h' <;>
        (simp [h, h']; try omega)
  exact Prod.ext (funext hP) (funext hW)

lemma encT_dec {M : ℕ} {t : Triple r} (hr : 2 * r ≤ n) (ht : t ∈ Tset n r D a M) :
    encT (dec n r D t) r D = t := by
  have hsub := (mem_Tset.mp ht).1
  simp only [encT]
  rw [orient_dec hsub, lam_dec hr, rho_dec hr]

/-- The decoded word of a triple of a group belongs to the group. -/
lemma dec_ctx (c₀ : GroupCtx x₀ r D K) (ha : (2 * a : ℤ) = K - (mixedSet n r D).card)
    {t : Triple r} (ht : t ∈ Tset n r D a (mixedSet n r D).card) :
    GroupCtx (dec n r D t) r D K := by
  set y := dec n r D t with hy
  set M := (mixedSet n r D).card with hM
  have hr := c₀.two_r
  obtain ⟨hsub, hnl, hhl, hnr, hhr⟩ := mem_Tset.mp ht
  have hS : t.1.card ≤ M := card_le_card hsub
  have hl : lam y r = t.2.1 := lam_dec hr
  have hρ : rho y r = t.2.2 := rho_dec hr
  have hH : Hh y r = ((a + M - t.1.card : ℕ) : ℤ) := by
    rw [← height_lam y (by omega) le_rfl, hl, hhl]
  have hJ : Jh y r = ((a + t.1.card : ℕ) : ℤ) := by
    rw [← height_rho y (by omega) le_rfl, hρ, hhr]
  have hD : central y r = D := central_dec c₀.D_le fun l h => c₀.D_zero h
  have hK : Hh y r + Jh y r = K := by
    rw [hH, hJ]; push_cast [show t.1.card ≤ a + M by omega]; linarith
  have hb : Balanced y := by
    classical
    have h1 := cnt_diff_eq y hr
    rw [sum_bit_sub_eq, filter_mixed hD, filter_mixed' hD, hH, hJ] at h1
    have ho : ((mixedSet n r D).filter fun j => bit y.1 j = 1) = t.1 := by
      rw [← orient_dec (D := D) hsub]; ext j; rw [mem_filter, mem_orient]
    rw [ho] at h1
    push_cast [show t.1.card ≤ a + M by omega] at h1
    unfold Balanced
    omega
  have hs : ∀ j, r ≤ j → j < n - r → sv y j = sv x₀ j := fun j h1 h2 => by
    rw [← c₀.D_eq h1 h2]
    have := sv_dec (t := t) h1 h2 (c₀.D_le (j - r))
    rw [← hy] at this
    exact this
  have hK' : Hh y r + Jh y r = Hh x₀ r + Jh x₀ r := by rw [hK, c₀.hK]
  have hPhi : ∀ i, r ≤ i → i ≤ n - r → Phi y i = Phi x₀ i := fun i h1 h2 =>
    Phi_agree hb c₀.bal hr hK' hs h1 h2
  have hPsi : ∀ i, r ≤ i → i ≤ n - r → Psi y i = Psi x₀ i := fun i h1 h2 =>
    Psi_agree hb c₀.bal hr hK' hs h1 h2
  obtain ⟨a1, a2, a3, a4⟩ := c₀.bounds'
  -- central Dyck conditions
  have hcen : ∀ i, r ≤ i → 2 * i + 2 ≤ n → DyckAt y i ∧ DyckAt' y i := by
    intro i h1 h2
    have hnc := c₀.not_cut' (i := i + 1) (by omega) (by omega)
    rw [← hPhi (i + 1) (by omega) (by omega), ← hPsi (n - (i + 1)) (by omega) (by omega)] at hnc
    have s1 := slack_ge_Phi y hb h2
    have s2 := slack_ge_Psi y hb h2
    unfold DyckAt DyckAt'
    rcases not_and_or.mp hnc with h | h <;> constructor <;> omega
  have hdy : Dyck y := by
    intro i hi
    by_cases h1 : i < r
    · exact (nonneg_lam_iff y (by omega)).mp (hl ▸ hnl) i h1
    by_cases h2 : n - r ≤ i
    · rw [dyckAt_iff_dyckAt' y hb hi]
      exact (nonneg_rho_iff y (by omega)).mp (hρ ▸ hnr) (n - 1 - i) (by omega)
    by_cases h3 : 2 * i + 2 ≤ n
    · exact (hcen i (by omega) h3).1
    by_cases h4 : n = 2 * i + 1
    · rw [dyckAt_middle y hb h4, hPhi i (by omega) (by omega)]
      exact (dyckAt_middle x₀ c₀.bal h4).mp (c₀.dyck i hi)
    · rw [dyckAt_iff_dyckAt' y hb hi]
      exact (hcen (n - 1 - i) (by omega) (by omega)).2
  have hnf : NoFix y := by
    intro j hj
    by_cases h1 : j < r
    · have p1 := Phi_mono y (show j + 1 ≤ r by omega)
      have p2 := Psi_anti y (show j + 1 ≤ r by omega)
      have q1 := Phi_succ y j
      have q2 := Psi_succ y j
      rw [hPhi r le_rfl (by omega)] at p1
      rw [hPsi r le_rfl (by omega)] at p2
      have := sv_le_two y j
      constructor
      · rintro ⟨b1, b2, b3⟩
        have : sv y j = 2 := (sv_eq_two_iff y j).mpr ⟨b1, b2⟩
        rw [this] at q1; push_cast at q1; linarith
      · rintro ⟨b1, b2, b3⟩
        have : sv y j = 0 := (sv_eq_zero_iff y j).mpr ⟨b1, b2⟩
        rw [this] at q2; push_cast at q2; linarith
    by_cases h2 : n - r ≤ j
    · have p1 := Phi_mono y h2
      have p2 := Psi_anti y h2
      rw [hPhi (n - r) (by omega) le_rfl] at p1
      rw [hPsi (n - r) (by omega) le_rfl] at p2
      constructor
      · rintro ⟨-, -, b3⟩; linarith
      · rintro ⟨-, -, b3⟩; linarith
    · have hf := c₀.nofix j hj
      have e := hs j (by omega) (by omega)
      rw [hPhi j (by omega) (by omega), hPsi j (by omega) (by omega)]
      constructor
      · rintro ⟨b1, b2, b3⟩
        have : sv x₀ j = 2 := e ▸ (sv_eq_two_iff y j).mpr ⟨b1, b2⟩
        exact hf.1 ⟨((sv_eq_two_iff x₀ j).mp this).1, ((sv_eq_two_iff x₀ j).mp this).2, b3⟩
      · rintro ⟨b1, b2, b3⟩
        have : sv x₀ j = 0 := e ▸ (sv_eq_zero_iff y j).mpr ⟨b1, b2⟩
        exact hf.2 ⟨((sv_eq_zero_iff x₀ j).mp this).1, ((sv_eq_zero_iff x₀ j).mp this).2, b3⟩
  have hrr : rr y = r := by
    refine rr_eq_iff c₀.r_le ?_ fun i h1 h2 => ?_
    · rw [hPhi r le_rfl (by omega), hPsi (n - r) (by omega) le_rfl]; exact ⟨a1, a4⟩
    · rw [hPhi i (by omega) (by omega), hPsi (n - i) (by omega) (by omega)]
      exact c₀.not_cut' h1 h2
  exact ⟨mem_goodWords.mpr ⟨hb, hdy, hnf⟩, hrr, hD, hK⟩

end bij

/-! ### The group polynomial -/

lemma sum_Tset {r : ℕ} {D : ℕ → ℕ} {a M : ℕ} (g : Finset ℕ → ℚ[X]) :
    ∑ t ∈ Tset n r D a M, g t.1
      = ∑ S ∈ (mixedSet n r D).powerset,
          ((bal r (a + M - S.card) * bal r (a + S.card) : ℕ) : ℚ[X]) * g S := by
  classical
  rw [Tset, sum_filter, sum_product]
  refine sum_congr rfl fun S _ => ?_
  rw [← sum_filter]
  dsimp only
  rw [sum_const, nsmul_eq_mul]
  congr 2
  rw [← card_ballotSet, ← card_ballotSet, ← card_product]
  congr 1
  ext p
  simp [ballotSet, and_assoc]

open Classical in
theorem group_sum_eq {x₀ : Word n} {r : ℕ} {D : ℕ → ℕ} {K : ℤ} (c₀ : GroupCtx x₀ r D K) {a : ℕ}
    (ha : (2 * a : ℤ) = K - (mixedSet n r D).card) :
    ∑ x ∈ (goodWords n).filter (fun x => key x = (r, D, K)), (X : ℚ[X]) ^ excW x
      = X ^ ((n - (act x₀).card) / 2) * binPoly (act x₀).card
          (forgetN ((mixedSet n r D).card - (act x₀).card)
            (ballotWeight r a (mixedSet n r D).card)) := by
  classical
  set M := (mixedSet n r D).card with hM
  set L := (act x₀).card with hL
  have hr := c₀.two_r
  have hsub := c₀.act_sub
  rw [sum_nbij' (fun x => encT x r D) (dec n r D)
    (t := Tset n r D a M) (g := fun t => X ^ ((n - L) / 2) * X ^ eS x₀ t.1)
    (fun x hx => encT_mem (GroupCtx.of_key (mem_filter.mp hx).1 (mem_filter.mp hx).2) ha)
    (fun t ht => mem_filter.mpr ⟨(dec_ctx c₀ ha ht).good, (dec_ctx c₀ ha ht).key_eq⟩)
    (fun x hx => dec_encT (GroupCtx.of_key (mem_filter.mp hx).1 (mem_filter.mp hx).2))
    (fun t ht => encT_dec hr ht)
    (fun x hx => by
      rw [excW_eq' (GroupCtx.of_key (mem_filter.mp hx).1 (mem_filter.mp hx).2) c₀, pow_add]
      rfl)]
  rw [sum_Tset (fun S => X ^ ((n - L) / 2) * X ^ eS x₀ S)]
  have hw : ∀ S ∈ (mixedSet n r D).powerset,
      ((bal r (a + M - S.card) * bal r (a + S.card) : ℕ) : ℚ[X])
        = C (ballotWeight r a M S.card) := by
    intro S _
    rw [ballotWeight, ← Nat.cast_mul, C_eq_natCast]
  rw [sum_congr rfl fun S hS => by rw [hw S hS]]
  have hcomm : ∀ S : Finset ℕ, C (ballotWeight r a M S.card) * (X ^ ((n - L) / 2) * X ^ eS x₀ S)
      = X ^ ((n - L) / 2) * (X ^ eS x₀ S * C (ballotWeight r a M S.card)) := fun S => by ring
  simp only [hcomm]
  rw [← mul_sum]
  congr 1
  rw [← sum_powerset_eq_binPoly (mixedSet n r D) (act x₀) hsub]
  unfold eS
  by_cases hα : alphaP x₀
  · simp only [ite_eq_left hα]
  · simp only [ite_eq_right hα]
    refine sum_nbij' (fun U => mixedSet n r D \ U) (fun U => mixedSet n r D \ U)
      (fun U _ => mem_powerset.mpr sdiff_subset) (fun U _ => mem_powerset.mpr sdiff_subset)
      (fun U hU => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hU))
      (fun U hU => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hU)) fun U hU => ?_
    have hU := mem_powerset.mp hU
    have e1 : act x₀ \ U = act x₀ ∩ (mixedSet n r D \ U) := by
      ext j; simp only [mem_sdiff, mem_inter]
      exact ⟨fun h => ⟨h.1, hsub h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    have e2 : (mixedSet n r D \ U).card = M - U.card := card_sdiff_of_subset hU
    have hUM : U.card ≤ M := card_le_card hU
    rw [e1, e2, ballotWeight_symm hUM]

open Classical in
theorem group_gammaNonneg {x₀ : Word n} (hx₀ : x₀ ∈ goodWords n) :
    GammaNonneg n (∑ x ∈ (goodWords n).filter (fun x => key x = key x₀), (X : ℚ[X]) ^ excW x) := by
  set r := rr x₀
  set D := central x₀ r
  set K := Hh x₀ r + Jh x₀ r
  have c₀ : GroupCtx x₀ r D K := ⟨hx₀, rfl, rfl, rfl⟩
  obtain ⟨a, ha⟩ := c₀.exists_a
  have hkey : key x₀ = (r, D, K) := c₀.key_eq
  rw [hkey, group_sum_eq c₀ ha]
  set M := (mixedSet n r D).card
  set L := (act x₀).card
  have hLM : L ≤ M := card_le_card c₀.act_sub
  have hpar := excW_eq c₀ c₀
  have hLn := card_act_le x₀
  have hcone : Cone (L + (M - L)) 0 (ballotWeight r a M) := by
    rw [show L + (M - L) = M by omega]; exact Cone.ballotWeight r a M
  have := (Cone.forgetN hcone).gammaNonneg.X_pow_mul ((n - L) / 2)
  rwa [show L + 2 * ((n - L) / 2) = n by omega] at this

end FtzGamma

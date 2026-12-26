import Conjectures.CillerueloQuasiSidon.StageLeavePath
import Conjectures.CillerueloQuasiSidon.StageSameArith
import Conjectures.CillerueloQuasiSidon.StageSameLink
import Mathlib.Tactic

/-!
# The path through the unchanged stages after the stage with two labels

`exists_same_path`: `exists_leave_path` followed by `N` further stages of the layout `LeaveLayout`
(`SecPlane.leave`), the label ranges `cu + i n₃` and the slope ranges `m0 + i n₃` moving by one
block at each stage, joined by `same_link`. The shifts, `τ` and the enumerations are chosen from
the numbers of the boundaries (`exists_boundary_data_two`) before the stages. The last stage has
offsets towards a class `[c₁', c₁' + n₁')` and shifts given in advance.
-/

open Finset

namespace CillerueloQuasiSidon

set_option maxHeartbeats 16000000 in
theorem exists_same_path (e W : ℕ) (hW3 : 3 ≤ W) (heW : e ≤ W) (ε : ℝ) (p : ℕ)
    [Fact p.Prime] (n K : ℕ) (hn : 2 ≤ n) (h6n : 6 * n ≤ p) (hK : p ≤ K * n)
    (hWn : 448 * n * n ≤ 2 ^ W) (hn4 : n ≤ 4 ^ W)
    (he : 1 / (n : ℝ) + 1 / n + 1 / n + 2 * ε ≤ 1 / (e + 1))
    (P M Z : ℕ) [Fact P.Prime] (d : ℕ → ℤ × ℤ)
    (Hs Nd : ℕ) (hHs : 1 ≤ Hs) (hpNd : p ≤ Nd) (hSec : SecPlane P M Z d W ε Hs Nd)
    (hdetN : ∀ i < Nd, ∀ j < Nd, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0)
    (Q : ℕ) [Fact Q.Prime] (dQ : ℕ → ℤ × ℤ)
    (hdetQ : ∀ i < Nd, ∀ j < Nd, i ≠ j → det2 (dirZ Q dQ i) (dirZ Q dQ j) ≠ 0)
    (L : ℕ) [Fact L.Prime] (S E K' cu n₃ K₃ m0 : ℕ) (hS1 : 1 ≤ S) (hSH : S ≤ Hs) (hSE : S ≤ E)
    (hEK : E ≤ K' * S) (hLE : 2 * L ≤ E) (hEQ : E ≤ 4 * L * Q) (hRS : 4 * L ^ 2 ≤ E ^ 2)
    (hLS : 6 * n + 2 * S ≤ L) (hcuS : 3 * n + S ≤ cu)
    (het : 1 / (n : ℝ) + (if S = 1 then (0 : ℝ) else 1 / S) + 1 / n + 2 * ε ≤ 1 / (e + 1))
    (hn₃ : 2 ≤ n₃) (hn₃4 : n₃ ≤ 4 ^ W) (hLN : L ≤ Nd) (hK₃ : L ≤ K₃ * n₃)
    (hm0 : 6 * n ≤ m0)
    (hev : 1 / (n₃ : ℝ) + 1 / n₃ + 1 / n₃ + 2 * ε ≤ 1 / (e + 1))
    (N : ℕ) (hN : 1 ≤ N) (hcuNd : cu + (N + 2) * n₃ ≤ Nd) (hcuL : cu + (N + 1) * n₃ ≤ L)
    (hmp : m0 + (N + 1) * n₃ ≤ p)
    (c₁' n₁' : ℕ) (hc₁'Nd : c₁' + n₁' ≤ Nd)
    (hd1 : Disjoint (Set.Ico (cu + N * n₃) (cu + N * n₃ + n₃)) (Set.Ico c₁' (c₁' + n₁')))
    (hd2 : Disjoint (Set.Ico (cu + (N - 1) * n₃) (cu + (N - 1) * n₃ + n₃))
      (Set.Ico c₁' (c₁' + n₁')))
    (shiftW : ℕ → ℕ → ℕ → ℕ)
    (hshW : ∀ h i w, shiftW h i w ≤ (2 ^ h / (128 * p * P * Q * L)) ^ 2)
    (τW : ℕ → ℕ → ℕ → ℕ → ℝ) (ordW : ℕ → ℕ → ℕ → ℕ) :
    ∃ H : ℕ, ∀ j (u : Stage), LineStart p P M Z Q d dQ W ε n K j u → H ≤ u.h →
      ∃ w : Stage, LeaveLayout p P M d (m0 + N * n₃) (cu + N * n₃) Q L dQ w ∧
        w.h = u.h + 5 * W + N * W ∧ w.W = W ∧ w.n = n₃ ∧ w.Z = Z ∧ w.ε = ε ∧
        w.X0 = 2 ^ w.h / (128 * p * P * Q * L) ∧
        w.step = stepFun n₃ (2 ^ w.h / (128 * p * P * Q * L)) ∧
        w.Cv = 256 * (K₃ : ℝ) ∧ w.frac = 1 / n₃ + 1 / n₃ + 1 / n₃ + 2 * ε ∧
        w.shift = shiftW w.h ∧
        w.Aq = 4 ^ w.h / (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2)) + 1 ∧
        OffTo d (cu + N * n₃) c₁' n₁' n₃ 1 (τW w.h) (ordW w.h) w ∧
        OffFrom d (cu + (N - 1) * n₃) n₃ n₃ 1 w ∧
        Stage.Path (1024 * K * K' + 256 * K₃) e u w := by
  classical
  have hp : p.Prime := Fact.out
  have hPpos := (Fact.out : P.Prime).pos
  have hQpos := (Fact.out : Q.Prime).pos
  have hLpos := (Fact.out : L.Prime).pos
  have hL3 : 3 ≤ L := by omega
  have hK₃0 : 0 < K₃ := by
    rcases Nat.eq_zero_or_pos K₃ with h | h
    · rw [h, zero_mul] at hK₃; omega
    · exact h
  have hK'0 : 0 < K' := by
    rcases Nat.eq_zero_or_pos K' with h | h
    · rw [h, zero_mul] at hEK; omega
    · exact h
  have hp0 := hp.pos
  set D := 128 * p * P * Q * L with hD
  have hDpos : 0 < D := by positivity
  have hmn : ∀ i, i ≤ N + 1 → i * n₃ ≤ (N + 1) * n₃ := fun i hi => Nat.mul_le_mul_right _ hi
  have hmn2 : ∀ i, i ≤ N + 2 → i * n₃ ≤ (N + 2) * n₃ := fun i hi => Nat.mul_le_mul_right _ hi
  have hsucc : ∀ i, (i + 1) * n₃ = i * n₃ + n₃ := fun i => by ring
  -- the numbers of the boundaries
  obtain ⟨h₂, harith⟩ := same_arith W n₃ D hW3 hDpos
  have hdata : ∀ h, ∃ (shift : ℕ → ℕ → ℕ) (m : ℕ) (wordE idxE levE : ℕ → ℕ)
      (τ : ℕ → ℕ → ℕ → ℝ),
      h₂ ≤ h → ((∀ i < n₃, ∀ w, shift i w ≤ (2 ^ h / D) ^ 2) ∧
      (∀ k < m, (W + 1) / 2 ≤ levE k ∧ levE k < W ∧ IsLevel (levE k) (wordE k)) ∧
      (∀ k < m, idxE k < 2 ^ h / D) ∧
      (∀ k < m, ∀ k' < m, wordE k = wordE k' → idxE k = idxE k' → k = k') ∧
      (∀ l, (W + 1) / 2 ≤ l → l < W → ∀ w, IsLevel l w → ∀ x < 2 ^ h / D,
        ∃ k < m, wordE k = w ∧ idxE k = x) ∧
      (∀ i < n₃, ∀ j < n₃, ∀ k < m, 1 / 4 ≤ τ i j k ∧ τ i j k ≤ 1 / 2) ∧
      (∀ i < n₃, ∀ j < n₃, ∀ k < m, ∀ k' < m, k ≠ k' →
        (∃ t ∈ ({0} : Finset ℤ), ∃ t' ∈ ({0} : Finset ℤ),
          obs (1 * stepFun n₃ (2 ^ (h + W) / D) j) (stepFun n₃ (2 ^ h / D) i)
            (fun w => (((4 ^ h / (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2)) + 1) * w : ℕ) :
              ℤ)) (shift i) (wordE k) (idxE k) t =
          obs (1 * stepFun n₃ (2 ^ (h + W) / D) j) (stepFun n₃ (2 ^ h / D) i)
            (fun w => (((4 ^ h / (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2)) + 1) * w : ℕ) :
              ℤ)) (shift i) (wordE k') (idxE k') t') →
        1 / 10 ^ 8 * (1 / 2 : ℝ) ^ min (levE k) (levE k') < |τ i j k - τ i j k'|)) := by
    intro h
    by_cases hh : h₂ ≤ h
    · obtain ⟨c1, c2, c3, c4, c5⟩ := harith h hh
      obtain ⟨shift, m, wordE, idxE, levE, τ, hsh, hlev, hidx, hdist, hcomp, hτr, hτsep⟩ :=
        exists_boundary_data_two W n₃ n₃ (2 ^ h / D) (2 ^ h / D) (2 ^ (h + W) / D)
          (4 ^ h / (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2)) + 1) hn₃4 c1 c2 c3 c4 c5
      exact ⟨shift, m, wordE, idxE, levE, τ, fun _ => ⟨fun i hi w => le_trans (hsh i hi w)
        (le_of_eq (by rfl)), hlev, hidx, hdist, hcomp, hτr, hτsep⟩⟩
    · exact ⟨fun _ _ => 0, 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ _ _ => 0,
        fun h' => absurd h' hh⟩
  choose shiftF mF wordF idxF levF τF hF using hdata
  -- the enumeration, the shifts and the numbers `τ` as functions of the level
  obtain ⟨ordF, hordF_def⟩ : ∃ ordF : ℕ → ℕ → ℕ → ℕ, ∀ h w x, ordF h w x =
      if hh : ∃ k, k < mF h ∧ wordF h k = w ∧ idxF h k = x then hh.choose else 0 :=
    ⟨_, fun _ _ _ => rfl⟩
  have hordF : ∀ h, h₂ ≤ h → ∀ k < mF h, ordF h (wordF h k) (idxF h k) = k := by
    intro h hh k hk
    have hex : ∃ k', k' < mF h ∧ wordF h k' = wordF h k ∧ idxF h k' = idxF h k := ⟨k, hk, rfl, rfl⟩
    rw [hordF_def]; simp only [hex, dite_true]
    obtain ⟨q1, q2, q3⟩ := hex.choose_spec
    exact (hF h hh).2.2.2.1 _ q1 _ hk q2 q3
  obtain ⟨shiftV, hshiftV_def⟩ : ∃ shiftV : ℕ → ℕ → ℕ → ℕ, ∀ h i w, shiftV h i w =
      if h₂ ≤ h ∧ i < n₃ then shiftF h i w else 0 := ⟨_, fun _ _ _ => rfl⟩
  have hshV : ∀ h i w, shiftV h i w ≤ (2 ^ h / D) ^ 2 := by
    intro h i w
    rw [hshiftV_def]
    split_ifs with hh
    · exact (hF h hh.1).1 i hh.2 w
    · exact Nat.zero_le _
  obtain ⟨τV, hτV_def⟩ : ∃ τV : ℕ → ℕ → ℕ → ℕ → ℝ, ∀ h g jj k,
      τV h g jj k = τF h ((g - cu) % n₃) ((jj - cu) % n₃) k := ⟨_, fun _ _ _ _ => rfl⟩
  have hmodn : ∀ a i' : ℕ, i' < n₃ → (a * n₃ + i') % n₃ = i' := fun a i' hi' => by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi']
  have hN1 : (N + 1) * n₃ = N * n₃ + n₃ := by ring
  have hN2 : (N + 2) * n₃ = N * n₃ + 2 * n₃ := by ring
  -- the first stage
  obtain ⟨H0, hleave⟩ := exists_leave_path e W hW3 heW ε p n K hn h6n hK hWn hn4 he P M Z d Hs Nd
    hHs hpNd hSec hdetN Q dQ hdetQ L S E K' cu n₃ K₃ m0 hS1 hSH hSE hEK hLE hEQ hRS hLS hcuS
    (by omega) het hn₃ hn₃4 (by omega) hLN hK₃ (by omega) hm0 hev (cu + n₃) n₃
    (by omega) le_rfl shiftV hshV τV
    (fun h => ordF h)
  -- the parameters of the stages
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℕ → ℕ, ∀ i, c1 i = if i < N then cu + (i + 1) * n₃ else c₁' :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨n1, hn1⟩ : ∃ n1 : ℕ → ℕ, ∀ i, n1 i = if i < N then n₃ else n₁' := ⟨_, fun _ => rfl⟩
  obtain ⟨shS, hshS⟩ : ∃ shS : ℕ → ℕ → ℕ → ℕ → ℕ, ∀ i h, shS i h = if i < N then shiftV h
      else shiftW h := ⟨_, fun _ _ => rfl⟩
  obtain ⟨τS, hτS⟩ : ∃ τS : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ, ∀ i h, τS i h = if i < N then τV h
      else τW h := ⟨_, fun _ _ => rfl⟩
  obtain ⟨ordS, hordS⟩ : ∃ ordS : ℕ → ℕ → ℕ → ℕ → ℕ, ∀ i h, ordS i h = if i < N then ordF h
      else ordW h := ⟨_, fun _ _ => rfl⟩
  have hshSle : ∀ i h i' w, shS i h i' w ≤ (2 ^ h / D) ^ 2 := by
    intro i h i' w
    rw [hshS]
    split_ifs
    · exact hshV _ _ _
    · exact hshW _ _ _
  have dj : ∀ a b la lb : ℕ, a + la ≤ b ∨ b + lb ≤ a →
      Disjoint (Set.Ico a (a + la)) (Set.Ico b (b + lb)) := by
    intro a b la lb hab
    rw [Set.disjoint_left]
    intro x h1 h2
    rw [Set.mem_Ico] at h1 h2
    omega
  -- the later stages
  have keyI : ∀ k : ℕ, k + 1 ≤ N → ∃ g : ℕ, ∀ h, g ≤ h → ∀ (shift : ℕ → ℕ → ℕ)
      (τ : ℕ → ℕ → ℕ → ℝ) (ordOf : ℕ → ℕ → ℕ),
      (∀ i w, shift i w ≤ (2 ^ h / D) ^ 2) →
      ∃ v : Stage, LeaveLayout p P M d (m0 + (k + 1) * n₃) (cu + (k + 1) * n₃) Q L dQ v ∧
        v.h = h ∧ v.W = W ∧ v.n = n₃ ∧ v.Z = Z ∧ v.ε = ε ∧
        v.X0 = 2 ^ h / D ∧ v.step = stepFun n₃ (2 ^ h / D) ∧ v.shift = shift ∧
        v.Cv = 256 * (K₃ : ℝ) ∧
        v.Aq = 4 ^ h / (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2)) + 1 ∧
        v.frac = 1 / n₃ + 1 / n₃ + 1 / n₃ + 2 * ε ∧
        OffFrom d (cu + k * n₃) n₃ n₃ 1 v ∧
        OffTo d (cu + (k + 1) * n₃) (c1 (k + 1)) (n1 (k + 1)) n₃ 1 τ ordOf v := by
    intro k hk
    have hA : (k + 1) * n₃ = k * n₃ + n₃ := by ring
    have hB : (k + 1 + 1) * n₃ = k * n₃ + 2 * n₃ := by ring
    by_cases hkN : k + 1 < N
    · have hc : c1 (k + 1) = cu + (k + 1 + 1) * n₃ := by rw [hc1]; simp [hkN]
      have hn : n1 (k + 1) = n₃ := by rw [hn1]; simp [hkN]
      have hk2 : (k + 1 + 1) * n₃ ≤ N * n₃ := Nat.mul_le_mul_right _ hkN
      rw [hc, hn]
      exact hSec.leave hHs p Q L K₃ n₃ (cu + (k + 1) * n₃) (m0 + (k + 1) * n₃) (cu + k * n₃) n₃ dQ
        hL3 hn₃ (by omega) (by omega) (by omega) hLN hK₃ (by omega) (by omega)
        (dj _ _ _ _ (Or.inr (by omega))) (cu + (k + 1 + 1) * n₃) n₃ (by omega)
        (dj _ _ _ _ (Or.inl (by omega))) (dj _ _ _ _ (Or.inr (by omega))) hdetQ
    · have hkeq : k + 1 = N := by omega
      have hNe : N * n₃ = (k + 1) * n₃ := by rw [hkeq]
      have hc : c1 (k + 1) = c₁' := by rw [hc1]; simp [hkN]
      have hn : n1 (k + 1) = n₁' := by rw [hn1]; simp [hkN]
      rw [hc, hn]
      have hkk : k = N - 1 := by omega
      refine hSec.leave hHs p Q L K₃ n₃ (cu + (k + 1) * n₃) (m0 + (k + 1) * n₃) (cu + k * n₃) n₃ dQ
        hL3 hn₃ (by omega) (by omega) (by omega) hLN hK₃ (by omega) (by omega)
        (dj _ _ _ _ (Or.inr (by omega))) c₁' n₁' hc₁'Nd ?_ ?_ hdetQ
      · rw [← hNe]; exact hd1
      · rw [hkk] at hA ⊢; exact (hd2).symm
  choose! g hg using keyI
  refine ⟨max (max (max H0 h₂) (∑ k ∈ range N, g k)) 0, ?_⟩
  intro j u hu hH
  simp only [max_le_iff] at hH
  obtain ⟨⟨⟨hH0, hH2⟩, hHg⟩, -⟩ := hH
  have hgle : ∀ k, k + 1 ≤ N → g k ≤ u.h := by
    intro k hk
    have : g k ≤ ∑ k ∈ range N, g k :=
      Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
    omega
  obtain ⟨v0, v0l, v0_h, v0_W, v0_n, v0_Z, v0_ε, v0_X, v0_step, v0_Cv, v0_frac, v0_shift, v0_Aq,
    v0o, hpath0⟩ := hleave j u hu hH0
  -- the family of stages
  obtain ⟨Pst, hPst⟩ : ∃ Pst : ℕ → Stage → Prop, ∀ i s, Pst i s ↔
      (LeaveLayout p P M d (m0 + i * n₃) (cu + i * n₃) Q L dQ s ∧
      s.h = u.h + 5 * W + i * W ∧ s.W = W ∧ s.n = n₃ ∧ s.Z = Z ∧ s.ε = ε ∧
      s.X0 = 2 ^ (u.h + 5 * W + i * W) / D ∧
      s.step = stepFun n₃ (2 ^ (u.h + 5 * W + i * W) / D) ∧
      s.shift = shS i (u.h + 5 * W + i * W) ∧ s.Cv = 256 * (K₃ : ℝ) ∧
      s.Aq = 4 ^ (u.h + 5 * W + i * W) / (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2)) + 1 ∧
      s.frac = 1 / n₃ + 1 / n₃ + 1 / n₃ + 2 * ε ∧
      OffTo d (cu + i * n₃) (c1 i) (n1 i) n₃ 1 (τS i (u.h + 5 * W + i * W))
        (ordS i (u.h + 5 * W + i * W)) s ∧
      (∀ k, i = k + 1 → OffFrom d (cu + k * n₃) n₃ n₃ 1 s) ∧
      (i = 0 → Stage.Path (1024 * K * K' + 256 * K₃) e u s)) := ⟨_, fun _ _ => Iff.rfl⟩
  have fam : ∀ i, i ≤ N → ∃ s, Pst i s := by
    intro i hi
    cases i with
    | zero =>
      refine ⟨v0, (hPst _ _).2 ⟨?_, ?_, v0_W, v0_n, v0_Z, v0_ε, ?_, ?_, ?_, v0_Cv, ?_, v0_frac, ?_,
        fun k hk => absurd hk (by omega), fun _ => hpath0⟩⟩
      · simpa using v0l
      · simp [v0_h]
      · simp [v0_X, hD]
      · simp [v0_step, hD]
      · rw [v0_shift, v0_h, hshS]; simp [show 0 < N by omega]
      · simpa [v0_h] using v0_Aq
      · have := v0o
        rw [v0_h] at this
        have e1 : c1 0 = cu + n₃ := by rw [hc1]; simp [show 0 < N by omega]
        have e2 : n1 0 = n₃ := by rw [hn1]; simp [show 0 < N by omega]
        rw [e1, e2, hτS, hordS]
        simpa [show 0 < N by omega] using this
    | succ k =>
      obtain ⟨v, vl, v_h, v_W, v_n, v_Z, v_ε, v_X, v_step, v_shift, v_Cv, v_Aq, v_frac, vo, vo1⟩ :=
        hg k (by omega) (u.h + 5 * W + (k + 1) * W) (by
          have := hgle k (by omega)
          nlinarith)
          (shS (k + 1) (u.h + 5 * W + (k + 1) * W)) (τS (k + 1) (u.h + 5 * W + (k + 1) * W))
          (ordS (k + 1) (u.h + 5 * W + (k + 1) * W)) (hshSle _ _)
      exact ⟨v, (hPst _ _).2 ⟨vl, v_h, v_W, v_n, v_Z, v_ε, v_X, v_step, v_shift, v_Cv, v_Aq, v_frac,
        vo1, fun k' hk' => by
          have : k' = k := by omega
          subst this; exact vo, fun h0 => absurd h0 (by omega)⟩⟩
  have : Nonempty Stage := ⟨v0⟩
  choose! st hst using fam
  have hlink : ∀ i, i < N → Stage.Link (1024 * K * K' + 256 * K₃) e (st i) (st (i + 1)) := by
    intro i hi
    obtain ⟨al, ah, aW, an, aZ, aε, aX, astep, ashift, aCv, aAq, afrac, aoff, -, -⟩ :=
      (hPst _ _).1 (hst i (by omega))
    obtain ⟨bl, bh, bW, bn, bZ, bε, bX, bstep, bshift, bCv, bAq, bfrac, boff, bfrom, -⟩ :=
      (hPst _ _).1 (hst (i + 1) (by omega))
    have hh1 : u.h + 5 * W + (i + 1) * W = u.h + 5 * W + i * W + W := by ring
    rw [hh1] at bh bX bstep bAq bshift
    have hhh : h₂ ≤ u.h + 5 * W + i * W := by omega
    obtain ⟨hsh0, hlev, hidx, hdist, hcomp, hτr, hτsep⟩ := hF (u.h + 5 * W + i * W) hhh
    obtain ⟨k1, k2, k3, k4, k5⟩ := harith (u.h + 5 * W + i * W) hhh
    have hs1 := hsucc i
    have hs2 := hsucc (i + 1)
    have hm1 : (i + 1 + 1) * n₃ ≤ (N + 1) * n₃ := Nat.mul_le_mul_right _ (by omega)
    have hash : ∀ i' < n₃, (st i).shift i' = shiftF (u.h + 5 * W + i * W) i' := by
      intro i' hi'
      rw [ashift, hshS]; simp only [hi, ite_true]
      funext w
      rw [hshiftV_def]
      simp [hhh, hi']
    have hc1i : c1 i = cu + (i + 1) * n₃ := by rw [hc1]; simp [hi]
    have hn1i : n1 i = n₃ := by rw [hn1]; simp [hi]
    rw [hc1i, hn1i] at aoff
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact same_link e (st i) (st (i + 1)) p P M Q L n₃ (cu + i * n₃) (cu + (i + 1) * n₃)
        (m0 + i * n₃) (m0 + (i + 1) * n₃) Nd W (u.h + 5 * W + i * W)
        (2 ^ (u.h + 5 * W + i * W) / D) (2 ^ (u.h + 5 * W + i * W + W) / D) D
        (mF (u.h + 5 * W + i * W)) d dQ hL3 hn₃ (by omega) (by omega) (by omega) (by omega)
        (by omega) hdetN hdetQ hD al bl ah bh aW bW an bn aX bX rfl rfl astep bstep
        (fun i' w => by rw [ashift]; exact hshSle _ _ _ _)
        (fun i' w => by rw [bshift]; exact hshSle _ _ _ _) aAq bAq k1 k2 k4
        (wordF (u.h + 5 * W + i * W)) (idxF (u.h + 5 * W + i * W))
        (levF (u.h + 5 * W + i * W)) (τF (u.h + 5 * W + i * W)) hlev hidx hdist hcomp hτr
        (fun i' hi' j' hj' k hk k' hk' hne hobs =>
          hτsep i' hi' j' hj' k hk k' hk' hne (by rw [aAq, hash i' hi'] at hobs; exact hobs))
        (τS i (u.h + 5 * W + i * W)) (ordS i (u.h + 5 * W + i * W))
        (fun k hk => by rw [hordS]; simp only [hi, ite_true]; exact hordF _ hhh k hk)
        (fun i' hi' j' hj' k => by
          rw [hτS]; simp only [hi, ite_true]; rw [hτV_def]
          have e1 : cu + i * n₃ + i' - cu = i * n₃ + i' := by omega
          have e2 : cu + (i + 1) * n₃ + j' - cu = (i + 1) * n₃ + j' := by omega
          rw [e1, e2, hmodn _ _ hi', hmodn _ _ hj'])
        aoff (bfrom i rfl)
    · show (st (i + 1)).Cv ≤ _
      rw [bCv]
      have : (0 : ℝ) ≤ 1024 * K * K' := by positivity
      linarith
    · show 1 ≤ (st (i + 1)).W
      rw [bW]; omega
    · show e ≤ (st (i + 1)).W
      rw [bW]; omega
    · show (st (i + 1)).frac ≤ _
      rw [bfrac]; exact hev
  have hpath : ∀ i, i ≤ N → Stage.Path (1024 * K * K' + 256 * K₃) e u (st i) := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hp0⟩ := (hPst _ _).1 (hst 0 (by omega))
      exact hp0 rfl
    | succ i ih => intro hi; exact Relation.TransGen.tail (ih (by omega)) (hlink i (by omega))
  obtain ⟨wl, wh, wW, wn, wZ, wε, wX, wstep, wshift, wCv, wAq, wfrac, woff, wfrom, -⟩ :=
    (hPst _ _).1 (hst N le_rfl)
  have hcN : c1 N = c₁' := by rw [hc1]; simp
  have hnN : n1 N = n₁' := by rw [hn1]; simp
  rw [hcN, hnN, hτS, hordS] at woff
  simp only [lt_irrefl, ite_false] at woff
  refine ⟨st N, wl, wh, wW, wn, wZ, wε, ?_, ?_, wCv, wfrac, ?_, ?_, ?_, ?_, hpath N le_rfl⟩
  · rw [wh]; exact wX
  · rw [wh]; exact wstep
  · rw [wshift, hshS, wh]; simp
  · rw [wAq, wh]
  · rw [wh]; exact woff
  · exact wfrom (N - 1) (by omega)


end CillerueloQuasiSidon

import Conjectures.CillerueloQuasiSidon.StageSameLinkPer
import Mathlib.Tactic

/-!
# The path through the unchanged stages, ending in a stage with periodic digits

`exists_same_path_per`: `exists_same_path_opt` with the last stage `st N` followed by one more
stage `v` of the layout `LeaveLayoutPer` (`SecPlane.leaveOpt` with `nT` option steps `Al`, followed by
`LeaveLayoutOpt.exists_per`), joined by `same_link_per`. The label `j` of `v` carries the digits of
the type `F j < nT`; `v` has offsets towards the class `[cn, cn + m)` of the labels of the next
generation, with the shifts, `τ` and the enumeration `shiftX, τX, ordX` given in advance.
-/

open Finset

namespace CillerueloQuasiSidon

set_option maxHeartbeats 16000000 in
theorem exists_same_path_per (κ : ℕ) (e W : ℕ) (hW4 : 4 ≤ W) (heW : e ≤ W) (ε : ℝ) (p : ℕ)
    [Fact p.Prime] (n K : ℕ) (hn : 2 ≤ n) (h6n : 6 * n ≤ p) (hK : p ≤ K * n)
    (hWn : 448 * n * n ≤ 2 ^ W) (hn4 : n ≤ 4 ^ W)
    (ko : ℕ) (hko : 0 < ko)
    (he : 1 / (n : ℝ) + 1 / n + 1 / n + 2 * ε + ((n / ko + 1 : ℕ) : ℝ) / n ≤ 1 / (e + 1))
    (P M Z : ℕ) [Fact P.Prime] (d : ℕ → ℤ × ℤ)
    (Hs Nd : ℕ) (hHs : 1 ≤ Hs) (hpNd : p ≤ Nd) (hSec : SecPlane P M Z d W ε Hs Nd)
    (hdetN : ∀ i < Nd, ∀ j < Nd, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0)
    (Q : ℕ) [Fact Q.Prime] (dQ : ℕ → ℤ × ℤ)
    (hdetQ : ∀ i < Nd, ∀ j < Nd, i ≠ j → det2 (dirZ Q dQ i) (dirZ Q dQ j) ≠ 0)
    (L : ℕ) [Fact L.Prime] (S E K' cu n₃ K₃ m0 : ℕ) (hS1 : 1 ≤ S) (hSH : S ≤ Hs) (hSE : S ≤ E)
    (hEK : E ≤ K' * S) (hKS : K' * S ≤ 4 * L) (hLE : 2 * L ≤ E) (hEQ : E ≤ 4 * L * Q) (hRS : 4 * L ^ 2 ≤ E ^ 2)
    (hLS : 6 * n + 2 * S ≤ L) (hcuS : 3 * n + S ≤ cu)
    (het : 1 / (n : ℝ) + (if S = 1 then (0 : ℝ) else 1 / S) + 1 / n + 2 * ε +
      ((n / ko + 1 : ℕ) : ℝ) / n ≤ 1 / (e + 1))
    (hn₃ : 2 ≤ n₃) (hn₃4 : n₃ ≤ 4 ^ W) (hLN : L ≤ Nd) (hK₃ : 6 * L ≤ K₃ * n₃)
    (hK₃S : K₃ * n₃ ≤ 11 * (K' * S))
    (hm0 : 6 * n ≤ m0)
    (hev : 1 / (n₃ : ℝ) + 1 / n₃ + 1 / n₃ + 2 * ε + ((n₃ / ko + 1 : ℕ) : ℝ) / n₃ ≤ 1 / (e + 1))
    (N : ℕ) (hN : 1 ≤ N) (hcuNd : cu + (N + 2) * n₃ ≤ Nd) (hcuL : cu + (N + 2) * n₃ ≤ L)
    (hmp : m0 + (N + 2) * n₃ ≤ p)
    (q Rd : ℕ) [Fact q.Prime] (lam : ZMod q) (hlam : lam ≠ 0) (R : ℕ) (hRpos : 0 < R) (hRq : R ≤ q) (hRd : 2 * q ≤ Rd)
    (hκp : 46 * p ≤ κ * n) (hRd16 : Rd ≤ 512 * R ^ 2) (A0 A1 A2 A3 A4 : ℕ → ℕ) (B : ℕ → ℕ → ℕ)
    (o0 : OptSteps q R ko A0) (o1 : OptSteps q R ko A1) (o2 : OptSteps q R ko A2)
    (o3 : OptSteps q R ko A3) (o4 : OptSteps q R ko A4)
    (oB : ∀ i, i ≤ N → OptSteps q R ko (B i))
    (o01 : OptStepsPair q R ko A0 A1) (o12 : OptStepsPair q R ko A1 A2)
    (o23 : OptStepsPair q R ko A2 A3) (o34 : OptStepsPair q R ko A3 A4)
    (o4B : OptStepsPair q R ko A4 (B 0))
    (oBp : ∀ i, i < N → OptStepsPair q R ko (B i) (B (i + 1)))
    (nT : ℕ) (hnT0 : 0 < nT) (hnT : nT ≤ n₃) (F : ℕ → ℕ) (hFT : ∀ j, F j < nT) (kF : ℕ)
    (hfibP : ∀ i < n₃, Nat.card {j : ℕ // j < n₃ ∧ F j = F i} ≤ n₃ / kF + 1)
    (Al : ℕ → ℕ) (oL : OptSteps q R nT Al) (oX : OptStepsCross q R ko nT (B N) Al)
    (hevP : 1 / (n₃ : ℝ) + 1 / n₃ + 1 / n₃ + 2 * ε + ((n₃ / nT + 1 : ℕ) : ℝ) / n₃ +
      ((n₃ / kF + 1 : ℕ) : ℝ) / n₃ ≤ 1 / (e + 1))
    (cn m : ℕ) (hcnNd : cn + m ≤ Nd)
    (hdn1 : Disjoint (Set.Ico (cu + (N + 1) * n₃) (cu + (N + 1) * n₃ + n₃)) (Set.Ico cn (cn + m)))
    (hdn2 : Disjoint (Set.Ico cn (cn + m)) (Set.Ico (cu + N * n₃) (cu + N * n₃ + n₃)))
    (shiftX : ℕ → ℕ → ℕ → ℕ)
    (hshX : ∀ h i w, shiftX h i w ≤ (2 ^ h / (512 * K₃ * n₃ * P * (p * Q * R))) ^ 2)
    (τX : ℕ → ℕ → ℕ → ℕ → ℝ) (ordX : ℕ → ℕ → ℕ → ℕ) :
    ∃ H : ℕ, ∀ j (u : Stage), LineStartOpt p κ P M Z Q d dQ W ε n K j q Rd R ko lam A0 u → H ≤ u.h →
      ∃ v : Stage, LeaveLayoutPer p P M d (m0 + (N + 1) * n₃) (cu + (N + 1) * n₃) Q L dQ q Rd lam R
          Al F v ∧
        v.h = u.h + 5 * W + (N + 1) * W ∧ v.W = W ∧ v.n = n₃ ∧ v.Z = Z ∧ v.ε = ε ∧
        v.X0 = 2 ^ v.h / (512 * K₃ * n₃ * P * (p * Q * R)) ∧
        v.step = stepFun n₃ (2 ^ v.h / (512 * K₃ * n₃ * P * (p * Q * R))) ∧
        v.Cv = 2 * ((512 * K₃ : ℕ) : ℝ) ∧
        v.frac = 1 / n₃ + 1 / n₃ + 1 / n₃ + 2 * ε + ((n₃ / nT + 1 : ℕ) : ℝ) / n₃ +
          ((n₃ / kF + 1 : ℕ) : ℝ) / n₃ ∧
        v.shift = shiftX v.h ∧
        v.Aq = 4 ^ v.h / (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2) * Rd) + 1 ∧
        OffTo d (cu + (N + 1) * n₃) cn m n₃ 1 (τX v.h) (ordX v.h) v ∧
        Stage.Path (1024 * (κ : ℝ) * K' + 1024 * K₃) e u v := by
  classical
  have hW3 : 3 ≤ W := by omega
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
  set D := 512 * K₃ * n₃ * P * (p * Q * R) with hD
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
            (fun w => (((4 ^ h / (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2) * Rd) + 1) * w : ℕ) :
              ℤ)) (shift i) (wordE k) (idxE k) t =
          obs (1 * stepFun n₃ (2 ^ (h + W) / D) j) (stepFun n₃ (2 ^ h / D) i)
            (fun w => (((4 ^ h / (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2) * Rd) + 1) * w : ℕ) :
              ℤ)) (shift i) (wordE k') (idxE k') t') →
        1 / 10 ^ 8 * (1 / 2 : ℝ) ^ min (levE k) (levE k') < |τ i j k - τ i j k'|)) := by
    intro h
    by_cases hh : h₂ ≤ h
    · obtain ⟨c1, c2, c3, c4, c5⟩ := harith h hh
      obtain ⟨shift, m, wordE, idxE, levE, τ, hsh, hlev, hidx, hdist, hcomp, hτr, hτsep⟩ :=
        exists_boundary_data_two W n₃ n₃ (2 ^ h / D) (2 ^ h / D) (2 ^ (h + W) / D)
          (4 ^ h / (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2) * Rd) + 1) hn₃4 c1 c2 c3 c4 c5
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
  have hFib : ∀ i < n₃, (Nat.card {j : ℕ // j < n₃ ∧ F j = F i} : ℝ) ≤
      ((n₃ / kF + 1 : ℕ) : ℝ) / n₃ * n₃ := by
    intro i hi
    have hn0 : (n₃ : ℝ) ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ hn0]
    exact_mod_cast hfibP i hi
  have dj : ∀ a b la lb : ℕ, a + la ≤ b ∨ b + lb ≤ a →
      Disjoint (Set.Ico a (a + la)) (Set.Ico b (b + lb)) := by
    intro a b la lb hab
    rw [Set.disjoint_left]
    intro x h1 h2
    rw [Set.mem_Ico] at h1 h2
    omega
  have hN1' : (N + 1) * n₃ = N * n₃ + n₃ := hsucc N
  have hN2' : (N + 2) * n₃ = N * n₃ + 2 * n₃ := by ring
  have hNm : N * n₃ = (N - 1) * n₃ + n₃ := by
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    simp [hsucc]
  -- the first part of the path
  obtain ⟨H0, hpath⟩ := exists_same_path_opt κ e W hW4 heW ε p n K hn h6n hK hWn hn4 ko hko he P M
    Z d Hs Nd hHs hpNd hSec hdetN Q dQ hdetQ L S E K' cu n₃ K₃ m0 hS1 hSH hSE hEK hKS hLE hEQ hRS
    hLS hcuS het hn₃ hn₃4 hLN hK₃ hK₃S hm0 hev N hN hcuNd (by omega) (by omega)
    (cu + (N + 1) * n₃) n₃ (by omega) (dj _ _ _ _ (Or.inl (by omega)))
    (dj _ _ _ _ (Or.inl (by omega)))
    q Rd lam hlam R hRpos hRq hRd hκp hRd16 A0 A1 A2 A3 A4 B o0 o1 o2 o3 o4 oB o01 o12 o23 o34
    o4B oBp shiftV hshV τV (fun h => ordF h)
  -- the last stage
  obtain ⟨g, hg⟩ := hSec.leaveOpt hHs p Q L K₃ n₃ (cu + (N + 1) * n₃) (m0 + (N + 1) * n₃)
    (cu + N * n₃) n₃ dQ hL3 hn₃ (by omega) (by omega) (by omega) hLN hK₃ (by omega) (by omega)
    (dj _ _ _ _ (Or.inr (by omega))) cn m hcnNd hdn1 hdn2 hdetQ q Rd lam hlam R nT hnT0 hRpos hRq
    hRd Al oL.hco oL.hAR oL.hAq hRd16
  refine ⟨max (max H0 g) h₂, fun j u hu hH => ?_⟩
  simp only [max_le_iff] at hH
  obtain ⟨⟨hH0, hHg⟩, hH2⟩ := hH
  obtain ⟨w, wl, wh, wW, wn, wZ, wε, wX, wstep, wCv, wfrac, wshift, wAq, woff, wfrom, wpath⟩ :=
    hpath j u hu hH0
  have hhh : h₂ ≤ w.h := by omega
  obtain ⟨v₀, v₀l, v₀h, v₀W, v₀n, v₀Z, v₀ε, v₀X, v₀step, v₀shift, v₀Cv, v₀Aq, v₀frac, v₀from,
    v₀to⟩ := hg (w.h + W) (by omega) (shiftX (w.h + W)) (τX (w.h + W)) (ordX (w.h + W))
      (hshX (w.h + W))
  have hnT' : nT ≤ v₀.n := by rw [v₀n]; exact hnT
  have hη0 := v₀.hη
  obtain ⟨v, vl, vh, vW, vn, vZ, vε, vX, vstep, vshift, vCv, vAq, vfrac, vTo, vFrom⟩ :=
    v₀l.exists_per hlam hdetQ (by omega) (by omega) oL hnT' F hFT
      (((n₃ / kF + 1 : ℕ) : ℝ) / n₃) (by positivity) (fun i hi => by
        rw [v₀n] at hi ⊢
        have h1 := hFib i hi
        have h2 : (0 : ℝ) ≤ v₀.η * n₃ := by positivity
        nlinarith)
  obtain ⟨hsh0, hlev, hidx, hdist, hcomp, hτr, hτsep⟩ := hF w.h hhh
  obtain ⟨k1, k2, k3, k4, k5⟩ := harith w.h hhh
  have hash : ∀ i' < n₃, w.shift i' = shiftF w.h i' := by
    intro i' hi'
    rw [wshift]
    funext w'
    rw [hshiftV_def]
    simp [hhh, hi']
  have hlink : Stage.Link (1024 * (κ : ℝ) * K' + 1024 * K₃) e w v := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact same_link_per e w v p P M Q L n₃ (cu + N * n₃) (cu + (N + 1) * n₃) (m0 + N * n₃)
        (m0 + (N + 1) * n₃) Nd W w.h (2 ^ w.h / D) (2 ^ (w.h + W) / D) D (mF w.h) q Rd ko R d dQ
        lam hlam (B N) Al nT F hFT hnT hko oX (oB N le_rfl).hAR oL.hAR hL3 hn₃ (by omega)
        (by omega) (by omega) (by omega) (by omega) hdetN hdetQ
        (leaveOpt_hDD p P Q L n₃ K₃ Rd R hK₃ hRd16) wl vl (by rw [wh]) (by rw [vh, v₀h]) wW
        (by rw [vW, v₀W]) wn (by rw [vn, v₀n]) wX (by rw [vX, v₀X]) rfl wstep
        (by rw [vstep, v₀step]) (fun i' w' => by rw [wshift]; exact hshV _ _ _)
        (fun i' w' => by rw [vshift, v₀shift]; exact hshX _ _ _) (by rw [vAq, v₀Aq]) k1 k2 k4
        (wordF w.h) (idxF w.h) (levF w.h) (τF w.h) hlev hidx hdist hcomp hτr
        (fun i' hi' j' hj' k hk k' hk' hne hobs =>
          hτsep i' hi' j' hj' k hk k' hk' hne (by rw [wAq, hash i' hi'] at hobs; exact hobs))
        (τV w.h) (ordF w.h) (fun k hk => hordF _ hhh k hk)
        (fun i' hi' j' hj' k => by
          rw [hτV_def]
          have e1 : cu + N * n₃ + i' - cu = N * n₃ + i' := by omega
          have e2 : cu + (N + 1) * n₃ + j' - cu = (N + 1) * n₃ + j' := by omega
          rw [e1, e2, hmodn _ _ hi', hmodn _ _ hj'])
        woff (vFrom _ _ _ _ v₀from)
    · show v.Cv ≤ _
      rw [vCv, v₀Cv]
      have : (0 : ℝ) ≤ 1024 * κ * K' := by positivity
      push_cast
      linarith
    · show 1 ≤ v.W
      rw [vW, v₀W]; omega
    · show e ≤ v.W
      rw [vW, v₀W]; omega
    · show v.frac ≤ _
      rw [vfrac, v₀frac]
      exact hevP
  have hvh : v.h = w.h + W := by rw [vh, v₀h]
  refine ⟨v, vl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hvh, wh]; ring
  · rw [vW, v₀W]
  · rw [vn, v₀n]
  · rw [vZ, v₀Z]
  · rw [vε, v₀ε]
  · rw [vX, v₀X, hvh]
  · rw [vstep, v₀step, hvh]
  · rw [vCv, v₀Cv]
  · rw [vfrac, v₀frac]
  · rw [vshift, v₀shift, hvh]
  · rw [vAq, v₀Aq, hvh]
  · rw [hvh]; exact vTo _ _ _ _ _ _ _ v₀to
  · exact Relation.TransGen.tail wpath hlink


end CillerueloQuasiSidon

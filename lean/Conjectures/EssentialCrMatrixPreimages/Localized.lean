import Conjectures.EssentialCrMatrixPreimages.Scalars
import Conjectures.EssentialCrMatrixPreimages.Sparse
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Lattice

/-!
# The localized set is essential CR

The rest of the lemma in Section 3 of the written proof. Translates of the accepted patterns of one
weight pass all array tests with a uniform row bound, by the finite unions theorem and a pigeonhole
argument. Sums of successive blocks then give the idempotent ultrafilter.
-/

open Finset Filter

namespace EssentialCrMatrixPreimages

/-- The finite unions theorem, with a bound on the size of the ground set. -/
theorem finite_unions (r : ℕ) (F : Type*) [Finite F] : ∃ L, 1 ≤ L ∧ ∀ c : Finset (Fin L) → F,
    ∃ B : Fin r → Finset (Fin L), (∀ i, (B i).Nonempty) ∧
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      ∃ q, ∀ I : Finset (Fin r), I.Nonempty → c (I.biUnion B) = q := by
  classical
  by_contra hcon
  push Not at hcon
  choose c hc using fun n : ℕ => hcon (n + 1) (by omega)
  let tr : ∀ n, Finset ℕ → Finset (Fin (n + 1)) := fun n H => univ.filter fun i => (i : ℕ) ∈ H
  obtain ⟨p, hp⟩ := JSetsPrescribedDifferences.exists_unionIdem
  have h1 : ∀ᶠ H : Finset ℕ in p, ∃ q, ∀ᶠ n : ℕ in hyperfilter ℕ, c n (tr n H) = q :=
    Eventually.of_forall fun H =>
      Ultrafilter.eventually_exists_iff.1 (Eventually.of_forall fun n => ⟨_, rfl⟩)
  obtain ⟨q, hq⟩ := Ultrafilter.eventually_exists_iff.1 h1
  obtain ⟨B, hB, hBq⟩ := hp.exists_blocks r _ (hq.and hp.ne)
  have h2 : ∀ᶠ n : ℕ in hyperfilter ℕ, ∀ I : Finset (Fin r), I.Nonempty →
      c n (tr n (I.biUnion B)) = q :=
    eventually_all.2 fun I => eventually_imp_distrib_left.2 fun hI => (hBq I hI).1
  obtain ⟨n, hn, hn'⟩ := (h2.and (Nat.hyperfilter_le_atTop
    (eventually_ge_atTop ((univ.biUnion B).sup id)))).exists
  have htr : ∀ I : Finset (Fin r), I.biUnion (fun i => tr n (B i)) = tr n (I.biUnion B) := by
    intro I
    ext t
    simp [tr]
  obtain ⟨I, hI, hIq⟩ := hc n (fun i => tr n (B i)) (fun i => by
      have h3 := (hBq {i} (singleton_nonempty i)).2
      rw [singleton_biUnion] at h3
      obtain ⟨t, ht⟩ := h3
      have h4 : t ≤ (univ.biUnion B).sup id :=
        Finset.le_sup (f := id) (mem_biUnion.2 ⟨i, mem_univ i, ht⟩)
      exact ⟨⟨t, by omega⟩, by simpa [tr] using ht⟩)
    (fun i j hij => Finset.disjoint_left.2 fun t ht ht' =>
      Finset.disjoint_left.1 (hB hij) (mem_filter.1 ht).2 (mem_filter.1 ht').2) q
  exact hIq (by rw [htr]; exact hn I hI)

/-- Vectors in the same box of side `1 / m` modulo one have a difference close to integers. -/
theorem distInt_sub_lt {m : ℕ} (hm : 0 < m) {a b : ℝ}
    (h : ⌊m * Int.fract a⌋ = ⌊m * Int.fract b⌋) : distInt (b - a) < 1 / m := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h1 : b - a = (Int.fract b - Int.fract a) + ((⌊b⌋ - ⌊a⌋ : ℤ) : ℝ) := by
    push_cast
    simp only [Int.fract]
    ring
  rw [h1, distInt_add_int]
  refine (distInt_le_abs _).trans_lt ?_
  have h2 := Int.abs_sub_lt_one_of_floor_eq_floor h
  rw [← mul_sub, abs_mul, abs_of_pos hm', abs_sub_comm] at h2
  rwa [lt_div_iff₀ hm', mul_comm]

/-- A set that contains distant translates of all accepted patterns of one weight is CR. -/
theorem isCR_of_patterns {η : ℝ} (hη : 0 < η) {M p : ℕ → ℕ} (hS : Scales η M p) {W : Set ℕ+}
    (h : ℕ) (hW : ∀ P, Accepted η M p h P → ∀ N : ℕ, ∃ T, N < T ∧
      ∀ b ∈ P, ∃ w ∈ W, (w : ℕ) = T + b) : IsCR W := by
  classical
  refine isCR_of_good fun k hk => ?_
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let m := ⌈2 / η⌉₊ + 1
  have hm : 0 < m := Nat.succ_pos _
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hmη : 2 / (m : ℝ) < η := by
    have h1 := Nat.le_ceil (2 / η)
    have h2 : 2 / η < (m : ℝ) := by
      simp only [m]
      push_cast
      linarith
    rw [div_lt_iff₀ hη] at h2
    rw [div_lt_iff₀ hm']
    linarith
  have hfl : ∀ a : ℝ, 0 ≤ ⌊m * Int.fract a⌋ ∧ ⌊m * Int.fract a⌋ < m := fun a => by
    refine ⟨Int.floor_nonneg.2 (mul_nonneg hm'.le (Int.fract_nonneg a)), Int.floor_lt.2 ?_⟩
    have := mul_lt_mul_of_pos_left (Int.fract_lt_one a) hm'
    simpa using this
  obtain ⟨r, hr, hbox⟩ := exists_sum_eq_sub (M := Fin k → ℝ) (F := Fin k → Fin m) fun v i =>
    ⟨⌊m * Int.fract (v i)⌋.toNat, by have := hfl (v i); omega⟩
  obtain ⟨L, hL, hunion⟩ := finite_unions r (Fin k × Fin k)
  obtain ⟨n, hn, hdvd⟩ := exists_dvd_sum (M h) (by have := hS.lt_M h; omega) (Fin k)
  refine ⟨(_ : Fin L) × Fin n, inferInstance, ⟨⟨⟨0, hL⟩, ⟨0, hn⟩⟩⟩, fun x => ?_⟩
  choose G hG hGd using fun i => hdvd fun t c => ((x ⟨i, t⟩ c : ℕ) : ℤ)
  let σ : Fin L → Fin k → ℕ := fun i c => ∑ t ∈ G i, (x ⟨i, t⟩ c : ℕ)
  have hσ : ∀ i c, M h ∣ σ i c := fun i c => by
    have := hGd i c
    exact_mod_cast this
  let s : Finset (Fin L) → Fin k → ℕ := fun H c => ∑ i ∈ H, σ i c
  by_contra hbad
  -- a set of groups whose pattern is not accepted
  let Bad : Finset (Fin L) → Fin k → Fin k → Prop := fun H a b => ∃ j d, InBand M j d ∧
    s H a + d = s H b ∧ ∃ i i₀, η ≤ distInt ((s H i : ℝ) / p j - (s H i₀ : ℝ) / p j)
  have hall : ∀ H : Finset (Fin L), H.Nonempty → ∃ a b, Bad H a b := by
    intro H hH
    obtain ⟨i₀, hi₀⟩ := Finite.exists_min (s H)
    let P : Finset ℕ := univ.image fun i => s H i - s H i₀
    have hP : ¬ Accepted η M p h P := by
      intro hP
      obtain ⟨T, hT, hTW⟩ := hW P hP (s H i₀)
      refine hbad ⟨⟨T - s H i₀, by omega⟩, H.sigma G, ?_, fun c => ?_⟩
      · obtain ⟨i, hi⟩ := hH
        exact ⟨⟨i, (hG i).choose⟩, mem_sigma.2 ⟨hi, (hG i).choose_spec⟩⟩
      · obtain ⟨w, hw, hw'⟩ := hTW (s H c - s H i₀) (mem_image_of_mem _ (mem_univ c))
        convert hw using 1
        apply PNat.coe_injective
        refine (map_shiftSum (fun n : ℕ+ => (n : ℕ)) PNat.add_coe _ _ _).trans ?_
        rw [hw', sum_sigma]
        have h1 := hi₀ c
        change T - s H i₀ + s H c = _
        omega
    have hP0 : 0 ∈ P := mem_image.2 ⟨i₀, mem_univ _, by simp⟩
    have hPd : ∀ b ∈ P, M h ∣ b := by
      intro b hb
      obtain ⟨i, -, rfl⟩ := mem_image.1 hb
      exact Nat.dvd_sub (dvd_sum fun t _ => hσ t i) (dvd_sum fun t _ => hσ t i₀)
    have hP2 : ∃ j, h ≤ j ∧ Active M j P ∧ ∃ b ∈ P, η ≤ distInt ((b : ℝ) / p j) := by
      by_contra hcon
      push Not at hcon
      exact hP ⟨hP0, hPd, hcon⟩
    obtain ⟨j, -, ⟨a, ha, d, hd, had⟩, b, hb, hbη⟩ := hP2
    obtain ⟨c, -, rfl⟩ := mem_image.1 ha
    obtain ⟨c', -, hc'⟩ := mem_image.1 had
    obtain ⟨i, -, rfl⟩ := mem_image.1 hb
    refine ⟨c, c', j, d, hd, ?_, i, i₀, ?_⟩
    · have h1 := hi₀ c
      have h2 := hi₀ c'
      have h3 := hS.band_pos hd
      omega
    · rwa [Nat.cast_sub (hi₀ i), sub_div] at hbη
  have hall' : ∀ H : Finset (Fin L), ∃ q : Fin k × Fin k, H.Nonempty → Bad H q.1 q.2 := by
    intro H
    by_cases hH : H.Nonempty
    · obtain ⟨a, b, h1⟩ := hall H hH
      exact ⟨(a, b), fun _ => h1⟩
    · exact ⟨Classical.arbitrary _, fun h1 => absurd h1 hH⟩
  choose col hcol using hall'
  obtain ⟨B, hB, hBd, q, hq⟩ := hunion col
  have hbadB : ∀ I : Finset (Fin r), I.Nonempty → Bad (I.biUnion B) q.1 q.2 := by
    intro I hI
    rw [← hq I hI]
    refine hcol _ ?_
    obtain ⟨i, hi⟩ := hI
    obtain ⟨t, ht⟩ := hB i
    exact ⟨t, mem_biUnion.2 ⟨i, hi, ht⟩⟩
  have hsB : ∀ (I : Finset (Fin r)) c, s (I.biUnion B) c = ∑ i ∈ I, s (B i) c := fun I c =>
    sum_biUnion fun i _ j _ hij => hBd hij
  -- all unions use the same band
  let t₀ : Fin r := ⟨0, hr⟩
  obtain ⟨J, d₀, hd₀, hJ, -⟩ := hbadB {t₀} (singleton_nonempty _)
  rw [singleton_biUnion] at hJ
  have hsing : ∀ t j d, InBand M j d → s (B t) q.1 + d = s (B t) q.2 → j = J := by
    intro t j d hd hjd
    by_cases ht : t = t₀
    · subst ht
      have : d = d₀ := by omega
      subst this
      exact hS.band_unique hd hd₀
    · obtain ⟨j', d', hd', h1, -⟩ := hbadB {t, t₀} (insert_nonempty _ _)
      rw [hsB, hsB, sum_pair ht, sum_pair ht] at h1
      have h2 : d' = d + d₀ := by omega
      subst h2
      exact (hS.band_add hd hd₀ hd').1
  have hsame : ∀ I : Finset (Fin r), I.Nonempty → ∀ j d, InBand M j d →
      s (I.biUnion B) q.1 + d = s (I.biUnion B) q.2 → j = J := by
    intro I hI
    induction hI using Finset.Nonempty.cons_induction with
    | singleton t =>
      intro j d hd h1
      rw [singleton_biUnion] at h1
      exact hsing t j d hd h1
    | cons t I ht hI ih =>
      intro j d hd h1
      obtain ⟨j₁, d₁, hd₁, h2, -⟩ := hbadB I hI
      obtain ⟨j₂, d₂, hd₂, h3, -⟩ := hbadB {t} (singleton_nonempty t)
      rw [singleton_biUnion] at h3
      have h4 := ih j₁ d₁ hd₁ h2
      rw [hsB, hsB, sum_cons, sum_cons, ← hsB, ← hsB] at h1
      have h5 : d = d₂ + d₁ := by omega
      subst h5
      rw [← h4]
      exact (hS.band_add hd₂ hd₁ hd).2.symm
  obtain ⟨I, hI, a, b, hab, hsum⟩ := hbox fun t c => (s (B t) c : ℝ) / p J
  obtain ⟨j, d, hd, h1, i, i₀, hη'⟩ := hbadB I hI
  obtain rfl := hsame I hI j d hd h1
  have key : ∀ c, distInt ((s (I.biUnion B) c : ℝ) / p j) < 1 / m := by
    intro c
    have h2 : (s (I.biUnion B) c : ℝ) / p j = b c - a c := by
      have := congrFun hsum c
      rw [Finset.sum_apply, Pi.sub_apply] at this
      rw [← this, hsB, Nat.cast_sum, sum_div]
    rw [h2]
    refine distInt_sub_lt hm ?_
    have h3 : ⌊m * Int.fract (a c)⌋.toNat = ⌊m * Int.fract (b c)⌋.toNat :=
      congrArg Fin.val (congrFun hab c)
    have := hfl (a c)
    have := hfl (b c)
    omega
  have h2 := distInt_add_le ((s (I.biUnion B) i : ℝ) / p j) (-((s (I.biUnion B) i₀ : ℝ) / p j))
  rw [distInt_neg, ← sub_eq_add_neg] at h2
  have h3 := key i
  have h4 := key i₀
  have h5 : 1 / (m : ℝ) + 1 / m = 2 / m := by ring
  linarith

/-- `Chain w R ℓ n x`: the number `x` is a sum of points `R i b` of successive steps `i < n`, whose
weights `w i` are at least `ℓ` plus the preceding partial sum. -/
inductive Chain (w : ℕ → ℕ) (R : ℕ → ℕ → Prop) (ℓ : ℕ) : ℕ → ℕ → Prop
  | zero : Chain w R ℓ 0 0
  | step {n x i y : ℕ} : Chain w R ℓ n x → n ≤ i → R i y → ℓ + x ≤ w i → Chain w R ℓ (i + 1) (x + y)

theorem Chain.anti {w : ℕ → ℕ} {R : ℕ → ℕ → Prop} {ℓ ℓ' n x : ℕ} (hℓ : ℓ ≤ ℓ')
    (h : Chain w R ℓ' n x) : Chain w R ℓ n x := by
  induction h with
  | zero => exact .zero
  | step _ h1 h2 h3 ih => exact .step ih h1 h2 (by omega)

theorem Chain.append {w : ℕ → ℕ} {R : ℕ → ℕ → Prop} {ℓ s n m x y : ℕ} (hx : Chain w R ℓ n x)
    (hs : ℓ + x ≤ s) (hw : ∀ i < n, w i < s) (hy : Chain w R s m y) :
    Chain w R ℓ (max n m) (x + y) := by
  induction hy with
  | zero => simpa using hx
  | @step m y i z _ h1 h2 h3 ih =>
    have h4 : n ≤ i := by
      by_contra h
      have := hw i (by omega)
      omega
    rw [max_eq_right (by omega : n ≤ i + 1), ← add_assoc]
    exact .step ih (by omega) h2 (by omega)

/-- The lemma of Section 3: an essential CR set of positive integers in which both ends of selected
differences have prescribed residues up to a small error. -/
theorem exists_localized (θ : ℝ) {η : ℝ} (hη : 0 < η) : ∃ (C : Set ℕ+) (M p : ℕ → ℕ),
    IsEssentialCR C ∧ (∀ j, 0 < M j ∧ 0 < p j) ∧
    ∀ x ∈ C, ∀ y ∈ C, ∀ j i : ℕ, 1 ≤ i → i ≤ j → |((x : ℕ) : ℤ) - (y : ℕ)| = i * M j →
      distInt (((x : ℕ) : ℝ) / p j - θ) < 3 * η ∧ distInt (((y : ℕ) : ℝ) / p j - θ) < 3 * η := by
  obtain ⟨M, p, hS⟩ := exists_scales hη
  obtain ⟨B, w, T, P, hB, hst, hT, hlist⟩ := exists_construction θ hS
  let R : ℕ → ℕ → Prop := fun i y => Accepted η M p (w i) (P i) ∧ ∃ b ∈ P i, y = T i + b
  have hmem : ∀ {ℓ n x}, Chain w R ℓ n x → x = 0 ∨ x ∈ B n := by
    intro ℓ n x h
    induction h with
    | zero => exact Or.inl rfl
    | @step n x i y _ h1 h2 h3 ih =>
      obtain ⟨hA, b, hb, rfl⟩ := h2
      right
      rw [add_comm x]
      refine (hT i hA).2 b hb x ?_
      rcases ih with h4 | h4
      · exact Or.inl h4
      · exact Or.inr ⟨hB h1 h4, by omega⟩
  let V : ℕ → Set ℕ+ := fun ℓ => {x | ∃ n, Chain w R ℓ n x}
  have hV : ∀ {ℓ ℓ'}, ℓ ≤ ℓ' → V ℓ' ⊆ V ℓ := fun h x ⟨n, hn⟩ => ⟨n, hn.anti h⟩
  have hVCR : ∀ ℓ, IsCR (V ℓ) := by
    intro ℓ
    refine isCR_of_patterns hη hS ℓ fun Q hQ N => ?_
    obtain ⟨n, hn, hw, rfl⟩ := hlist ℓ Q N
    rw [← hw] at hQ
    have h1 := (hT n hQ).1
    refine ⟨T n, by omega, fun b hb => ⟨⟨T n + b, by omega⟩, ⟨n + 1, ?_⟩, rfl⟩⟩
    have h2 : Chain w R ℓ (n + 1) (0 + (T n + b)) :=
      .step .zero (Nat.zero_le _) ⟨hQ, b, hb, rfl⟩ (by omega)
    rwa [zero_add] at h2
  let 𝓕 : Filter ℕ+ :=
    { sets := {D | ∃ ℓ, V ℓ ⊆ D}
      univ_sets := ⟨0, Set.subset_univ _⟩
      sets_of_superset := fun ⟨ℓ, h⟩ h' => ⟨ℓ, h.trans h'⟩
      inter_sets := fun ⟨ℓ, h⟩ ⟨ℓ', h'⟩ => ⟨max ℓ ℓ', Set.subset_inter
        ((hV (le_max_left _ _)).trans h) ((hV (le_max_right _ _)).trans h')⟩ }
  obtain ⟨q, hq, hq𝓕, hqCR⟩ := regular_isCR.exists_idempotent 𝓕
    (by rintro D ⟨ℓ, h⟩; exact (hVCR ℓ).mono h) (by
      rintro D ⟨ℓ, h⟩
      refine ⟨ℓ, fun x ⟨n, hn⟩ => ⟨ℓ + x + 1 + (range n).sup w, fun y ⟨m, hm⟩ => h ?_⟩⟩
      refine ⟨max n m, hn.append (by omega) (fun i hi => ?_) hm⟩
      have : w i ≤ (range n).sup w := Finset.le_sup (mem_range.2 hi)
      omega)
  refine ⟨{x | (x : ℕ) ∈ ⋃ n, (B n : Set ℕ)}, M, p, ⟨q, hq, hq𝓕 ⟨0, ?_⟩, hqCR⟩, fun j => ⟨?_, ?_⟩,
    ?_⟩
  · rintro x ⟨n, hn⟩
    exact Set.mem_iUnion.2 ⟨n, (hmem hn).resolve_left x.ne_zero⟩
  · have := hS.lt_M j
    omega
  · exact (hS.prime j).pos
  · intro x hx y hy j i hi hij h
    have hd : InBand M j (i * M j) := ⟨i, hi, hij, rfl⟩
    have h' : |((x : ℕ) : ℤ) - (y : ℕ)| = ((i * M j : ℕ) : ℤ) := by rw [h]; push_cast; rfl
    rcases le_total (y : ℕ) (x : ℕ) with hxy | hxy
    · have h1 : (y : ℕ) + i * M j = x := by
        rw [abs_of_nonneg (by omega)] at h'
        omega
      have h2 := hst.near y hy j _ hd (by rw [h1]; exact hx)
      rw [h1] at h2
      exact h2.symm
    · have h1 : (x : ℕ) + i * M j = y := by
        rw [abs_of_nonpos (by omega)] at h'
        omega
      have h2 := hst.near x hx j _ hd (by rw [h1]; exact hy)
      rwa [h1] at h2

end EssentialCrMatrixPreimages

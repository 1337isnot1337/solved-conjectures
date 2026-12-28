import Conjectures.JustInfiniteDenseNormalSubgroup.Count
import Mathlib.NumberTheory.PrimesCongruentOne

/-!
# The choice of the primes and of `κ`, and the tower of stages

`Stage.exists_par` chooses the primes by the case `1 mod k` of Dirichlet's theorem and then a large
`κ`.  The stages `stage n` and the surjections `down n : (stage (n + 1)).G → (stage n).G` form the
inverse system of Section 2 of the written proof.
-/

open scoped Pointwise

namespace JustInfiniteDenseNormalSubgroup

/-- Double exponential growth beats exponential growth. -/
theorem exists_large (A B D k₀ : ℕ) : ∃ κ, k₀ < κ ∧ (A * B ^ κ) ^ D < 2 ^ 2 ^ κ := by
  let k := (A + 2 * B + 1) * D + k₀ + 1
  refine ⟨2 * k, by omega, ?_⟩
  have h1 : (A * B ^ (2 * k)) ^ D ≤ 2 ^ ((A + B * (2 * k)) * D) := by
    rw [pow_mul 2 _ D, pow_add, pow_mul 2 B]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul Nat.lt_two_pow_self.le
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)) _
  refine h1.trans_lt (Nat.pow_lt_pow_right one_lt_two ?_)
  have h2 : k < 2 ^ k := Nat.lt_two_pow_self
  have h3 : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [two_mul, pow_add]
  rw [h3]
  have h4 : (A + B * (2 * k)) * D ≤ ((A + 2 * B + 1) * D) * k := by
    have : 1 ≤ k := by omega
    calc (A + B * (2 * k)) * D ≤ (A * k + 2 * B * k + k) * D :=
          Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring
  have h5 : (A + 2 * B + 1) * D ≤ k := by omega
  calc (A + B * (2 * k)) * D ≤ k * k := h4.trans (Nat.mul_le_mul_right _ h5)
    _ < 2 ^ k * 2 ^ k := Nat.mul_lt_mul'' h2 h2

/-- For a prime `p` there is a prime `q ≠ p` with a faithful character `ZMod p → ZMod q`. -/
theorem exists_prime_char (p : ℕ) [Fact p.Prime] :
    ∃ q, ∃ _ : Fact q.Prime, p ≠ q ∧ ∃ χ : AddChar (ZMod p) (ZMod q), ∀ z, χ z = 1 → z = 0 := by
  obtain ⟨q, hq, hpq, hmod⟩ :=
    Nat.exists_prime_gt_modEq_one p (Fact.out : p.Prime).ne_zero
  have : Fact q.Prime := ⟨hq⟩
  exact ⟨q, this, hpq.ne, exists_char p q ((Nat.modEq_iff_dvd' hq.one_le).mp hmod.symm)⟩

/-- The parameters of the step number `n`.  The second condition is the inequality of Lemma 1. -/
theorem Stage.exists_par (S : Stage) (n : ℕ) : ∃ P : Par S,
    n * (P.q ^ (n * Nat.card S.G) * Nat.card S.G) < P.κ ∧
    ∀ m, Nat.card P.U ≤ P.q ^ (n * Nat.card S.G) * Nat.card S.G * m →
      (n * Nat.card (SD P.ρW)) ^ n + 1 ≤ P.s ^ m := by
  obtain ⟨q, _, -, χU, hU⟩ := exists_prime_char S.p
  obtain ⟨r, _, -, χW, hW⟩ := exists_prime_char q
  obtain ⟨s, _, hrs, χV, hV⟩ := exists_prime_char r
  set g := Nat.card S.G with hg
  set β := q ^ (n * g) * g with hβ
  obtain ⟨κ, hκ, hlarge⟩ := exists_large (n * g) (r ^ g * q ^ Nat.card S.Q) (n * β) (n * β)
  have : NeZero κ := ⟨by omega⟩
  refine ⟨⟨q, r, s, κ, hrs, χU, χW, χV, hU, hW, hV⟩, hκ, fun m hm => ?_⟩
  have hUc : Nat.card (S.Q × Fin κ → ZMod q) = q ^ (Nat.card S.Q * κ) := by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_prod, Nat.card_fin]
  have hWc : Nat.card (S.G × Fin κ → ZMod r) = r ^ (g * κ) := by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_prod, Nat.card_fin]
  rw [SD.card, SD.card, hWc, hUc]
  change Nat.card (S.Q × Fin κ → ZMod q) ≤ β * m at hm
  rw [hUc] at hm
  by_contra! hlt
  have h1 : s ^ m ≤ (n * (r ^ (g * κ) * (q ^ (Nat.card S.Q * κ) * g))) ^ n :=
    Nat.lt_succ_iff.mp hlt
  have h2 : (n * (r ^ (g * κ) * (q ^ (Nat.card S.Q * κ) * g))) =
      n * g * (r ^ g * q ^ Nat.card S.Q) ^ κ := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
    ring
  rw [h2] at h1
  have hs2 : 2 ≤ s := (Fact.out : s.Prime).two_le
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  have h3 : 2 ^ 2 ^ κ ≤ (s ^ m) ^ β := by
    rw [← pow_mul, mul_comm m β]
    refine (Nat.pow_le_pow_right two_pos ?_).trans (Nat.pow_le_pow_left hs2 _)
    refine le_trans ?_ hm
    refine (Nat.pow_le_pow_left hq2 κ).trans (Nat.pow_le_pow_right (by omega) ?_)
    exact Nat.le_mul_of_pos_left _ Nat.card_pos
  have h4 := h3.trans (Nat.pow_le_pow_left h1 β)
  rw [← pow_mul] at h4
  exact absurd hlarge h4.not_gt

/-- The chosen parameters. -/
noncomputable def Stage.par (S : Stage) (n : ℕ) : Par S := (S.exists_par n).choose

/-- Lemma 1 of the written proof in the form used below. -/
theorem Stage.par_invariants (S : Stage) {n c : ℕ} (hc : c ≤ n) (y : Fin c → SD (S.par n).ρW) :
    ∃ H₂ : Subgroup (SD (S.par n).ρW), (∀ i, y i ∈ H₂) ∧ ∃ (J : Type) (_ : AddCommGroup J)
      (Φ : (S.par n).V →+ J), Function.Surjective Φ ∧
        (∀ g ∈ H₂, ∀ v, Φ ((S.par n).ρV g v) = Φ v) ∧
        (n * Nat.card (SD (S.par n).ρW)) ^ n + 1 ≤ Nat.card J := by
  obtain ⟨hκ, hm⟩ := (S.exists_par n).choose_spec
  obtain ⟨H₂, hy, I, _, Φ, hs, hinv, hI⟩ := (S.par n).exists_invariants hc hκ y
  refine ⟨H₂, hy, _, inferInstance, Φ, hs, hinv, ?_⟩
  rw [Nat.card_fun, Nat.card_zmod]
  exact hm _ hI

theorem Stage.one_le_pow (S : Stage) (n : ℕ) : 1 ≤ (n * Nat.card (SD (S.par n).ρW)) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact Nat.one_le_pow _ _ (Nat.mul_pos hn Nat.card_pos)

/-- The products of `c ≤ n` conjugates of elements of a set with at most `n` elements are fewer
than the elements of the new layer `V`. -/
theorem Stage.ncard_conj_pow_lt (S : Stage) {n c : ℕ} (hc : c ≤ n) (E : Set (SD (S.par n).ρV))
    (hE : E.ncard ≤ n) :
    ({x | ∃ a ∈ E, ∃ k, x = k * a * k⁻¹} ^ c).ncard < Nat.card (S.par n).V := by
  have h := ncard_conj_pow_mul_le (S.par_invariants hc) E hE
  have h1 : (n * Nat.card (SD (S.par n).ρW)) ^ c ≤ (n * Nat.card (SD (S.par n).ρW)) ^ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain rfl : c = 0 := by omega
      exact le_rfl
    · exact Nat.pow_le_pow_right (Nat.mul_pos hn Nat.card_pos) hc
  have h2 : 0 < Nat.card (S.par n).V := Nat.card_pos
  by_contra! hle
  have h3 := (Nat.mul_le_mul_right _ hle).trans (h.trans (Nat.mul_le_mul_right _ h1))
  rw [mul_comm] at h3
  exact absurd (Nat.le_of_mul_le_mul_right h3 h2) (by omega)

/-- The next stage is not generated by `n` elements. -/
theorem Stage.closure_ne_top (S : Stage) {n c : ℕ} (hc : c ≤ n)
    (a : Fin c → SD (S.par n).ρV) : Subgroup.closure (Set.range a) ≠ ⊤ := by
  intro htop
  let P := S.par n
  obtain ⟨H₂, hy, J, _, Φ, hs, hinv, hJ⟩ := S.par_invariants hc fun i => (a i).grp
  have hall : ∀ g, g ∈ H₂ := by
    intro g
    have h1 : Subgroup.closure (Set.range a) ≤ H₂.comap (SD.proj P.ρV) := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact hy i
    have h2 : (⟨0, g⟩ : SD P.ρV) ∈ H₂.comap (SD.proj P.ρV) := h1 (by
      rw [htop]
      exact Subgroup.mem_top _)
    exact h2
  let D : Subgroup (SD P.ρV) :=
    { carrier := {x | Φ x.vec = 0}
      one_mem' := map_zero Φ
      mul_mem' := fun {x y} hx hy => by
        change Φ (x.vec + P.ρV x.grp y.vec) = 0
        rw [map_add, hinv _ (hall _), hx, hy, add_zero]
      inv_mem' := fun {x} hx => by
        change Φ (-P.ρV x.grp⁻¹ x.vec) = 0
        rw [map_neg, hinv _ (hall _), hx, neg_zero] }
  have hD : ∀ v, SD.inl P.ρV v ∈ D := by
    refine inl_mem_of_normalized P.injV D (fun u d hd => ?_) fun x => ?_
    · let d' : SD P.ρV := d
      have hd' : Φ d'.vec = 0 := hd
      change Φ (SD.inl P.ρV u * d' * (SD.inl P.ρV u)⁻¹).vec = 0
      rw [conj_vec, map_sub, map_add, hinv _ (hall _), hinv _ (hall _)]
      change Φ u + Φ d'.vec - Φ u = 0
      rw [hd']
      abel
    · obtain ⟨w, hw⟩ := P.exists_πV_ne x
      exact ⟨⟨0, SD.inl _ w⟩, map_zero Φ, w, rfl, hw⟩
  have h1 : Nat.card J ≤ 1 := by
    have : Subsingleton J := ⟨fun x y => by
      obtain ⟨v, rfl⟩ := hs x
      obtain ⟨w, rfl⟩ := hs y
      exact (show Φ v = 0 from hD v).trans (show Φ w = 0 from hD w).symm⟩
    exact Finite.card_le_one_iff_subsingleton.mpr this
  have := S.one_le_pow n
  omega

/-! ### The tower -/

/-- The first stage, a group of order `2`. -/
def stageZero : Stage where
  p := 2
  Q := Unit
  V := ZMod 2
  ρ := 1
  N := ⊤
  normalN := inferInstance
  lam := AddMonoidHom.id _
  lam_ne := fun B hB _ => by
    obtain ⟨b, hb⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.mp hB
    exact ⟨b.1, b.2, fun h => hb (Subtype.ext h)⟩
  faithful := fun _ _ => rfl

/-- The stages of the construction. -/
noncomputable def stage : ℕ → Stage
  | 0 => stageZero
  | n + 1 => ((stage n).par n).next

/-- The surjections of the inverse system. -/
noncomputable def down (n : ℕ) : (stage (n + 1)).G →* (stage n).G := ((stage n).par n).down

theorem down_surjective (n : ℕ) : Function.Surjective (down n) := Par.down_surjective _

theorem down_inl (n : ℕ) (v : (stage (n + 1)).V) : down n (SD.inl _ v) = 1 := rfl

theorem down_of_mem_N (n : ℕ) (q : (stage (n + 1)).Q) (hq : q ∈ (stage (n + 1)).N) :
    down n ⟨0, q⟩ = 1 := hq

theorem ker_down_le (n : ℕ) (D : Subgroup (stage (n + 1)).G)
    (hD : ∀ k ∈ (down n).ker, ∀ d ∈ D, k * d * k⁻¹ ∈ D) (B : AddSubgroup (stage n).V)
    (hB : B ≠ ⊥) (hN : ∀ q ∈ (stage n).N, ∀ b ∈ B, (stage n).ρ q b ∈ B)
    (hBD : ∀ b ∈ B, ∃ d ∈ D, down n d = SD.inl _ b) : (down n).ker ≤ D :=
  Par.ker_down_le _ D hD B hB hN hBD

theorem ker_down_noncomm (n : ℕ) :
    ∃ a ∈ (down n).ker, ∃ b ∈ (down n).ker, a * b ≠ b * a := Par.ker_down_noncomm _

theorem stage_ncard_lt {n c : ℕ} (hc : c ≤ n) (E : Set (stage (n + 1)).G) (hE : E.ncard ≤ n) :
    ({x | ∃ a ∈ E, ∃ k, x = k * a * k⁻¹} ^ c).ncard < Nat.card (stage (n + 1)).V :=
  Stage.ncard_conj_pow_lt _ hc E hE

theorem stage_closure_ne_top {n c : ℕ} (hc : c ≤ n) (a : Fin c → (stage (n + 1)).G) :
    Subgroup.closure (Set.range a) ≠ ⊤ :=
  Stage.closure_ne_top _ hc a

theorem stage_solvable : ∀ n, Group.IsSolvable (stage n).G
  | 0 => SD.solvable (Group.isSolvable_of_comm fun (_ _ : Unit) => rfl)
  | n + 1 => SD.solvable (SD.solvable (SD.solvable (stage_solvable n)))

end JustInfiniteDenseNormalSubgroup

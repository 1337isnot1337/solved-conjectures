import Conjectures.StretchedGridFlats.Depth
import Conjectures.EssentialCrMatrixPreimages.Layers

/-!
# The gluing lemma and the proposition in the form of the written proof

`gluing_lemma` and `exists_family` are Lemma 3 and Proposition 4 with the notion of depth from the
written proof, over an arbitrary ordered field. Farkas' lemma turns this notion into the version
with margins of `glue`.
-/

namespace StretchedGridFlats

open Finset Module

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A finite family is `D`-deep in `V` if every nonzero linear functional on `V` is positive on at
least `D` members. -/
def IsDeep {V κ : Type*} [AddCommGroup V] [Module K V] [Fintype κ] (H : κ → V) (D : ℕ) : Prop :=
  ∀ l : V →ₗ[K] K, l ≠ 0 → D ≤ #{j | 0 < l (H j)}

lemma exists_bdd {ι κ : Type*} [Finite ι] [Finite κ] (H : κ → ι → K) :
    ∃ B : K, 1 ≤ B ∧ ∀ j, Bdd B (H j) := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  have h0 : ∀ j, 0 ≤ ∑ i, |H j i| := fun j => sum_nonneg fun i _ => abs_nonneg _
  refine ⟨1 + ∑ j, ∑ i, |H j i|, by linarith [sum_nonneg fun j (_ : j ∈ univ) => h0 j],
    fun j i => ?_⟩
  have h1 := single_le_sum (f := fun i => |H j i|) (fun i _ => abs_nonneg _) (mem_univ i)
  have h2 := single_le_sum (f := fun j => ∑ i, |H j i|) (fun j _ => h0 j) (mem_univ j)
  linarith

/-- If no functional that is nonzero on `V` is nonpositive on the family, its largest value on the
family controls it on the unit ball of `V`. -/
lemma exists_margin {ι κ : Type*} [Finite ι] [Fintype κ] [Nonempty κ] (V : Submodule K (ι → K))
    (H : κ → ι → K) (hHV : ∀ j, H j ∈ V)
    (hpos : ∀ l : (ι → K) →ₗ[K] K, (∀ j, l (H j) ≤ 0) → ∀ v ∈ V, l v = 0) :
    ∃ C : K, 1 ≤ C ∧ ∀ l : (ι → K) →ₗ[K] K, ∃ j, 0 ≤ l (H j) ∧
      ∀ v ∈ V, Bdd 1 v → l v ≤ C * l (H j) := by
  classical
  -- every member of `V` is a combination with nonnegative coefficients
  have hcone : ∀ v ∈ V, ∃ T : K, 0 ≤ T ∧ ∀ (l : (ι → K) →ₗ[K] K) (M : K),
      (∀ j, l (H j) ≤ M) → l v ≤ T * M := by
    intro v hv
    let e := Fintype.equivFin κ
    rcases EssentialCrMatrixPreimages.farkas (K := K) _ (fun i => H (e.symm i)) v with
      ⟨c, hc, h⟩ | ⟨f, hf, hfv⟩
    · refine ⟨∑ i, c i, sum_nonneg fun i _ => hc i, fun l M hM => ?_⟩
      rw [h, map_sum, sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [map_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hM _) (hc i)
    · have := hpos (-f) (fun j => by simpa using hf (e j)) v hv
      rw [LinearMap.neg_apply, neg_eq_zero] at this
      exact absurd this hfv.ne
  obtain ⟨I, β, hβ, -, -, hv⟩ := exists_basis (finrank K V) V rfl
  choose T hT0 hT using fun i => hcone (β i) (hβ i)
  choose T' hT0' hT' using fun i => hcone (-β i) (V.neg_mem (hβ i))
  refine ⟨1 + ∑ i, (T i + T' i), le_add_of_nonneg_right (sum_nonneg fun i _ =>
    add_nonneg (hT0 i) (hT0' i)), fun l => ?_⟩
  obtain ⟨m, -, hm⟩ := exists_max_image univ (fun j => l (H j)) univ_nonempty
  have hm' : ∀ j, l (H j) ≤ l (H m) := fun j => hm j (mem_univ _)
  have hM : 0 ≤ l (H m) := by
    by_contra hcon
    have := hpos l (fun j => (hm' j).trans (not_le.1 hcon).le) _ (hHV m)
    exact hcon this.ge
  refine ⟨m, hM, fun v hvV hv1 => ?_⟩
  have h1 : l v ≤ ∑ i, (T i + T' i) * l (H m) := by
    conv_lhs => rw [hv v hvV]
    rw [map_sum]
    refine sum_le_sum fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    have h2 := hT i l _ hm'
    have h3 := hT' i l _ hm'
    rw [map_neg] at h3
    have h4 : |l (β i)| ≤ (T i + T' i) * l (H m) := by
      have h5 := mul_nonneg (hT0 i) hM
      have h6 := mul_nonneg (hT0' i) hM
      rw [abs_le]
      constructor <;> linarith
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hv1 _)).trans h4
  rw [← sum_mul] at h1
  linarith

/-- A deep family is deep with some margin. -/
lemma exists_deep {ι κ : Type*} [Finite ι] [Fintype κ] (V : Submodule K (ι → K))
    (H : κ → ι → K) (hHV : ∀ j, H j ∈ V) {D : ℕ} (hD : D ≤ Fintype.card κ)
    (hd : ∀ l : (ι → K) →ₗ[K] K, (∃ v ∈ V, l v ≠ 0) → D ≤ #{j | 0 < l (H j)}) :
    ∃ C : K, 1 ≤ C ∧ Deep V H D C := by
  classical
  have key : ∀ A : Finset κ, ∃ C : K, 1 ≤ C ∧ (Fintype.card κ < #A + D →
      ∀ l : (ι → K) →ₗ[K] K, ∃ j ∈ A, 0 ≤ l (H j) ∧
        ∀ v ∈ V, Bdd 1 v → l v ≤ C * l (H j)) := by
    intro A
    by_cases hA : Fintype.card κ < #A + D
    · have hne : A.Nonempty := card_pos.1 (by omega)
      have : Nonempty A := hne.to_subtype
      obtain ⟨C, hC, h⟩ := exists_margin V (fun j : A => H j) (fun j => hHV j) fun l hl v hv => by
        by_contra hcon
        have h1 : D ≤ #Aᶜ := (hd l ⟨v, hv, hcon⟩).trans (card_le_card fun j hj => by
          rw [mem_compl]
          exact fun hjA => absurd (hl ⟨j, hjA⟩) (not_le.2 (mem_filter.1 hj).2))
        have h2 := card_compl_add_card A
        omega
      refine ⟨C, hC, fun _ l => ?_⟩
      obtain ⟨j, hj⟩ := h l
      exact ⟨j, j.2, hj⟩
    · exact ⟨1, le_rfl, fun h => absurd h hA⟩
  choose C hC1 hC using key
  have hC0 : ∀ A, 0 ≤ C A := fun A => zero_le_one.trans (hC1 A)
  refine ⟨1 + ∑ A, C A, le_add_of_nonneg_right (sum_nonneg fun A _ => hC0 A), ?_⟩
  intro l v hv hv1
  by_contra hcon
  set A : Finset κ := {j | l v ≤ (1 + ∑ A, C A) * l (H j)} with hA
  obtain ⟨j, hjA, hj0, hj⟩ := hC Aᶜ (by
    have := card_compl_add_card A
    omega) l
  rw [mem_compl, hA, mem_filter] at hjA
  refine hjA ⟨mem_univ _, (hj v hv hv1).trans (mul_le_mul_of_nonneg_right ?_ hj0)⟩
  have := single_le_sum (f := C) (fun A _ => hC0 A) (mem_univ Aᶜ)
  linarith

/-- **Lemma 3.** The gluing lemma. The norm is the maximum norm of a basis `b` of `V`. The field is
any ordered field; the written proof assumes a real closed field and `D ≥ 1`, and `D'' = 0` if the
kernel of `t` is zero, and none of this is needed. -/
theorem gluing_lemma {V : Type*} [AddCommGroup V] [Module K V] {N : ℕ} (b : Basis (Fin N) K V)
    {t : V →ₗ[K] K} (ht : t ≠ 0) {κ' κ'' : Type*} [Fintype κ'] [Fintype κ''] {D D' D'' : ℕ}
    (hD : D = D' + D'') (H' : κ' → V) (hH' : IsDeep (K := K) H' D')
    (hc' : Fintype.card κ' = D + D') (H'' : κ'' → LinearMap.ker t)
    (hH'' : IsDeep (K := K) H'' D'') (hc'' : D'' ≤ Fintype.card κ'') {θ : K} (hθ : 0 < θ) :
    ∃ (J' : κ' → V) (J'' : κ'' → V),
      (∀ j i, |b.repr (J' j - H' j) i| < θ) ∧ (∀ j i, |b.repr (J'' j - H'' j) i| < θ) ∧
      IsDeep (K := K) (Sum.elim J' J'') D ∧ (∀ s, t (Sum.elim J' J'' s) ≠ 0) ∧
      #{s | 0 < t (Sum.elim J' J'' s)} = D := by
  classical
  set e := b.equivFun with he
  set t' : (Fin N → K) →ₗ[K] K := t ∘ₗ e.symm.toLinearMap with ht'
  have ht'e : ∀ v, t' (e v) = t v := fun v => by simp [ht']
  obtain ⟨v0, hv0⟩ : ∃ v, t v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact ht (LinearMap.ext hcon)
  have hN : Nonempty (Fin N) := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    refine hv0 ?_
    rw [← ht'e, Subsingleton.elim (e v0) 0, map_zero]
  set w : Fin N → K := e ((t v0)⁻¹ • v0) with hw
  have htw : t' w = 1 := by rw [hw, ht'e]; simp [hv0]
  obtain ⟨B1, hB1, hb1⟩ := exists_bdd fun j => e (H' j)
  obtain ⟨B2, hB2, hb2⟩ := exists_bdd fun j => e (H'' j : V)
  obtain ⟨B3, hB3, hb3⟩ := exists_bdd fun _ : Unit => w
  obtain ⟨C1, hC1, hd1⟩ := exists_deep ⊤ (fun j => e (H' j)) (fun _ => trivial) (D := D')
    (by omega) fun l ⟨v, _, hv⟩ => by
      refine hH' (l ∘ₗ e.toLinearMap) fun h => hv ?_
      simpa using LinearMap.congr_fun h (e.symm v)
  obtain ⟨C2, hC2, hd2⟩ := exists_deep (⊤ ⊓ LinearMap.ker t') (fun j => e (H'' j : V))
    (fun j => ⟨trivial, by
      rw [SetLike.mem_coe, LinearMap.mem_ker, ht'e]; exact (H'' j).2⟩) (D := D'') hc''
    fun l ⟨v, hv, hlv⟩ => by
      refine hH'' (l ∘ₗ e.toLinearMap ∘ₗ (LinearMap.ker t).subtype) fun h => hlv ?_
      simpa using LinearMap.congr_fun h ⟨e.symm v, by simpa [ht'] using hv.2⟩
  obtain ⟨n, -, hsup⟩ := exists_sup (K := K) (ι := Fin N)
  obtain ⟨u, -, -, hu0, hu⟩ := hsup ⊤ t'
  set B : K := B1 + B2 + B3 + C1 + C2 + n * t' u with hB
  have hnu : 0 ≤ (n : K) * t' u := by positivity
  have hθ' : 0 < θ⁻¹ := inv_pos.2 hθ
  obtain ⟨J', J'', C, -, hC, -, -, hJ1, hJ2, hJt, hJc, hJd⟩ :=
    glue (O := ⊤) ⊤ t' (w := w) trivial htw (B := B) trivial (by linarith)
      ((hb3 ()).mono (by linarith)) (fun v _ R hR hvR => (hu v trivial R hR hvR).trans (by
        have : 0 ≤ (B1 + B2 + B3 + C1 + C2) * R := mul_nonneg (by linarith) hR
        rw [hB]; linarith))
      hD hc' hc'' (fun _ => trivial) (fun j => (hb1 j).mono (by linarith))
      (hd1.mono (by linarith) (by linarith))
      (fun j => ⟨trivial, by rw [SetLike.mem_coe, LinearMap.mem_ker, ht'e]; exact (H'' j).2⟩)
      (fun j => (hb2 j).mono (by linarith)) (hd2.mono (by linarith) (by linarith))
      (Θ := 1 + θ⁻¹) trivial (by linarith)
  have hΘ : (1 + θ⁻¹)⁻¹ < θ := by
    rw [inv_lt_comm₀ (by linarith) hθ]; linarith
  have hC0 : 0 < C := by linarith
  have hel : ∀ s, e (Sum.elim (fun j => e.symm (J' j)) (fun j => e.symm (J'' j)) s) =
      Sum.elim J' J'' s := by
    rintro (j | j) <;> simp
  have hts : ∀ s, t (Sum.elim (fun j => e.symm (J' j)) (fun j => e.symm (J'' j)) s) =
      t' (Sum.elim J' J'' s) := fun s => by rw [← ht'e, hel]
  refine ⟨fun j => e.symm (J' j), fun j => e.symm (J'' j), fun j i => ?_, fun j i => ?_, ?_,
    fun s h => ?_, ?_⟩
  · have h1 : b.repr (e.symm (J' j) - H' j) i = (J' j - e (H' j)) i := by
      rw [← b.equivFun_apply, ← he, map_sub, e.apply_symm_apply]
    rw [h1]
    exact (hJ1 j i).trans_lt hΘ
  · have h1 : b.repr (e.symm (J'' j) - H'' j) i = (J'' j - e (H'' j : V)) i := by
      rw [← b.equivFun_apply, ← he, map_sub, e.apply_symm_apply]
    rw [h1]
    exact (hJ2 j i).trans_lt hΘ
  · intro l hl
    obtain ⟨v, hv⟩ : ∃ v, 0 < l v := by
      by_contra hcon
      push Not at hcon
      refine hl (LinearMap.ext fun v => le_antisymm (hcon v) ?_)
      have := hcon (-v)
      rw [map_neg] at this
      simpa using this
    obtain ⟨R, hR, hvR⟩ := exists_bdd fun _ : Unit => e v
    have hR0 : 0 < R := by linarith
    refine (hJd (l ∘ₗ e.symm.toLinearMap) (R⁻¹ • e v) trivial ?_).trans
      (card_le_card fun s => ?_)
    · have := (hvR ()).smul (c := R⁻¹) (abs_of_pos (inv_pos.2 hR0)).le
      rwa [inv_mul_cancel₀ hR0.ne'] at this
    · simp only [mem_filter, mem_univ, true_and]
      intro h
      have h1 : 0 < C * (l ∘ₗ e.symm.toLinearMap) (Sum.elim J' J'' s) := by
        refine lt_of_lt_of_le ?_ h
        simp only [map_smul, LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply,
          smul_eq_mul]
        positivity
      rw [← hel] at h1
      simpa using pos_of_mul_pos_right h1 hC0.le
  · rw [hts] at h
    have := hJt s
    rw [h, abs_zero, mul_zero] at this
    linarith
  · simp only [hts]
    exact hJc

/-- A good scaled system of dimension `d`. The rings `O₀, …, O_{d-1}` and the sets `X₁, …, X_d`
are both indexed from `0`, so the set `X b` belongs to the ring `O b` for the equivalence and to
the ring `O (b + 1)` for the bound. -/
structure GoodSystem (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (d : ℕ) where
  /-- the convex subrings `O₀, …, O_{d-1}` -/
  O : Fin d → Subring K
  /-- the sets `X₁, …, X_d` -/
  X : Fin d → Set K
  convex : ∀ b, IsConvex (O b)
  strictMono : StrictMono O
  ne_top : ∀ b, O b ≠ ⊤
  one_le : ∀ b, ∀ x ∈ X b, 1 ≤ x
  bounded : ∀ b c : Fin d, (c : ℕ) = b + 1 → ∃ L ∈ O c, ∀ x ∈ X b, x ≤ L
  bounded_last : ∀ b, ∃ g : K, ∀ x ∈ X b, x ≤ g

/-- **Proposition 4.** Let `W` be a space of affine functions on `K ^ d`, of dimension `d - k`. It
contains a family `H` with `siz d (d - k)` members that is `dep d (d - k)`-deep in `W`, such that
every point of the product outside at most `2 ^ d - 1` layers is on the positive side of exactly
`dep d (d - k)` members, and all values are bounded away from zero. A pair `(b, c)` in `E` stands
for the layer of the points whose coordinate `b` is equivalent to `c`. -/
theorem exists_family {d : ℕ} (hd : 1 ≤ d) (S : GoodSystem K d)
    (W : Submodule K (Fin (d + 1) → K)) :
    ∃ (ι : Type) (_ : Fintype ι) (H : ι → W) (δ : K) (E : Finset (Fin d × K)),
      Fintype.card ι = siz d (finrank K W) ∧ 0 < δ ∧ E.card ≤ 2 ^ d - 1 ∧
      (∀ e ∈ E, e.2 ∈ S.X e.1) ∧ IsDeep (K := K) H (dep d (finrank K W)) ∧
      ∀ x : Fin d → K, (∀ b, x b ∈ S.X b) → (∀ e ∈ E, ¬ Near (S.O e.1) (x e.1) e.2) →
        (∀ j, δ ≤ |aff (H j : Fin (d + 1) → K) x|) ∧
          #{j | 0 < aff (H j : Fin (d + 1) → K) x} = dep d (finrank K W) := by
  classical
  set O' : ℕ → Subring K := fun n => if h : n < d then S.O ⟨n, h⟩ else ⊤ with hO'
  set X' : ℕ → Set K := fun n => if h : n < d then S.X ⟨n, h⟩ else ∅ with hX'
  have hO1 : ∀ n (h : n < d), O' n = S.O ⟨n, h⟩ := fun n h => by simp [hO', h]
  have hO2 : ∀ n, ¬ n < d → O' n = ⊤ := fun n h => by simp [hO', h]
  have hX1 : ∀ n (h : n < d), X' n = S.X ⟨n, h⟩ := fun n h => by simp [hX', h]
  have hG : Good O' X' d := by
    refine ⟨fun b _ => ?_, fun b hb => ?_, fun b hb => ?_, fun b hb => ?_⟩
    · by_cases h : b < d
      · rw [hO1 b h]; exact S.convex _
      · rw [hO2 b h]; exact fun _ _ _ _ _ => trivial
    · rw [hO1 b hb]
      by_cases h : b + 1 < d
      · rw [hO1 _ h]; exact S.strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self b))
      · rw [hO2 _ h]; exact lt_top_iff_ne_top.2 (S.ne_top _)
    · rw [hX1 b hb]; exact S.one_le _
    · rw [hX1 b hb]
      by_cases h : b + 1 < d
      · rw [hO1 _ h]; exact S.bounded ⟨b, hb⟩ ⟨b + 1, h⟩ rfl
      · rw [hO2 _ h]
        obtain ⟨g, hg⟩ := S.bounded_last ⟨b, hb⟩
        exact ⟨g, trivial, hg⟩
  obtain ⟨ι, _, H, B, E, hcard, -, hB, hHW, -, hdeep, hE, hEX, hcov⟩ := covered hd hG _ W rfl
  have hB0 : 0 < B := by linarith
  refine ⟨ι, inferInstance, fun j => ⟨H j, hHW j⟩, B⁻¹,
    E.attach.image fun e => (⟨e.1.1, (hEX e.1 e.2).1⟩, e.1.2),
    hcard, inv_pos.2 hB0, ?_, ?_, ?_, ?_⟩
  · exact card_image_le.trans (by rw [card_attach]; exact hE)
  · intro e he
    obtain ⟨e, -, rfl⟩ := mem_image.1 he
    have := hEX e.1 e.2
    rw [hX1 _ this.1] at this
    exact this.2
  · intro l hl
    obtain ⟨l', hl'⟩ := LinearMap.exists_extend l
    have hll : ∀ v : W, l' v = l v := fun v => LinearMap.congr_fun hl' v
    obtain ⟨v, hv⟩ : ∃ v, 0 < l v := by
      by_contra hcon
      push Not at hcon
      refine hl (LinearMap.ext fun v => le_antisymm (hcon v) ?_)
      have := hcon (-v)
      rw [map_neg] at this
      simpa using this
    obtain ⟨R, hR, hvR⟩ := exists_bdd fun _ : Unit => (v : Fin (d + 1) → K)
    have hR0 : 0 < R := by linarith
    refine (hdeep l' (R⁻¹ • (v : Fin (d + 1) → K)) (W.smul_mem _ v.2) ?_).trans
      (card_le_card fun s => ?_)
    · have := (hvR ()).smul (c := R⁻¹) (abs_of_pos (inv_pos.2 hR0)).le
      rwa [inv_mul_cancel₀ hR0.ne'] at this
    · simp only [mem_filter, mem_univ, true_and]
      intro h
      rw [← hll ⟨H s, hHW s⟩]
      refine pos_of_mul_pos_right (lt_of_lt_of_le ?_ h) hB0.le
      rw [map_smul, smul_eq_mul, hll]
      positivity
  · intro x hx hxE
    obtain ⟨h1, h2⟩ := hcov (pt x) ⟨rfl, fun b hb => by
      rw [hX1 b hb]; simpa [pt, hb] using hx ⟨b, hb⟩⟩ (fun e he => by
      have hed := (hEX e he).1
      have := hxE _ (mem_image_of_mem _ (mem_attach E ⟨e, he⟩))
      rw [hO1 _ hed]
      simpa only [pt, hed, dite_true] using this)
    simp only [ev_pt] at h1 h2
    exact ⟨fun j => (inv_le_iff_one_le_mul₀' hB0).2 (h1 j), h2⟩

/-- For `0 ≤ k < d` the depth in `exists_family` is `Δ_{k,d}` and the size is `Γ_{k,d}`. -/
theorem dep_siz_eq {d k : ℕ} (hk : k < d) : dep d (d - k) = (d - 1).choose k ∧
    (siz d (d - k) : ℚ) = (d - 1).choose k * ((d + k + 1 : ℚ) / (k + 1)) := by
  have h1 : dep d (d - k) = (d - 1).choose k := by
    obtain ⟨s, rfl⟩ : ∃ s, d = s + k + 1 := ⟨d - k - 1, by omega⟩
    have h : s + k + 1 - k = s + 1 := by omega
    rw [h]
    simp only [dep, Nat.add_sub_cancel]
    rw [← Nat.choose_symm_add]
  refine ⟨h1, ?_⟩
  have h2 : (siz d (d - k) : ℚ) * (k + 1) = dep d (d - k) * (k + d + 1) := by
    exact_mod_cast siz_mul hk
  rw [h1] at h2
  field_simp
  linarith

/-- The boundary cases `k = d` and `k = -1` of the depth and the size. -/
theorem dep_siz_boundary {d : ℕ} (hd : 1 ≤ d) :
    dep d 0 = 0 ∧ siz d 0 = 0 ∧ dep d (d + 1) = 0 ∧ siz d (d + 1) = 1 := by
  have h : (d - 1).choose d = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp [dep, siz, h]

end StretchedGridFlats

import Conjectures.MinimalUpmd.Marker
import Mathlib.Tactic.Group

/-!
# Links after adding a marker set

The second half of Section 3 of the written proof: property (N) for the set `Y'` of `addMarkers`, and
Proposition 4 (`addMarkers_level`).
-/

namespace MinimalUpmd

open Set Topology
open scoped Pointwise unitInterval

variable {Γ : Type*} [Group Γ] {n : ℕ} {Y : Set (Config Γ)} {W M N S B₁ D E : Set Γ} {z : Config Γ}

/-- A link of `Y` that does not touch the patterns at the places of `c` gives a link of `Y'` with the
constant marker set `c`. -/
lemma Linked.put_markers {T c : Set Γ} {y y' : Config Γ} (h : Linked Y T y y') (hc : Legal D E c)
    (hyc : ∀ g ∈ c, ∀ s ∈ S, y (g * s) = z s) (hT : ∀ g ∈ c, ∀ s ∈ S, g * s ∉ T) :
    Linked (addMarkers n Y z S D E) T (put n y c) (put n y' c) := by
  obtain ⟨r, η, h1, h2, h3, h4, h5⟩ := h
  refine ⟨r, fun i t => put n (η i t) c, fun i hi => (continuous_put n c).comp (h1 i hi),
    fun i hi t => ⟨⟨η i t, (h2 i hi t).1, c, hc, fun g hg s hs => ?_, rfl⟩, fun g hg =>
      put_congr ((h2 i hi t).2 g hg) Iff.rfl⟩, by simp [h3], by simp [h4],
    fun i hi => by simpa using h5 i hi⟩
  rw [(h2 i hi t).2 _ (hT g hg s hs), hyc g hg s hs]

/-- There is a point `b` of `B₁` such that `hb` avoids `cQ` and `c'Q`. -/
lemma exists_move {Q c c' : Set Γ} (hQ : Q.Finite) (hB : B₁.Finite) (hcard : 2 * Q.ncard < B₁.ncard)
    (hD : Q * B₁⁻¹ ⊆ D) (hc : Packed D c) (hc' : Packed D c') (h : Γ) :
    ∃ b ∈ B₁, h * b ∉ c * Q ∧ h * b ∉ c' * Q := by
  have key : ∀ c : Set Γ, Packed D c → {b ∈ B₁ | h * b ∈ c * Q}.ncard ≤ Q.ncard := by
    intro c hc
    rcases {b ∈ B₁ | h * b ∈ c * Q}.eq_empty_or_nonempty with h0 | ⟨b₀, hb₀, g, hg, q₀, hq₀, he₀⟩
    · rw [h0, ncard_empty]; exact Nat.zero_le _
    · refine (ncard_le_ncard (t := (fun q => h⁻¹ * (g * q)) '' Q) ?_ (hQ.image _)).trans
        (ncard_image_le hQ)
      rintro b ⟨hb, k, hk, q, hq, he⟩
      simp only at he he₀
      have : k = g := by
        refine hc k hk g hg (q * b⁻¹) (hD (mul_mem_mul hq (inv_mem_inv.2 hb))) (q₀ * b₀⁻¹)
          (hD (mul_mem_mul hq₀ (inv_mem_inv.2 hb₀))) ?_
        rw [← mul_assoc, ← mul_assoc, he, he₀, mul_inv_cancel_right, mul_inv_cancel_right]
      subst this
      exact ⟨q, hq, by simp [he]⟩
  by_contra! hcon
  have hsub : B₁ ⊆ {b ∈ B₁ | h * b ∈ c * Q} ∪ {b ∈ B₁ | h * b ∈ c' * Q} := by
    intro b hb
    by_cases h1 : h * b ∈ c * Q
    · exact .inl ⟨hb, h1⟩
    · exact .inr ⟨hb, hcon b hb h1⟩
  have h1 := ncard_le_ncard hsub ((hB.subset fun b hb => hb.1).union (hB.subset fun b hb => hb.1))
  have h2 := ncard_union_le {b ∈ B₁ | h * b ∈ c * Q} {b ∈ B₁ | h * b ∈ c' * Q}
  have h3 := key c hc
  have h4 := key c' hc'
  omega

/-- One half of a link: the pattern of `z` is written at the places of `H`, and then the marker set
`c` is replaced by `P ∪ H`. -/
lemma Level.link_side (l : Level n Y W M N) (hz : z ∈ Y) {y : Config Γ} (hy : y ∈ Y) {c P H T : Set Γ}
    (hc : Legal D E c) (hyc : ∀ g ∈ c, ∀ s ∈ S, y (g * s) = z s) (h1S : (1 : Γ) ∈ S)
    (hD : S * N⁻¹ * M ⊆ D) (hH : Packed D H) (hHc : ∀ h ∈ H, h ∉ c * (S * (S * N⁻¹ * M * N)⁻¹))
    (hPc : P ⊆ c) (hPH : Legal D E (P ∪ H)) (hT1 : H * (S * N⁻¹ * M * N) ⊆ T) (hT2 : c \ P ⊆ T) :
    ∃ v ∈ Y, (∀ h ∈ H, ∀ s ∈ S * N⁻¹, v (h * s) = z s) ∧ (∀ g ∉ H * (S * N⁻¹ * M), v g = y g) ∧
      (∀ g ∈ P ∪ H, ∀ s ∈ S, v (g * s) = z s) ∧
      Linked (addMarkers n Y z S D E) T (put n y c) (put n v (P ∪ H)) := by
  obtain ⟨v, hv, h1, h2⟩ := l.exists_write hz hD hH hy
  have hSS : S ⊆ S * N⁻¹ := fun s hs => by simpa using mul_mem_mul hs (inv_mem_inv.2 l.oneN)
  have hav : ∀ g ∈ c, ∀ s ∈ S, g * s ∉ H * (S * N⁻¹ * M) * N := by
    rintro g hg s hs ⟨_, ⟨h, hh, t, ht, rfl⟩, k, hk, he⟩
    refine hHc h hh ⟨g, hg, s * (t * k)⁻¹, mul_mem_mul hs (inv_mem_inv.2 (mul_mem_mul ht hk)), ?_⟩
    simp only at he ⊢
    rw [← mul_assoc, ← he]
    group
  have hlink := (l.propN (H * (S * N⁻¹ * M)) y hy v hv fun g hg => (h2 g hg).symm)
  have hvc : ∀ g ∈ c, ∀ s ∈ S, v (g * s) = z s := fun g hg s hs => by
    rw [hlink.agree _ (hav g hg s hs), hyc g hg s hs]
  have hvP : ∀ g ∈ P ∪ H, ∀ s ∈ S, v (g * s) = z s := by
    rintro g (hg | hg) s hs
    · exact hvc g (hPc hg) s hs
    · exact h1 g hg s (hSS hs)
  refine ⟨v, hv, h1, h2, hvP, ((hlink.put_markers hc hyc hav).mono ?_).trans
    (Linked.of_proj_eq ⟨v, hv, c, hc, hvc, rfl⟩ ⟨v, hv, _, hPH, hvP, rfl⟩ rfl fun g hg =>
      put_congr rfl ⟨?_, fun h => .inl ?_⟩)⟩
  · rwa [mul_assoc H]
  · rintro (h | h)
    · exact hPc h
    · refine absurd (hT1 ⟨g, h, 1, ?_, mul_one g⟩) hg
      simpa using mul_mem_mul (mul_mem_mul (hSS h1S) l.oneM) l.oneN
  · by_contra hP
    exact hg (hT2 ⟨h, hP⟩)

lemma addMarkers_propN (l : Level n Y W M N) (hz : z ∈ Y) (p : Params M N S B₁ D E) :
    PropN (addMarkers n Y z S D E) (N ∪ N * S⁻¹ ∪
      N * S⁻¹ * E⁻¹ * B₁ * (S * N⁻¹ * M * N)) := by
  rintro R _ ⟨y, hy, c, hc, hyc, rfl⟩ _ ⟨y', hy', c', hc', hyc', rfl⟩ hag
  have hag' := fun g hg => put_inj (l.blank y hy) (l.blank y' hy') (hag g hg)
  have hcl := hc
  have hcl' := hc'
  rw [legal_iff] at hc hc'
  have h1N := l.oneN
  have h1S := p.oneS
  have h1D := p.oneD l.oneM l.oneN
  have hSpD : S * N⁻¹ * M ⊆ D := fun g hg => p.subD (.inl hg)
  set B := N * S⁻¹ with hB
  have h1B : (1 : Γ) ∈ B := by simpa using mul_mem_mul h1N (inv_mem_inv.2 h1S)
  set U := S * N⁻¹ * M * N with hU
  set N' := N ∪ B ∪ B * E⁻¹ * B₁ * U with hN'
  set P : Set Γ := c \ (R * B) with hP
  have hP' : P = c' \ (R * B) := by
    ext g
    refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨?_, h.2⟩⟩
    · exact (hag' g fun hg => h.2 ⟨g, hg, 1, h1B, mul_one g⟩).2.1 h.1
    · exact (hag' g fun hg => h.2 ⟨g, hg, 1, h1B, mul_one g⟩).2.2 h.1
  obtain ⟨H₀, hHZ, hHp, hHm⟩ := exists_maximal_packed {g | ∀ e ∈ E, g * e ∉ P} (p.subD₁ h1D)
  have hQfin : (S * U⁻¹).Finite :=
    p.finS.mul (((p.finS.mul l.finN.inv).mul l.finM).mul l.finN).inv
  choose b hb1 hb2 hb3 using exists_move hQfin p.finB p.card (fun g hg => p.subD (.inr hg))
    hc.1 hc'.1
  set H : Set Γ := (fun h => h * b h) '' H₀ with hH
  -- the new marker set is legal
  have hHpack : Packed D H := by
    rintro _ ⟨h, hh, rfl⟩ _ ⟨k, hk, rfl⟩ d hd d' hd' he
    have := hHp h hh k hk (b h * d) (mul_mem_mul (hb1 h) hd) (b k * d') (mul_mem_mul (hb1 k) hd')
      (by simpa [mul_assoc] using he)
    rw [this]
  have hHP : ∀ h ∈ H, ∀ g ∈ P, ∀ d ∈ D, ∀ d' ∈ D, h * d ≠ g * d' := by
    rintro _ ⟨h, hh, rfl⟩ g hg d hd d' hd' he
    refine hHZ hh (b h * d * d'⁻¹) (p.subE' (mul_mem_mul (mul_mem_mul (hb1 h) hd)
      (inv_mem_inv.2 (p.subD₁ hd')))) ?_
    have : h * (b h * d * d'⁻¹) = g := by
      rw [← mul_assoc, ← mul_assoc, he, mul_inv_cancel_right]
    rwa [this]
  have hlegal : Legal D E (P ∪ H) := by
    refine legal_iff.2 ⟨?_, fun g => ?_⟩
    · rintro g (hg | hg) h (hh | hh) d hd d' hd' he
      · exact hc.1 g hg.1 h hh.1 d hd d' hd' he
      · exact absurd he.symm (hHP h hh g hg d' hd' d hd)
      · exact absurd he (hHP g hg h hh d hd d' hd')
      · exact hHpack g hg h hh d hd d' hd' he
    · by_cases hg : ∀ e ∈ E, g * e ∉ P
      · obtain ⟨h, hh, d, hd, d', hd', he⟩ := hHm g hg
        refine ⟨d * d'⁻¹ * b h, p.subE (mul_mem_mul (mul_mem_mul hd (inv_mem_inv.2 hd')) (hb1 h)),
          .inr ⟨h, hh, ?_⟩⟩
        simp only
        rw [← mul_assoc, ← mul_assoc, he, mul_inv_cancel_right]
      · push Not at hg
        obtain ⟨e, he, h⟩ := hg
        exact ⟨e, he, .inl h⟩
  -- the position of `H`
  have hHR : H * U ⊆ R * N' := by
    rintro _ ⟨_, ⟨h, hh, rfl⟩, u, hu, rfl⟩
    obtain ⟨e, he, hce⟩ := hc.2 h
    have : h * e ∈ R * B := by
      by_contra hcon
      exact hHZ hh e he ⟨hce, hcon⟩
    obtain ⟨r, hr, k, hk, hrk⟩ := this
    refine ⟨r, hr, k * e⁻¹ * b h * u, .inr (mul_mem_mul (mul_mem_mul (mul_mem_mul hk
      (inv_mem_inv.2 he)) (hb1 h)) hu), ?_⟩
    simp only at hrk ⊢
    rw [show r * (k * e⁻¹ * b h * u) = r * k * e⁻¹ * b h * u by simp [mul_assoc], hrk,
      mul_inv_cancel_right]
  have hRB : R * B ⊆ R * N' := mul_subset_mul_left fun g hg => .inl (.inr hg)
  have hcP : ∀ c : Set Γ, c \ (c \ (R * B)) ⊆ R * N' := fun c g hg =>
    hRB (by by_contra h; exact hg.2 ⟨hg.1, h⟩)
  obtain ⟨v, hv, h1, h2, h3, h4⟩ := l.link_side hz hy hcl hyc h1S hSpD hHpack
    (by rintro _ ⟨h, -, rfl⟩; exact hb2 h) (fun g hg => hg.1) hlegal hHR (hcP c)
  obtain ⟨v', hv', h1', h2', h3', h4'⟩ := l.link_side (P := P) (T := R * N') hz hy' hcl' hyc' h1S
    hSpD hHpack (by rintro _ ⟨h, -, rfl⟩; exact hb3 h) (fun g hg => (hP' ▸ hg).1) hlegal hHR
    (hP' ▸ hcP c')
  -- the link in the middle
  have hmid : Linked Y (((R ∪ H * (S * N⁻¹ * M)) \ (H * (S * N⁻¹))) * N) v v' := by
    refine l.propN _ v hv v' hv' fun g hg => ?_
    by_cases hg1 : g ∈ H * (S * N⁻¹)
    · obtain ⟨h, hh, s, hs, rfl⟩ := hg1
      exact (h1 h hh s hs).trans (h1' h hh s hs).symm
    · have hg2 : g ∉ R ∪ H * (S * N⁻¹ * M) := fun h => hg ⟨h, hg1⟩
      rw [h2 g fun h => hg2 (.inr h), h2' g fun h => hg2 (.inr h)]
      exact (hag' g fun h => hg2 (.inl h)).1
  have hmid' := (hmid.put_markers (n := n) hlegal h3 (by
    rintro g hg s hs ⟨r, ⟨hr, hr'⟩, k, hk, he⟩
    simp only at he
    have hrg : r = g * (s * k⁻¹) := by rw [← mul_assoc, ← he, mul_inv_cancel_right]
    rcases hg with hg | hg
    · rcases hr with hr | ⟨h, hh, t, ht, rfl⟩
      · exact hg.2 ⟨r, hr, k * s⁻¹, mul_mem_mul hk (inv_mem_inv.2 hs), by
          simp only; rw [hrg]; group⟩
      · obtain ⟨h₀, -, rfl⟩ := hh
        refine hb2 h₀ ⟨g, hg.1, s * (t * k)⁻¹, mul_mem_mul hs (inv_mem_inv.2
          (mul_mem_mul ht hk)), ?_⟩
        simp only at he ⊢
        rw [← mul_assoc, ← he]
        group
    · exact hr' (hrg ▸ mul_mem_mul hg (mul_mem_mul hs (inv_mem_inv.2 hk))))).mono
    (T' := R * N') (by
      rintro _ ⟨r, ⟨hr | hr, -⟩, k, hk, rfl⟩
      · exact ⟨r, hr, k, .inl (.inl hk), rfl⟩
      · refine hHR ?_
        rw [hU, ← mul_assoc]
        exact mul_mem_mul hr hk)
  exact (h4.trans hmid').trans h4'.symm

/-- **Proposition 4.** Under the conditions (2) and (3) the set `Y'` is a nonempty set of the next
level that has the properties (W), (M), (N) with larger finite sets. -/
theorem addMarkers_level (l : Level n Y W M N) (hz : z ∈ Y) (p : Params M N S B₁ D E) :
    ∃ W' M' N' : Set Γ, W ⊆ W' ∧ M ⊆ M' ∧ N ⊆ N' ∧
      Level (n + 1) (addMarkers n Y z S D E) W' M' N' := by
  have hS := p.finS
  have hB := p.finB
  have hD := p.finD
  have hE := p.finE
  have hM := l.finM
  have hN := l.finN
  set A := M ∪ M * S⁻¹ * E * S * M ∪ M * S⁻¹ * E * (D * D⁻¹) * E⁻¹ * S * M with hA
  have hAf : A.Finite := by
    have h1 := (hM.mul hS.inv).mul hE
    exact (hM.union ((h1.mul hS).mul hM)).union
      ((((h1.mul (hD.mul hD.inv)).mul hE.inv).mul hS).mul hM)
  have hMA : M ⊆ A := fun m hm => .inl (.inl hm)
  refine ⟨_, A ∪ A⁻¹, _, fun w hw => .inl (.inl (.inl hw)), fun m hm => .inl (hMA hm),
    fun m hm => .inl (.inl hm), addMarkers_nonempty l hz p, ?_,
    ((l.finW.union (hD.mul hD.inv)).union hE).union hS, hAf.union hAf.inv,
    (hN.union (hN.mul hS.inv)).union ((((hN.mul hS.inv).mul hE.inv).mul hB).mul
      (((hS.mul hN.inv).mul hM).mul hN)), .inr p.oneS, .inl (hMA l.oneM), .inl (.inl l.oneN), ?_,
    addMarkers_propW l p, ?_, addMarkers_propN l hz p⟩
  · rintro _ ⟨y, hy, c, -, -, rfl⟩
    exact (l.blank y hy).put c
  · rw [union_inv, inv_inv, union_comm]
  · intro y hy y' hy' R
    obtain ⟨v, hv, h1, h2⟩ := addMarkers_propM l hz p y hy y' hy' R
    exact ⟨v, hv, h1, fun g hg => h2 g fun h => hg (mul_subset_mul_left subset_union_left h)⟩

end MinimalUpmd

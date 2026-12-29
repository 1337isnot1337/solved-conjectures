import Conjectures.FreeProPCommensuratorRank.Facts
import Conjectures.FreeProPCommensuratorRank.Graph
import Conjectures.FreeProPCommensuratorRank.Transport
import Conjectures.FreeProPPerfectAutomorphisms.Existence

/-!
# Abstract isomorphisms between commensurators of free pro-p groups

This file proves the results of `results/free-pro-p-commensurator-rank/PROOF.md`.  Let `E` be a free
pro-`q` group and `F` a free pro-`p` group, both of finite rank at least 2.

* `main` (the Theorem): an isomorphism `ψ : Comm E → Comm F` of abstract groups forces `p = q`, it
  is induced by an isomorphism between open subgroups of `E` and `F`, and it is a homeomorphism.
* `corollary1`, `question8` (Question 8 of Barnea, Ershov, Le Boudec, Reid, Vannacci and Weigel):
  for a fixed prime `p` and ranks `d, e ≥ 2` the groups are isomorphic exactly if
  `(d - 1) / (e - 1)` is an integer power of `p`.
* `corollary2`: every automorphism of the abstract group `Comm F` is inner.

The supporting files contain the facts of Section 2 (`FreeFactor`, `Topology`, `Facts`), Lemma 1
(`Topology`), Lemma 2 (`Commensurated`) and Lemmas 3 to 5 (`Graph`).  No cited theorem is assumed.
The groups `Comm F` and free pro-`p` groups are defined in
`Conjectures.FreeProPPerfectAutomorphisms`.
-/

open Topology Pointwise

namespace FreeProPCommensuratorRank

open FreeProPPerfectAutomorphisms FreeProPPerfectAutomorphisms.LocalIso

/-- A closed subgroup `R` of a product of two profinite groups that contains no nontrivial elements
`(e, 1)` and `(1, f)` is the graph of an isomorphism of topological groups between closed
subgroups. -/
theorem exists_equiv_of_graph {E F : Type} [Group E] [TopologicalSpace E] [Group F]
    [TopologicalSpace F] [Profin E] [Profin F] {R : Subgroup (E × F)}
    (hR : IsClosed (R : Set (E × F))) (h1 : ∀ e, (e, (1 : F)) ∈ R → e = 1)
    (h2 : ∀ f, ((1 : E), f) ∈ R → f = 1) :
    ∃ φ : R.map (MonoidHom.fst E F) ≃ₜ* R.map (MonoidHom.snd E F),
      ∀ u : R.map (MonoidHom.fst E F), ((u : E), (φ u : F)) ∈ R := by
  have hRc : CompactSpace R := isCompact_iff_compactSpace.1 hR.isCompact
  have key : ∀ {G : Type} [Group G] [TopologicalSpace G] [Profin G] (π : E × F →* G)
      (_ : Continuous π) (_ : ∀ r ∈ R, π r = 1 → r = 1),
      ∃ e : R ≃ₜ* R.map π, ∀ r : R, (e r : G) = π r := by
    intro G _ _ _ π hπ hinj
    let g : R →* R.map π := π.subgroupMap R
    have hg : Continuous g := (hπ.comp continuous_subtype_val).subtype_mk _
    have hb : Function.Bijective g := by
      refine ⟨(injective_iff_map_eq_one g).2 fun r hr => ?_, π.subgroupMap_surjective R⟩
      exact Subtype.ext (hinj r r.2 (congrArg Subtype.val hr))
    let e := MulEquiv.ofBijective g hb
    exact ⟨{ e with
      continuous_toFun := hg
      continuous_invFun := (hg.homeoOfEquivCompactToT2 (f := e.toEquiv)).symm.continuous },
      fun r => rfl⟩
  obtain ⟨e₁, he₁⟩ := key (MonoidHom.fst E F) continuous_fst fun ⟨a, b⟩ hr h => by
    obtain rfl : a = 1 := h
    rw [h2 b hr]; rfl
  obtain ⟨e₂, he₂⟩ := key (MonoidHom.snd E F) continuous_snd fun ⟨a, b⟩ hr h => by
    obtain rfl : b = 1 := h
    rw [h1 a hr]; rfl
  refine ⟨e₁.symm.trans e₂, fun u => ?_⟩
  obtain ⟨r, rfl⟩ : ∃ r, e₁ r = u := e₁.surjective u
  have h3 : (e₁.symm.trans e₂) (e₁ r) = e₂ r := congrArg e₂ (e₁.symm_apply_apply r)
  rw [h3, he₁, he₂]
  exact r.2

variable {q p : ℕ} [hq : Fact q.Prime] [hp : Fact p.Prime]
variable {E F : Type} [Group E] [TopologicalSpace E] [Group F] [TopologicalSpace F]
  [Profin E] [Profin F]

/-- The Theorem, for ranks written as `l + 1` and `m + 1`. -/
theorem exists_transport_eq {l m : ℕ} {x : Fin (l + 1) → E} {y : Fin (m + 1) → F} (hl : l ≠ 0)
    (hx : IsFreeProP q x) (hm : m ≠ 0) (hy : IsFreeProP p y) (ψ : Comm E ≃* Comm F) :
    ∃ (E₁ : Subgroup E) (F₁ : Subgroup F) (hE : IsOpen (E₁ : Set E)) (hF : IsOpen (F₁ : Set F))
      (φ : E₁ ≃ₜ* F₁), ψ = transport hE hF φ := by
  have hT2 := t2Space_comm hl hx
  have hT2' := t2Space_comm hm hy
  obtain ⟨hNE, hNF⟩ := lemma5 hl hx hm hy ψ
  have hDc := isClosed_Del ψ
  obtain ⟨φ, hφ⟩ := exists_equiv_of_graph hDc
    (fun e he => by rwa [← mem_NE, hNE, Subgroup.mem_bot] at he)
    fun f hf => by rwa [← mem_NF, hNF, Subgroup.mem_bot] at hf
  obtain ⟨e₀, f₀, h₀, he₀, hf₀⟩ := exists_mem_graph_ne_one hl hx hm hy ψ
  -- the two projections are open
  have key : ∀ {G : Type} [Group G] [TopologicalSpace G] [Profin G] {n r : ℕ} (_ : Fact r.Prime)
      (_ : n ≠ 0) {w : Fin (n + 1) → G} (_ : IsFreeProP r w) {S : Subgroup G}
      (_ : IsClosed (S : Set G)) {L : Subgroup (Comm G)} (_ : IsCommensurated L)
      (_ : L ≤ S.map emb) {u : G} (_ : u ≠ 1) (_ : emb u ∈ L), IsOpen (S : Set G) := by
    intro G _ _ _ n r _ hn w hw S hS L hL hLS u hu huL
    have := t2Space_comm hn hw
    have hinj := emb_injective hn hw
    have h1 : L.topologicalClosure ≤ S.map emb :=
      Subgroup.topologicalClosure_minimal _ hLS (hS.isCompact.image continuous_emb).isClosed
    rcases lemma2' hn hw L.isClosed_topologicalClosure
      (h1.trans (Subgroup.map_le_range _ _)) hL.closure with h2 | h2
    · refine absurd ?_ hu
      rw [← Subgroup.mem_bot, ← h2]
      exact L.le_topologicalClosure huL
    · refine Subgroup.isOpen_mono (fun v hv => ?_) h2
      obtain ⟨v', hv', h3⟩ := h1 hv
      exact hinj h3 ▸ hv'
  have hE : IsOpen (((Del ψ).map (MonoidHom.fst E F) : Subgroup E) : Set E) := by
    refine key hq hl hx (hDc.isCompact.image continuous_fst).isClosed (isCommensurated_Lam ψ) ?_
      he₀ ⟨⟨e₀, rfl⟩, ⟨f₀, h₀.symm⟩⟩
    rintro _ ⟨⟨e, rfl⟩, ⟨f, hf⟩⟩
    exact ⟨e, ⟨(e, f), mem_Del hf.symm, rfl⟩, rfl⟩
  have hF : IsOpen (((Del ψ).map (MonoidHom.snd E F) : Subgroup F) : Set F) := by
    refine key hp hm hy (hDc.isCompact.image continuous_snd).isClosed (isCommensurated_Lam ψ.symm) ?_
      hf₀ ⟨⟨f₀, rfl⟩, ⟨e₀, ψ.eq_symm_apply.2 h₀⟩⟩
    rintro _ ⟨⟨f, rfl⟩, ⟨e, he⟩⟩
    exact ⟨f, ⟨(e, f), mem_Del (ψ.eq_symm_apply.1 he), rfl⟩, rfl⟩
  refine ⟨_, _, hE, hF, φ, MulEquiv.ext fun g => ?_⟩
  -- the elements `u` for which the conjugate of `(u, φ(u))` by `(g, ψ(g))` stays in the closure
  let D := (graph (Lam ψ) ψ).topologicalClosure
  let j : (Del ψ).map (MonoidHom.fst E F) →ₜ* E × F :=
    { toFun := fun u => (u, φ u)
      map_one' := by rw [map_one]; rfl
      map_mul' := fun u v => by rw [map_mul]; rfl
      continuous_toFun := continuous_subtype_val.prodMk
        (continuous_subtype_val.comp φ.continuous_toFun) }
  let i : E × F →* Comm E × Comm F := emb.prodMap emb
  have hi : Continuous i :=
    (continuous_emb.comp continuous_fst).prodMk (continuous_emb.comp continuous_snd)
  let W : Subgroup ((Del ψ).map (MonoidHom.fst E F)) :=
    ((MulAut.conj (g⁻¹, ψ g⁻¹) • D).comap i).comap j.toMonoidHom
  have hWc : IsClosed (W : Set ((Del ψ).map (MonoidHom.fst E F))) :=
    ((isClosed_conj_smul (Subgroup.isClosed_topologicalClosure _) _).preimage hi).preimage
      j.continuous_toFun
  have hWi : W.FiniteIndex := by
    have h1 := ((commensurable_closure_graph (isCommensurated_Lam ψ) ψ g⁻¹).1.comap i).comap
      j.toMonoidHom
    rw [show ((graph (Lam ψ) ψ).topologicalClosure.comap i).comap j.toMonoidHom = ⊤ from
      eq_top_iff.2 fun u _ => hφ u] at h1
    exact Subgroup.isFiniteRelIndex_top_iff.1 h1
  have hWo := W.isOpen_of_isClosed_of_finiteIndex hWc
  have hU : IsOpen ((W.map (transMap φ le_rfl).toMonoidHom : Subgroup F) : Set F) :=
    (isOpenEmbedding_transMap hE hF φ hE le_rfl).isOpenMap _ hWo
  have h1 : (transport hE hF φ g)⁻¹ * ψ g = 1 := by
    refine eq_one_of_commute_emb hm hy hU ?_
    rintro _ ⟨u, hu, rfl⟩
    change _ * emb (φ u : F) = emb (φ u : F) * _
    have h2 : (g * emb (u : E) * g⁻¹, ψ g * emb (φ u : F) * (ψ g)⁻¹) ∈ D := by
      have h3 := mem_conj_smul.1 (show i (j u) ∈ MulAut.conj (g⁻¹, ψ g⁻¹) • D from hu)
      change (g⁻¹⁻¹ * emb (u : E) * g⁻¹, (ψ g⁻¹)⁻¹ * emb (φ u : F) * ψ g⁻¹) ∈ D at h3
      rwa [map_inv, inv_inv, inv_inv] at h3
    obtain ⟨⟨v, hv⟩, ⟨f, hf⟩⟩ := closure_graph_le ψ h2
    change emb v = g * emb (u : E) * g⁻¹ at hv
    change emb f = ψ g * emb (φ u : F) * (ψ g)⁻¹ at hf
    rw [← hv, ← hf] at h2
    have hvf : (v, f) ∈ Del ψ := h2
    let v' : (Del ψ).map (MonoidHom.fst E F) := ⟨v, ⟨(v, f), hvf, rfl⟩⟩
    have h3 : f = φ v' := by
      have h4 := (Del ψ).mul_mem ((Del ψ).inv_mem hvf) (hφ v')
      change (v⁻¹ * v, f⁻¹ * (φ v' : F)) ∈ Del ψ at h4
      rw [inv_mul_cancel, ← mem_NF, hNF, Subgroup.mem_bot, inv_mul_eq_one] at h4
      exact h4
    have h5 : transport hE hF φ g * emb (φ u : F) * (transport hE hF φ g)⁻¹ = emb f := by
      rw [h3, ← transport_emb (hE := hE) (hF := hF) u, ← transport_emb (hE := hE) (hF := hF) v',
        ← map_inv, ← map_mul, ← map_mul]
      exact congrArg _ hv.symm
    have h6 := h5.trans hf
    rw [mul_inv_eq_iff_eq_mul] at h6
    rw [mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_assoc, h6]
    group
  exact (inv_mul_eq_one.1 h1).symm

omit [Profin E] [Profin F] hq hp in
/-- A nontrivial group cannot be both pro-`q` and pro-`p` for different primes. -/
theorem prime_eq (hq : q.Prime) (hp : p.Prime) (h : ProP q E) (h' : ProP p E) {u : E} (hu : u ≠ 1) :
    p = q := by
  have := h.toProfin
  by_contra hne
  obtain ⟨N, hN⟩ := exists_openNormal_le (isOpen_compl_singleton (x := u)) hu.symm
  obtain ⟨a, ha⟩ := h.exists_pow_mem N.isOpen' u
  obtain ⟨b, hb⟩ := h'.exists_pow_mem N.isOpen' u
  have hc : Nat.Coprime (q ^ a) (p ^ b) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hq hp).2 (Ne.symm hne))
  have h1 : u ^ (1 : ℤ) ∈ N.toSubgroup := by
    have h2 := Nat.gcd_eq_gcd_ab (q ^ a) (p ^ b)
    rw [hc.gcd_eq_one] at h2
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, h2, zpow_add, zpow_mul, zpow_mul, zpow_natCast,
      zpow_natCast]
    exact N.toSubgroup.mul_mem (N.toSubgroup.zpow_mem ha _) (N.toSubgroup.zpow_mem hb _)
  rw [zpow_one] at h1
  exact hN h1 rfl

/-- **Theorem.** Let `E` be a free pro-`q` group of finite rank `e ≥ 2` and `F` a free pro-`p`
group of finite rank `d ≥ 2`, and let `ψ : Comm E → Comm F` be an isomorphism of abstract groups.
Then `p = q`, there is an isomorphism of topological groups `φ` between open subgroups of `E` and
`F` with `ψ(g) = φ g φ⁻¹` for all `g`, and `ψ` is a homeomorphism. -/
theorem main {e d : ℕ} (he : 2 ≤ e) (hd : 2 ≤ d) {x : Fin e → E} {y : Fin d → F}
    (hx : IsFreeProP q x) (hy : IsFreeProP p y) (ψ : Comm E ≃* Comm F) :
    p = q ∧
    (∃ (E₁ : Subgroup E) (F₁ : Subgroup F) (hE : IsOpen (E₁ : Set E)) (hF : IsOpen (F₁ : Set F))
      (φ : E₁ ≃ₜ* F₁), ∀ g, ψ g = transport hE hF φ g) ∧
    IsHomeomorph ψ := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ e by omega)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d by omega)
  obtain ⟨E₁, F₁, hE, hF, φ, rfl⟩ := exists_transport_eq (by omega) hx (by omega) hy ψ
  refine ⟨?_, ⟨E₁, F₁, hE, hF, φ, fun _ => rfl⟩, ?_⟩
  · obtain ⟨n, hn, -, h1⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
      (index_ne_zero_of_isOpen hE) (x 0)
    exact prime_eq hq.1 hp.1 (hx.proP.of_isOpen hE) ((hy.proP.of_isOpen hF).congr φ.symm)
      (u := ⟨_, h1⟩) fun h => basis_pow_ne_one hx 0 hn.ne' (congrArg Subtype.val h)
  · exact (Homeomorph.mk (transport hE hF φ).toEquiv continuous_transport
      (by exact continuous_transport (hE := hF) (hF := hE) (φ := φ.symm))).isHomeomorph

omit hq [Profin F] in
/-- A free pro-`p` group of rank `m + 1` has open subgroups of rank `p ^ k * m + 1`. -/
theorem exists_open_basis {m : ℕ} {y : Fin (m + 1) → F} (hy : IsFreeProP p y) (k : ℕ) :
    ∃ U : Subgroup F, IsOpen (U : Set F) ∧ ∃ z : Fin (p ^ k * m + 1) → U, IsFreeProP p z := by
  have h1 : HasPart p ⊤ (Fin.elim0 : Fin 0 → F) (m + 1) := by
    let e : F ≃ₜ* (⊤ : Subgroup F) :=
      ContinuousMulEquiv.mk' (Homeomorph.Set.univ F).symm fun _ _ => rfl
    exact ⟨⊤, isOpen_univ, le_rfl, _, (hy.map e).reindex (Equiv.emptySum (Fin 0) (Fin (m + 1))),
      fun i => i.elim0⟩
  obtain ⟨s, ⟨U, hU, -, z, hz, -⟩, h2⟩ := h1.iterate k
  obtain rfl : s = p ^ k * m := by simpa using h2
  exact ⟨U, hU, _, hz.reindex (Equiv.emptySum (Fin 0) _).symm⟩

omit hq in
/-- **Corollary 1 (Question 8).** Let `E` and `F` be free pro-`p` groups of finite ranks `e, d ≥ 2`.
Then `Comm F` and `Comm E` are isomorphic as abstract groups if and only if `(d - 1) / (e - 1)` is a
power of `p` with an integer exponent. -/
theorem corollary1 {e d : ℕ} (he : 2 ≤ e) (hd : 2 ≤ d) {x : Fin e → E} {y : Fin d → F}
    (hx : IsFreeProP p x) (hy : IsFreeProP p y) :
    Nonempty (Comm F ≃* Comm E) ↔ ∃ s : ℤ, ((d : ℚ) - 1) / ((e : ℚ) - 1) = (p : ℚ) ^ s := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ e by omega)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d by omega)
  have hl : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, add_sub_cancel_right]
  constructor
  · rintro ⟨ψ⟩
    obtain ⟨-, ⟨F₁, E₁, hF, hE, φ, -⟩, -⟩ := main hd he hy hx ψ
    obtain ⟨k, -, ⟨z, hz⟩, -⟩ := card_basis_of_isOpen hy hF
    obtain ⟨j, -, -, h1⟩ := card_basis_of_isOpen hx hE
    have h2 := h1 (hz.map φ)
    rw [Nat.card_fin, Nat.add_right_cancel_iff] at h2
    have h3 : (p : ℚ) ^ k * m = (p : ℚ) ^ j * l := by exact_mod_cast h2
    refine ⟨(j : ℤ) - k, ?_⟩
    rw [zpow_sub₀ hp0, zpow_natCast, zpow_natCast, div_eq_div_iff hl (pow_ne_zero _ hp0)]
    linear_combination h3
  · rintro ⟨s, hs⟩
    obtain ⟨k, j, h1⟩ : ∃ k j : ℕ, p ^ k * m = p ^ j * l := by
      rw [div_eq_iff hl] at hs
      obtain ⟨n, rfl | rfl⟩ := s.eq_nat_or_neg
      · exact ⟨0, n, by rw [pow_zero, one_mul]; exact_mod_cast hs⟩
      · refine ⟨n, 0, ?_⟩
        rw [zpow_neg, zpow_natCast] at hs
        have : (p : ℚ) ^ n * m = l := by rw [hs, mul_inv_cancel_left₀ (pow_ne_zero _ hp0)]
        rw [pow_zero, one_mul]
        exact_mod_cast this
    obtain ⟨F₁, hF, z, hz⟩ := exists_open_basis hy k
    obtain ⟨E₁, hE, w, hw⟩ := exists_open_basis hx j
    obtain ⟨φ, -⟩ := hz.exists_aut_of_basis (hw.reindex (finCongr (by rw [h1])))
    exact ⟨transport hF hE φ⟩

/-- Corollary 1 for the free pro-`p` groups `F_d` themselves. -/
theorem question8 (p : ℕ) [Fact p.Prime] {d e : ℕ} (hd : 2 ≤ d) (he : 2 ≤ e) :
    Nonempty (Comm (FreePro p (Fin d)) ≃* Comm (FreePro p (Fin e))) ↔
      ∃ s : ℤ, ((d : ℚ) - 1) / ((e : ℚ) - 1) = (p : ℚ) ^ s := by
  have h1 := isFreeProP_freePro (p := p) (ι := Fin d)
  have h2 := isFreeProP_freePro (p := p) (ι := Fin e)
  have := h1.proP.toProfin
  have := h2.proP.toProfin
  exact corollary1 he hd h2 h1

/-- For `p = 2` the ranks 2, 3, 5 and 9 give isomorphic groups, and rank 4 gives a different one. -/
theorem question8_two :
    (∀ d ∈ ({3, 5, 9} : Set ℕ),
      Nonempty (Comm (FreePro 2 (Fin d)) ≃* Comm (FreePro 2 (Fin 2)))) ∧
      ¬ Nonempty (Comm (FreePro 2 (Fin 4)) ≃* Comm (FreePro 2 (Fin 2))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨?_, ?_⟩
  · rintro d (rfl | rfl | rfl)
    · exact (question8 2 (by norm_num) le_rfl).2 ⟨1, by norm_num⟩
    · exact (question8 2 (by norm_num) le_rfl).2 ⟨2, by norm_num⟩
    · exact (question8 2 (by norm_num) le_rfl).2 ⟨3, by norm_num⟩
  · rw [question8 2 (by norm_num) le_rfl]
    rintro ⟨s, hs⟩
    obtain ⟨n, rfl | rfl⟩ := s.eq_nat_or_neg
    · have h1 : 3 = 2 ^ n := by
        rw [zpow_natCast] at hs
        have h2 : (3 : ℚ) = 2 ^ n := by rw [← Nat.cast_two, ← hs]; norm_num
        exact_mod_cast h2
      rcases n with _ | n
      · omega
      · rw [pow_succ] at h1; omega
    · rw [zpow_neg, zpow_natCast] at hs
      have h1 : ((2 : ℕ) : ℚ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [inv_pow, ← hs] at h1
      norm_num at h1

omit hq in
/-- **Corollary 2.** Every automorphism of the abstract group `Comm F` is inner. -/
theorem corollary2 {d : ℕ} (hd : 2 ≤ d) {y : Fin d → F} (hy : IsFreeProP p y)
    (ψ : Comm F ≃* Comm F) : ∃ b : Comm F, ∀ g, ψ g = b * g * b⁻¹ := by
  obtain ⟨-, ⟨F₁, F₂, h₁, h₂, φ, h⟩, -⟩ := main hd hd hy hy ψ
  refine ⟨commOf ⟨F₁, F₂, h₁, h₂, φ⟩, fun g => ?_⟩
  rw [h, transport_eq_conj, MulAut.conj_apply]

/-! ### Additions of the review -/

open Topology FreeProPPerfectAutomorphisms FreeProPPerfectAutomorphisms.LocalIso

section Review

variable {q p : ℕ} [hq : Fact q.Prime] [hp : Fact p.Prime]
variable {E F : Type} [Group E] [TopologicalSpace E] [Group F] [TopologicalSpace F]
  [Profin E] [Profin F]

/-- The closure of `Λ_E = E ∩ ψ⁻¹(F)` is commensurated and open in `Comm E`.  With `ψ.symm` in place
of `ψ` this is the statement for `Λ_F`. -/
theorem isOpen_closure_Lam {l m : ℕ} {x : Fin (l + 1) → E} {y : Fin (m + 1) → F} (hl : l ≠ 0)
    (hx : IsFreeProP q x) (hm : m ≠ 0) (hy : IsFreeProP p y) (ψ : Comm E ≃* Comm F) :
    IsCommensurated (Lam ψ).topologicalClosure ∧
      IsOpen ((Lam ψ).topologicalClosure : Set (Comm E)) := by
  have hT2 := t2Space_comm hl hx
  have hcom := (isCommensurated_Lam ψ).closure
  have hle : (Lam ψ).topologicalClosure ≤ (emb : E →* Comm E).range :=
    Subgroup.topologicalClosure_minimal _ inf_le_left
      (Subgroup.isClosed_of_isOpen _ isOpen_range_emb)
  refine ⟨hcom, ?_⟩
  rcases lemma2' hl hx (Lam ψ).isClosed_topologicalClosure hle hcom with h | h
  · obtain ⟨e, f, h1, he, -⟩ := exists_mem_graph_ne_one hl hx hm hy ψ
    refine absurd ?_ he
    rw [← Subgroup.mem_bot, ← h]
    exact (Lam ψ).le_topologicalClosure ⟨⟨e, rfl⟩, ⟨f, h1.symm⟩⟩
  · exact isOpen_of_le h fun u hu => hu

/-- The abstract groups `Comm E` and `Comm F` are isomorphic if and only if they are isomorphic as
topological groups. -/
theorem nonempty_mulEquiv_iff {e d : ℕ} (he : 2 ≤ e) (hd : 2 ≤ d) {x : Fin e → E} {y : Fin d → F}
    (hx : IsFreeProP q x) (hy : IsFreeProP p y) :
    Nonempty (Comm E ≃* Comm F) ↔ Nonempty (Comm E ≃ₜ* Comm F) := by
  refine ⟨fun ⟨ψ⟩ => ?_, fun ⟨ψ⟩ => ⟨ψ.toMulEquiv⟩⟩
  have h := (main he hd hx hy ψ).2.2
  exact ⟨{ ψ with
    continuous_toFun := h.continuous
    continuous_invFun := (ψ.toEquiv.toHomeomorphOfIsInducing h.isInducing).symm.continuous }⟩

end Review

section Quotients

variable {E F : Type} [Group E] [Group F]

/-- **The isomorphisms (1), for a subgroup `D` of a product.**  Let `P` and `Q` be the projections of
`D` to `E` and `F`, and let `K = {u | (u, 1) ∈ D}` and `L = {v | (1, v) ∈ D}`.  Then
`P / K ≅ D / (K × L) ≅ Q / L`.  For `D = Del ψ` the groups `K` and `L` are `NE ψ` and `NF ψ`. -/
theorem exists_quotient_equiv (D : Subgroup (E × F)) :
    let K := D.comap (MonoidHom.inl E F)
    let L := D.comap (MonoidHom.inr E F)
    let P := D.map (MonoidHom.fst E F)
    let Q := D.map (MonoidHom.snd E F)
    ∃ (_ : (K.subgroupOf P).Normal) (_ : (L.subgroupOf Q).Normal)
      (_ : ((K.prod L).subgroupOf D).Normal),
      Nonempty (D ⧸ (K.prod L).subgroupOf D ≃* P ⧸ K.subgroupOf P) ∧
        Nonempty (D ⧸ (K.prod L).subgroupOf D ≃* Q ⧸ L.subgroupOf Q) := by
  intro K L P Q
  have hK : (K.subgroupOf P).Normal := by
    refine ⟨?_⟩
    rintro ⟨n, hn'⟩ hn ⟨_, ⟨⟨a, b⟩, hab, rfl⟩⟩
    have h1 : (n, (1 : F)) ∈ D := hn
    have h2 := D.mul_mem (D.mul_mem hab h1) (D.inv_mem hab)
    change (a * n * a⁻¹, (1 : F)) ∈ D
    simpa using h2
  have hL : (L.subgroupOf Q).Normal := by
    refine ⟨?_⟩
    rintro ⟨n, hn'⟩ hn ⟨_, ⟨⟨a, b⟩, hab, rfl⟩⟩
    have h1 : ((1 : E), n) ∈ D := hn
    have h2 := D.mul_mem (D.mul_mem hab h1) (D.inv_mem hab)
    change ((1 : E), b * n * b⁻¹) ∈ D
    simpa using h2
  let g : D →* P ⧸ K.subgroupOf P := (QuotientGroup.mk' _).comp ((MonoidHom.fst E F).subgroupMap D)
  let h : D →* Q ⧸ L.subgroupOf Q := (QuotientGroup.mk' _).comp ((MonoidHom.snd E F).subgroupMap D)
  have hg : Function.Surjective g :=
    (QuotientGroup.mk'_surjective _).comp ((MonoidHom.fst E F).subgroupMap_surjective D)
  have hh : Function.Surjective h :=
    (QuotientGroup.mk'_surjective _).comp ((MonoidHom.snd E F).subgroupMap_surjective D)
  have hgk : g.ker = (K.prod L).subgroupOf D := by
    ext ⟨⟨a, b⟩, hab⟩
    refine (QuotientGroup.eq_one_iff _).trans ?_
    change (a, (1 : F)) ∈ D ↔ (a, (1 : F)) ∈ D ∧ ((1 : E), b) ∈ D
    refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
    simpa using D.mul_mem (D.inv_mem h) hab
  have hhk : h.ker = (K.prod L).subgroupOf D := by
    ext ⟨⟨a, b⟩, hab⟩
    refine (QuotientGroup.eq_one_iff _).trans ?_
    change ((1 : E), b) ∈ D ↔ (a, (1 : F)) ∈ D ∧ ((1 : E), b) ∈ D
    refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    simpa using D.mul_mem hab (D.inv_mem h)
  have hN : ((K.prod L).subgroupOf D).Normal := hgk ▸ inferInstance
  exact ⟨hK, hL, hN,
    ⟨(QuotientGroup.quotientMulEquivOfEq hgk.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective g hg)⟩,
    ⟨(QuotientGroup.quotientMulEquivOfEq hhk.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective h hh)⟩⟩

end Quotients

end FreeProPCommensuratorRank

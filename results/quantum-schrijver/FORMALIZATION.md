# Lean formalization of the quantum Schrijver bounds

[Lean source](../../lean/Conjectures/QuantumSchrijver.lean) · module `Conjectures.QuantumSchrijver` · namespace `QuantumSchrijver`

The module covers two parts of the [written proof](bounds.md). The counterexample to the proposed upper estimate (Problem 8.3) in dimension two is proved without extra hypotheses. Theorem 1, inequalities (7) and (8) of Eriksson's Conjecture 1.1, is proved in every dimension under one explicit hypothesis: the published pairing inequality of Anari and Oveis Gharan, which is not formalized here. All declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. The module uses no `sorry` and no custom axioms.

## Definitions

* `Mat n` is the type of complex $`n\times n`$ matrices `Matrix (Fin n) (Fin n) ℂ`.
* `mixedDisc A` is the source's normalization $`D(A)=[z_1\cdots z_n]\det(\sum_i z_iA_i)`$, taken literally as an `MvPolynomial` coefficient of the determinant of the formal pencil. The theorem `mixedDisc_eq` proves the expansion $`D(A)=\sum_{\sigma}\det[\text{column } j \text{ of } A_{\sigma(j)}]_j`$.
* Matrix functions $`\log X`$ and $`h(P)`$ use Mathlib's continuous functional calculus `cfc` for Hermitian matrices. Here $`h(x)=-x\log x+(1-x)\log(1-x)`$ is `hEnt`. Mathlib sets `Real.log 0 = 0`, which gives the convention $`0\log0=0`$.
* `Qset n` is $`\mathcal Q_n`$: tuples of positive semidefinite matrices of trace one with sum $`I`$. `betheTerm X P` is $`\mathrm{tr}[P\log X+h(P)]`$ (real part). `betheM A` is $`M(A)`$, the supremum over $`Q\in\mathcal Q_n`$ of $`\sum_if(A_i,Q_i)`$. For the counterexample the supremum is attained, and Lean proves this.

## Counterexample to Problem 8.3 (unconditional)

The tuple `ceA ε` is $`A_1=P+\varepsilon(I-P)`$, $`A_2=R+\varepsilon(I-R)`$ with $`P=uu^*`$, $`R=vv^*`$, $`u=(1,0)`$ and $`v=(\sqrt3/2,1/2)`$.

**Lean excerpt**
```lean
theorem problem83_counterexample :
    (∀ i, (ceA (1 / 256) i).PosDef) ∧
    mixedDisc (ceA (1 / 256)) = ((67073 / 262144 : ℝ) : ℂ) ∧
    betheM (ceA (1 / 256)) = (1 / 2) * Real.log (1 / 256) ∧
    (2 : ℝ) ^ ((2 : ℝ) / 2) * Real.exp (betheM (ceA (1 / 256))) = 1 / 8 ∧
    ¬ ((mixedDisc (ceA (1 / 256))).re ≤
        (2 : ℝ) ^ ((2 : ℝ) / 2) * Real.exp (betheM (ceA (1 / 256))))

theorem problem83_unbounded (C : ℝ) :
    ∃ A : Fin 2 → Mat 2, (∀ i, (A i).PosDef) ∧
      C * Real.exp (betheM A) < (mixedDisc A).re
```

The supporting results are `ce_mixedDisc`, which gives $`D(A_\varepsilon)=(1+6\varepsilon+\varepsilon^2)/4`$ exactly, and `ce_betheM`, which gives $`M(A_\varepsilon)=\tfrac12\log\varepsilon`$ for $`0\lt\varepsilon\lt1`$. The upper bound on $`M`$ quantifies over all complex density tuples $`Q`$. It uses the exact cancellation $`h(1-x)=-h(x)`$ of the entropy terms and the identity $`\log A_i=(\log\varepsilon)(I-P_i)`$, which holds by functional calculus on an idempotent. It finishes with $`R-P+\tfrac12I=ww^*`$ for $`w=(1/2,\sqrt3/2)`$. The maximizer is $`Q^*=(w'w'^*,ww^*)`$ with $`w'=(\sqrt3/2,-1/2)`$. All arithmetic with $`\sqrt3`$ is exact.

## Theorem 1, conditional on Anari–Oveis Gharan

`AOGPairing` states [Anari and Oveis Gharan, Theorem 1.1, inequality (4)](https://arxiv.org/pdf/1702.02937#page=3) at a fixed exponent vector $`\alpha\in[0,1]^E`$. It applies to multiaffine real stable polynomials with nonnegative coefficients, and each polynomial is encoded by its coefficient function on subsets, `c : Finset E → ℝ`.

**Lean excerpt**
```lean
def AOGPairing : Prop :=
  ∀ (E : Type) [Fintype E] [DecidableEq E] (c d : Finset E → ℝ) (α : E → ℝ),
    (∀ T, 0 ≤ c T) → (∀ T, 0 ≤ d T) → IsStableMA c → IsStableMA d →
    (∀ e, 0 ≤ α e) → (∀ e, α e ≤ 1) →
    (∏ e, α e ^ α e * (1 - α e) ^ (1 - α e)) * capMA α c * capMA α d ≤ ∑ T, c T * d T

theorem quantum_schrijver_bounds_of_AOG (hAOG : AOGPairing) {n : ℕ} (A : Fin n → Mat n)
    (hpsd : ∀ i, (A i).PosSemidef) (htr : ∀ i, (A i).trace = 1) (hsum : ∑ i, A i = 1) :
    (∏ i, (1 - A i).det) ≤ mixedDisc (fun i => A i * (1 - A i)) ∧
    ((Real.exp (∑ i, ((1 - A i) * cfc Real.log (1 - A i)).trace.re) : ℝ) : ℂ) ≤
      mixedDisc A
```

`IsStableMA c` means the polynomial has no zero when every coordinate lies in the open upper half-plane. `capMA α c` is $`\inf_{z\gt0}p(z)/\prod_ez_e^{\alpha_e}`$. The pairing $`q(\partial)p(0)`$ of multiaffine polynomials is $`\sum_Tc_Td_T`$. Real powers use Mathlib's `Real.rpow`, where $`0^0=1`$. The hypothesis asserts the published inequality for every exponent vector $`\alpha\in[0,1]^E`$, each instance separately; no supremum over $`\alpha`$ is taken. Because `IsStableMA` excludes the zero polynomial, `AOGPairing` is implied by the published Theorem 1.1, so the assumption is no stronger than the literature.

The inequalities are stated in $`\mathbb C`$ with Mathlib's `ComplexOrder`. They therefore also assert that both mixed discriminants are real. The theorem holds for every $`n`$, which includes the stated range $`n\ge2`$. It needs no positive-definite regularization: eigenvalues zero and one are handled directly by `Real.rpow`.

The proof follows the written argument. The frame lemma `frame_lemma` carries most of it.

**Lean excerpt**
```lean
theorem frame_lemma (hAOG : AOGPairing) (g : E → Fin n) (v : E → Fin n → ℂ) (α w : E → ℝ)
    (hunit : ∀ e, star (v e) ⬝ᵥ v e = 1) (hα0 : ∀ e, 0 ≤ α e)
    (hgrp : ∀ i, ∑ e ∈ Finset.univ.filter (fun e => g e = i), α e = 1)
    (hspan : ∑ e, (α e : ℂ) • proj (v e) = 1) (hw : ∀ e, 0 ≤ w e) :
    ∃ r : ℝ, mixedDisc (frameTuple g v w) = r ∧
      ∏ e, (1 - α e) ^ (1 - α e) * (w e / α e) ^ α e ≤ r
```

This multiplicative form allows $`w_e=0`$. The proof of `frame_lemma` uses the following checked components.

* The expansion of $`\det(\sum_ez_ev_ev_e^*)`$ into multiaffine coefficients, with each coefficient equal to $`\lvert\det V_T\rvert^2`$: `evalMA_cCoef`, `cCoef_image`.
* The pairing identity $`D(B)=\sum_Tc_Td_T`$: `mixedDisc_frameTuple`.
* Real stability of both polynomials from the spanning condition: `det_sum_proj_ne_zero`.
* The normalizations $`p(\alpha)=1`$ and $`\sum_{T\ni e}c_T\alpha^T=\alpha_e`$, obtained from the matrix determinant lemma: `sum_mem_alpha`.
* The weighted AM–GM capacity bounds: `evalMA_ge_of_normalized`, `prod_groups_ge`.

Theorem 1 then applies the lemma to the eigen-decompositions of the $`A_i`$, with one group of eigenvectors per matrix.

## Not covered

* The Anari–Oveis Gharan inequality itself, which remains a hypothesis. Theorem 1 is therefore only a conditional formalization.
* Theorem 2: the congruence identity for $`\Gamma`$, the lower bound $`\exp M(A)\le D(A)`$ on arbitrary positive definite inputs, the commuting case and the dimension-only upper estimate.
* Theorem 3 in dimensions $`n\ge3`$, and its trace-one normalization in every dimension. Only $`n=2`$ is formalized, and the witnesses `ceA ε` have trace $`1+\varepsilon`$ rather than $`1`$. The Lean names `problem83_counterexample` and `problem83_unbounded` therefore cover neither the trace-one statement nor $`n\ge3`$.
* The [order-three supplement](sharp-three.md) and the [cyclic principal-minor construction](principal-minors.md).

## Integration status

`lean/Conjectures.lean` imports `Conjectures.QuantumSchrijver`, and `lean/ProofAudit.lean` and `scripts/verify_lean.sh` list it. The [result page](README.md) and `docs/lean-status.md` record partial Lean verification.

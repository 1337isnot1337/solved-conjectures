# Lean formalization of the dyadic square-root case

The final statement is `Erdos263Dyadic.irrational_sum_floor`. It is the headline theorem of this result: for every real $c>0$, with

```math
 b_n=\left\lfloor 2^{2^n}\left(1+\frac{c}{\sqrt{n+1}}\right)\right\rfloor \qquad(n\ge 0),
```

the series $\sum_{n\ge0} 1/b_n$ is irrational. The theorem quantifies over every real $c>0$, rational or irrational. The series is the Lean `tsum` of the real numbers $1/b_n$, where $b_n$ is the integer floor cast to the reals. The module also proves that this series is summable (`summable_inv_b`), so the `tsum` is the actual sum and not Lean's default value for a divergent series.

**Lean excerpt**

```lean
theorem irrational_sum_floor (c : ℝ) (hc : 0 < c) :
    Irrational (∑' n : ℕ,
      (1 : ℝ) / (⌊(2 : ℝ) ^ (2 ^ n) * (1 + c / Real.sqrt ((n : ℝ) + 1))⌋ : ℝ))
```

`#print axioms Erdos263Dyadic.irrational_sum_floor` reports only `propext`, `Classical.choice` and `Quot.sound`. The file contains no `sorry`, custom axiom, `native_decide` or `implemented_by`, and it does not raise `maxHeartbeats`.

## Route

The Lean proof follows the [short proof](algebraic-approximation.md) with one change: it avoids Ridout's theorem and general height machinery, which Mathlib lacks.

* **Doubling.** With $v_n=1+c/\sqrt{n+1}$, the index map $n\mapsto 4n+3$ gives $v_{4n+3}=(v_n+1)/2$ exactly (`v_four`), which eliminates $c$.
* **Integer coordinates.** If the sum equals a rational $r_0$, then $C_n=D_nT_n$ is a positive integer, where $T_n$ is the tail and $D_n$ the product of the first $n$ denominators times the denominator of $r_0$. The ratios $r_n=C_{n+1}/C_n$ give an exact recurrence for $w_n=b_n/2^{2^n}$ (`w_rec`), and $C_n\le \mathrm{den}(r_0)(1+c)^n$ (`Ci_le`).
* **Approximate algebraic points.** For large $n$ the polynomial $f_n(t)=(t^2/r_n+1)/2-((t+1)/2)^{16}/B_n$ satisfies $|f_n(w_n)|\le 1000/E_n$ and is strictly decreasing near 1, so it has a unique root $z_n$ with $|z_n-w_n|\le 500/E_n$ (`f_w_bound`, `root_exists`, `root_unique`).
* **Liouville via resultants.** `liouville_res` is a self-contained Liouville inequality for an integer polynomial evaluated at a root of another integer polynomial, proved from the product formula for the resultant over $\mathbb C$. The heights grow only exponentially in $n$, while the errors decay doubly exponentially. Hence for all large $n$ both relations below hold exactly (`step_Ψ`, `step_Ξ`, `exact_eventually`):

```math
 z_{n+1}=\frac{z_n^2}{r_n},\qquad (n+1)(z_n-1)^2=(n+2)(z_{n+1}-1)^2 .
```

* **Endgame.** The second relation makes $(n+1)(z_n-1)^2$ constant, so $z_{4n+3}=(z_n+1)/2$. Every complex conjugate $\beta$ of $z_N$ over $\mathbb Q$ generates a sequence satisfying both the squaring and the halving relations. `conj_rigid` shows that this forces $\beta=z_N$, so `rat_of_conj` makes $z_N$ rational. Then $z_{N+1}$ is rational and $(N+1)(N+2)$ would be the square of a rational, hence of an integer, which is impossible (`no_rational_sum`).

## Coverage

The module proves the complete headline theorem for every real $c>0$. It does not cover the generalizations on the [landing page](README.md): the relative-error tolerance $O(\exp(-n^\theta))$, the finite families of power-logarithmic perturbations, other algebraic bases, the recurrence criteria, or the spacing and gap estimates. The unrestricted Erdős 263(i) question remains open and is not claimed.

## Validation

* **Local validation (done).** On 2026-12-18 the module was checked in an agent container, not on homelab, with the pinned toolchain (Lean 4.35.0, Mathlib v4.35.0): `lake env lean -DwarningAsError=true Conjectures/Erdos263Dyadic.lean` gave no errors or warnings, and `lake build Conjectures.Erdos263Dyadic` completed. A separate file importing the module ran `#print axioms` on `irrational_sum_floor` and `summable_inv_b`; both report only `propext`, `Classical.choice` and `Quot.sound`. An independent adversarial review recompiled the file and found no mathematical or faithfulness defect.
* **Package gate.** The module is imported by `lean/Conjectures.lean`, its main theorems are listed in `lean/ProofAudit.lean`, and it is part of `scripts/verify_lean.sh`, which rebuilds it, audits its axioms and replays it in the kernel. No homelab rerun or hosted CI result is recorded here yet.

[Lean source](../../lean/Conjectures/Erdos263Dyadic.lean)

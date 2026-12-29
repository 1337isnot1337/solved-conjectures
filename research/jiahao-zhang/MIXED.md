# Coefficientwise supermodularity for two layers

[Jiahao Zhang's Conjecture 2.14](https://arxiv.org/html/2610.33037v1#S2.SS6)
asks three questions about the gamma increment. We prove the coefficient
assertion for all layer sizes and determine exactly which coefficients
are positive.

[Zixuan He’s Proposition 2](https://worldresearchstate.com/research/papers/WRS-P002245/v/1/paper.pdf#page=3) gives an earlier chain argument for coefficient nonnegativity and nonvanishing of $\Delta_{a,b}$ outside $(1,1)$. The theorem below specifies the support and also controls the mixed difference $M_{a,b}$. The [Zenodo deposit](https://zenodo.org/records/24797605) was removed on 18 December. [DataCite registered the announcement](https://api.datacite.org/dois/10.5281/zenodo.24797604) on 3 December 2026. The [counterexamples](README.md) concern real-rootedness and interlacing.

## Theorem

For positive integers $a,b$, let $\Gamma_{a,b}$ be the polynomial defined by

```math
H_{(a,b)}(t)=(1+t)^{a+b-1}\Gamma_{a,b}\!\left(\frac{t}{(1+t)^2}\right),
```

where $H$ is the characteristic Chow polynomial of the principal
composition interval. Extend both axes by $\Gamma_{a,0}=\Gamma_{0,b}=1$.
Write

```math
\Delta_{a,b}=\Gamma_{a,b}-\Gamma_{a,b-1},\qquad
M_{a,b}=\Delta_{a,b}-\Delta_{a-1,b},\qquad
d=\min(a,b)-\mathbf{1}_{a=b}.
```

Each polynomial below has **strictly positive** coefficients in the indicated
degrees and zero coefficients elsewhere. A reversed interval is empty.

| Polynomial | First degree | Last degree |
| --- | --- | --- |
| $\Gamma_{a,b}$ | $0$ | $d$ |
| $\Delta_{a,b}$ | $1$ | $d$ |
| $M_{a,b}$ | $1+\mathbf{1}_{a=b}$ | $d$ |

In particular, the only zero increment for positive sizes is $\Delta_{1,1}$.
Every mixed difference is coefficientwise nonnegative. Summing over a
rectangle gives, for $0\le p\le a$ and $0\le q\le b$,

```math
\Gamma_{p,b}+\Gamma_{a,q}\le_{\mathrm{coeff}}\Gamma_{a,b}+\Gamma_{p,q}.
```

## Proof

Let $f_0=f_1=1$ and $f_n=f_{n-1}-sf_{n-2}$ for $n\ge2$.
[Zhang, Proposition 2.11, equations (31) and (32)](https://arxiv.org/html/2610.33037v1#S2.SS6)
and symmetry give

```math
M_{a,b}=s\left(\Gamma_{a-1,b-1}-\mathbf{1}_{a=b}f_{a-1}\right).
```

This also holds on the first row and column. Indeed,
$\Gamma_{1,b}=1+(b-1)s$ by Zhang's equation (10) and $\Gamma_{1,1}=1$.
Thus $M_{1,1}=0$, while $M_{1,b}=s$ for $b>1$, and similarly after reversal.
The axes and this identity determine the array uniquely by increasing $a+b$.

**Controlling the signed diagonal term.**
Write $g_{a,b,k}=[s^k]\Gamma_{a,b}$ and $u_{n,k}=[s^k]f_n$.
We prove two simultaneous assertions by induction on $k$. All mixed
coefficients in degree $k$ are nonnegative, and
$\lvert u_{n,k}\rvert\le g_{n,n,k}$ for every $n$.
At degree zero all entries and corrections have constant term one.

Assume both assertions at degree $k$. Summing mixed differences from the
axes shows $g_{a,b,k}$ is nondecreasing in each index and nonnegative.
The formula for $M$ now gives nonnegative mixed coefficients in degree
$k+1$, including on the diagonal. Hence the same monotonicity holds in
degree $k+1$.

For $n\ge2$, use the off-diagonal cell $(n,n-1)$ to obtain

```math
\begin{aligned}
g_{n,n-1,k+1}
&=g_{n-1,n-1,k+1}+g_{n,n-2,k+1}-g_{n-1,n-2,k+1}+g_{n-1,n-2,k}
\\ &\ge g_{n-1,n-1,k+1}+g_{n-2,n-2,k}.
\end{aligned}
```

The two terms on the last line dominate the two terms in the recursion
for $u_{n,k+1}$. More precisely, by induction on $n$ within degree $k+1$,

```math
\lvert u_{n,k+1}\rvert
\le \lvert u_{n-1,k+1}\rvert+\lvert u_{n-2,k}\rvert
\le g_{n,n-1,k+1}\le g_{n,n,k+1}.
```

The cases $n=0,1$ use $u_{n,k+1}=0$. This finishes the induction and gives
the stronger bound by the **preceding entry** $g_{n,n-1,k+1}$ for $n\ge1$.

**Degrees and strictness.**
For the upper bound, the first row and column are explicit.
For $a,b\ge2$, use induction on $a+b$ in the formula for $M$.
The three neighboring entries have degree at most $d$, and
$s\Gamma_{a-1,b-1}$ has degree at most $d$. On the diagonal $a=b=n$,
the recurrence gives $\deg f_{n-1}\le\lfloor(n-1)/2\rfloor\le n-2$.
This proves the same upper bound for $\Gamma$, $\Delta$ and $M$.

For strictness, induct on the degree, starting from the constant term of
$\Gamma$. Fix $1\le k\le d$. Off the diagonal,
$[s^k]M_{a,b}=g_{a-1,b-1,k-1}>0$ by induction, using the axis constant when
$k=1$. Since $\Delta_{a-1,b}$ is nonnegative this gives positivity of
$\Delta_{a,b}$ and then of $\Gamma_{a,b}$ in degree $k$.
On the diagonal $a=b=n$ we have
$\Delta_{n,n}\ge_{\mathrm{coeff}}\Delta_{n-1,n}$. The latter is positive
in every degree from $1$ through $n-1$ by the off-diagonal step just proved.
This completes the induction for the entries and increments.

Finally $[s]M_{n,n}=0$ by cancellation of constant terms. For
$2\le k\le n-1$ the stronger bound on the correction gives

```math
[s^k]M_{n,n}
=g_{n-1,n-1,k-1}-u_{n-1,k-1}
\ge [s^{k-1}]\Delta_{n-1,n-1}>0.
```

This proves the table.

## Checks and scope

[MixedDifferences.lean](MixedDifferences.lean) defines integer coefficients
by the mixed recurrence above. In namespace `TwoLayer`, `gamma a b k`
uses indices $(a,b)$, `delta a b k` uses $(a,b+1)$ and `mixed a b k`
uses $(a+1,b+1)$. The nonnegativity and exact support theorems and
`supermodular` are unconditional for these definitions. The identification
of the recurrence with the poset definition uses Zhang's written argument.

[verify_mixed.py](verify_mixed.py) independently computes the Möbius
function and inverts the reduced characteristic function on the interval
below $(12,12)$. It expands the resulting Chow polynomials in the gamma
basis and checks the recurrence, correction bound and all supports for
144 ordered pairs. This is a finite check of the source translation.

Run from this directory with the repository's pinned Lean version.

```sh
python3 -I -B verify_mixed.py
out=$(mktemp -d)
export LEAN_PATH="$out"
toolchain=+leanprover/lean4:v4.35.0
lean "$toolchain" -j1 -DwarningAsError=true -o "$out/MixedDifferences.olean" MixedDifferences.lean
leanchecker "$toolchain" -v MixedDifferences
(
  echo 'import MixedDifferences'
  for name in mixed_succ mixed_off_diag delta_mono gamma_nonneg delta_nonneg \
      mixed_nonneg gamma_pos_iff delta_pos_iff \
      mixed_off_diag_pos_iff mixed_diag_pos_iff correction_bound supermodular
  do
    echo "#print axioms TwoLayer.$name"
  done
) | lean "$toolchain" -j1 --stdin
```

## Sources and credit

Clear1nsight directed this work using OpenAI Codex. The argument, Lean
proof and finite check build on Zhang's recurrence and Cinna Davis's
[original repository investigation](https://github.com/1337isnot1337/solved-conjectures/issues/190#issuecomment-7059154719).
The contributor ran Lean 4.35.0 with warnings as errors, replayed the module
with `leanchecker` and checked the theorem dependencies. Only `propext`,
`Classical.choice` and `Quot.sound` occurred. Independent review is pending.

On 26 December 2026 a search for the paper identifier, title,
“gamma-difference Sturm”, coefficientwise monotonicity and supermodularity
found the [original paper](https://arxiv.org/abs/2610.33037) and the
[external counterexamples](README.md). The latter address different
clauses. The search covered both repository branches, GitHub code, issues
and pull requests, arXiv, DataCite, Semantic Scholar and OpenAlex.
This bounded search found no earlier proof of these support or
supermodularity assertions in full generality.

The shared Lean package and pinned Mathlib at `56a00585` had no matching
two-layer recurrence. GitHub searches for `2610.33037` and
`Layered-Permutation Intervals` included RealRooted, Formal Conjectures,
Open Math Agents, Principia Math, Formalpedia, TauCeti, PaperLib,
CSLib Frontier and OpenAI's math collection. Conjecture Desk's
[Lean certificate](https://github.com/jmadeiros/conjecture-desk/blob/c17da0f3eed4cd8f15eeb0c96c295840925b6f50/zhang-2.14-counterexample/lean/README.md)
checks particular polynomials. The all-size proof uses only Lean's
standard library.

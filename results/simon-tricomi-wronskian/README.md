# Simon's Tricomi determinant conjecture

[Proof](PROOF.md) · [Source comparison and checks](audit.md) · [Exact regression](check_identity.py) · [Issue 103](https://github.com/1337isnot1337/solved-conjectures/issues/103)

Thomas Simon [asks in Section 4.1](https://arxiv.org/pdf/1207.6464#page=18)
whether the weighted determinant
```math
 D^n_{b,d}(z)=\det_{0\le i,j\le n}
 \left[(d-n+j)_i\Psi(b,b+1-d+n-i-j,z)\right]
```
is strictly decreasing above his parameter staircase. Here $\Psi$ is
Tricomi's function and $`(x)_i`$ is the rising factorial.

**Answer.** Yes. For every integer $`n\ge1`$, positive $b,d$ with
$`\lfloor b\rfloor+\lfloor d\rfloor\ge n-1`$ and every $`z>0`$,
the determinant is positive and its derivative is strictly negative.

The difficulty arises when $`d\le n`$. A moment integral that proves
monotonicity for $`d>n`$ diverges at zero. We start in the convergent
range and differentiate the ratio to a principal minor. Orthogonality
factors the derivative after multiplication by $`z^b`$. A determinant
identity survives continuation in $d$ and implies that
```math
 z^b\,D^n_{b,d}(z)/D^{n-1}_{b,d+1}(z)
```
is decreasing for $`d\lt n`$ and constant for $`d=n`$. Its limit at
infinity is $`n!`$. This gives both positivity and the stronger bound
$`(D^n_{b,d})'/D^n_{b,d}\lt-b/z`$ for $`d\le n`$.

The result settles the strict-decrease assertion at all orders.
It leaves higher derivative signs outside the classical moment range
untouched. The name is descriptive. Simon presents this as an
unnumbered conjectural statement.

**Verification.** Complete proposed written proof, self-checked with
supplementary exact algebra tests. No independent mathematical
review or external refereeing.

**Lean status:** full.
[`SimonTricomiWronskian.lean`](../../lean/Conjectures/SimonTricomiWronskian.lean)
proves the theorem for every order with only the standard axioms and no
assumed hypotheses. See the [formalization scope](FORMALIZATION.md).

# Extending the walk at opposite ends

[Tracking issue #2446](https://github.com/1337isnot1337/solved-conjectures/issues/2446)
· [Question and first reduction](README.md) · 14 December 2026

**Partial theorem.** For bounded-degree transitive expanders, cutoff is
equivalent to a weighted commutator estimate at the early mixing times.
Exact commutation there gives a mixing window of order at most
$`\sqrt{\log N}`$. A geometric sufficient condition allows an automorphism
sending one endpoint to the other to miss the return endpoint by
$`o(\log N)`$ on average. No such hypothesis is known here for the
full problem.

## A finite estimate

Use the notation of the [first note](README.md). For $`t\gt0`$ let
$`F_t(x,y)=-\log K_t(x,y)`$ **entry by entry**. All matrix products below
are ordinary products. For a stationary walk set
```math
 Z_t=F_t(X_0,X_t),\qquad M(t)=\mathbb E|Z_t-\mathbb E Z_t|,
 \qquad B(h)=(2+\mathbb E Z_h^2)^{1/2}.
```
Given an integer $`m\ge2`$, set $`h=t/m`$ and write
```math
 C(t,h)=\frac{1}{N}\sum_{x,y} K_{t-h}(x,y)
 \left|(K_hF_t-F_tK_h)(x,y)\right|.
```
Then
```math
 \frac12 C(t,h)\le M(t)
 \le 2\sqrt m\,B(h)+m C(t,h).
 \tag{1}
```
The variance version replaces $`M`$ by standard deviation and $`C`$
by the weighted root mean square in the same formula. These statements
only need a finite irreducible reversible transitive continuous-time
chain.

**Proof.** Write $`Y_i=X_{ih}`$ and $`U_i=F_t(Y_i,Y_{i+m})`$.
The variables $`U_0,U_m`$ are independent with law $`Z_t`$. Indeed,
the conditional law of the latter given the path through $`Y_m`$
is fixed by transitivity. In comparing $`U_i`$ and $`U_{i+1}`$,
keep the common segment from $`Y_{i+1}`$ to $`Y_{i+m}`$. The two
conditional expectations given this segment are, respectively,
```math
 A_i=(K_h F_t)(Y_{i+1},Y_{i+m}),\qquad
 D_i=(F_t K_h)(Y_{i+1},Y_{i+m}).
```
Reversibility is used on the left. Thus
$`C(t,h)=\mathbb E|A_i-D_i|\le2M(t)`$ by conditional Jensen.

Set $`V_i=F_{t-h}(Y_{i+1},Y_{i+m})`$. We have
```math
 U_i-V_i\le F_h(Y_i,Y_{i+1}),\qquad
 \mathbb E\exp(V_i-U_i)=1 .
```
The first inequality retains one summand in the transition kernel.
For the second, in the joint law of $`Y_i,Y_{i+1},Y_{i+m}`$
the ratio $`K_t(Y_i,Y_{i+m})/K_{t-h}(Y_{i+1},Y_{i+m})`$ cancels
the last transition, and summing gives one. The negative part of
$`U_i-V_i`$ therefore has second moment at most
$`\int_0^\infty 2r e^{-r}\,dr=2`$. Since $`V_i`$ is known on the
common segment, orthogonal projection gives
$`\mathbb E(U_i-A_i)^2\le\mathbb E(U_i-V_i)^2\le B(h)^2`$.
The same estimate holds for $`U_{i+1}-D_i`$ by reversal.

Now sum
```math
 U_i-U_{i+1}=(U_i-A_i)+(A_i-D_i)-(U_{i+1}-D_i)
```
over $`0\le i\lt m`$. The first terms are pairwise orthogonal since
each is centered given the entire future from $`Y_{i+1}`$ onward.
The last terms are pairwise orthogonal since each is centered given
the past through $`Y_{i+m}`$. The two sums each have second norm at
most $`\sqrt m B(h)`$. The middle terms cost at most $`m C(t,h)`$
in first norm by the triangle inequality. Using
$`M(t)\le\mathbb E|U_0-U_m|`$ proves (1). The same argument in
second norm proves the stated variant.

## Window bound and equivalence

For $`0\lt\epsilon\lt1/2`$, take $`t=t(1-\epsilon)`$ and assume
$`N\gt1/\epsilon`$. Then
```math
 \gamma\,[t(\epsilon)-t]
 \le \frac12\log(2/\epsilon)+\log(1/\epsilon)
       +\frac{2M(t)}{\epsilon}.
 \tag{2}
```
In fact $`W=\log N-Z_t`$ satisfies
$`\mathbb E\min(1,e^{-W})=\epsilon`$ by the overlap formula for
total variation. Hence $`\Pr(W\le a)\ge\epsilon/2`$ for
$`a=\log(2/\epsilon)`$, so
$`\mathbb EW\le a+2M(t)/\epsilon`$. By Markov's inequality the
mass above $`W=a+4M(t)/\epsilon`$ is at most $`\epsilon/2`$.
These statements apply at any fixed start by transitivity.
The remaining submeasure has density at most
$`\exp(a+4M(t)/\epsilon)`$ relative to uniform. After an additional
$`s`$ units of time its distance to its mass times uniform is at most
$`\exp(a/2+2M(t)/\epsilon-\gamma s)/2`$ by spectral contraction.
Taking the right side of (2) for $`\gamma s`$ suffices.

Now assume the hypotheses of Peres's question. Write $`L=\log N`$
and let $`D`$ bound the degrees. We have $`t=\Theta_\epsilon(L)`$
by the Poisson jump count and ball growth for the lower bound, and
spectral contraction from a point for the upper bound. Also
$`B(h)=O_D(1+h)`$. Indeed, given a start, a sphere of radius $`j`$
contains at most $`D^j`$ points. Thus for $`R`$ the endpoint distance
and $`u\ge0`$,
```math
 \Pr(Z_h\gt R\log(2D)+\log2+u)
 \le\sum_{j\ge0}D^j (2D)^{-j}e^{-u}/2=e^{-u}.
```
Use that $`R`$ is bounded by a Poisson variable of mean $`h`$.

**Criterion.** Cutoff holds if and only if for each fixed $`\epsilon`$
as above there are integers $`m=m_N\to\infty`$ with $`h=t/m\ge1`$
and $`C(t,h)=o(h)`$.

Indeed, (1) and (2) prove sufficiency, since
$`\sqrt m B(h)=O_D(t/\sqrt m)`$. For necessity, cutoff implies
$`M(t)=o(L)`$. To see this, for fixed $`0\lt\delta\lt\epsilon`$
let $`r=t(\delta)-t=o(L)`$ by the ratio property and monotonicity.
At $`t+r`$ the entropy deficit from uniform is at most
$`\log 2+\delta L`$ by coupling to uniform with mismatch probability at
most $`\delta`$ and recording the mismatch bit. The entropy gain from
$`t`$ to $`t+r`$ is at most $`\mathbb E Z_r=O_D(1+r)`$ by the chain
rule (zero gain if $`r=0`$). Letting $`\delta\downarrow0`$ gives
$`\mathbb EW=o(L)`$. As $`\mathbb E e^{-W}=1`$ and
$`\mathbb EW\ge0`$, we have $`M(t)\le2\mathbb EW+2`$.
Choose $`m`$ diverging slowly enough that
$`m(1+M(t))=o(t)`$. Then $`C(t,h)\le2M(t)=o(h)`$.
In particular, failure of a fixed mixing-time ratio requires
$`C(t,h)`$ bounded below by a positive multiple of $`h`$ along
a subsequence for **every** choice $`1\le h=t/m=o(t)`$, by (1)–(2).

## Two sufficient symmetries

If $`P`$ commutes with $`F_t`$ at the specified early times, take
$`m=\lfloor t\rfloor`$. Then $`C(t,h)=0`$ and (1)–(2) give a window
$`O_\epsilon(\sqrt{\log N})`$ with constants also depending on the
degree and gap bounds. This commutation holds if the algebra of
matrices invariant under simultaneous automorphisms is commutative.
It also follows directly when for every pair some automorphism
interchanges its vertices, because then the invariant product
$`PF_t`$ is symmetric. The matrix $`K_t`$ always commutes with $`P`$,
but applying a logarithm to each entry need not preserve commutation.

For an approximate version define
```math
 R_*=\max_{x,y}\ \min_{g:\,g(x)=y}
       \mathop{\mathrm{dist}}(g(y),x)
```
where $`g`$ ranges over graph automorphisms. If $`R_*=o(L)`$, then
the window is $`O_\epsilon(L^{2/3}(1+R_*)^{1/3})`$, so cutoff holds.

Here are the details. At the times $`t=\Theta_\epsilon(L)`$ under
consideration, $`F_t`$ is uniformly Lipschitz in either endpoint.
The diameter is $`O(L)`$, since for $`s=\gamma^{-1}\log(2N)`$
the Euclidean operator norm of the centered heat kernel is at most
$`1/(2N)`$, so all entries are at least $`1/(2N)`$ and the Poisson
tail beyond a sufficiently large multiple of $`L`$ is smaller than
this. Following any shortest path of length $`j=O(t)`$ gives
$`K_t(x,z)\ge e^{-t}(t/D)^j/j!\ge e^{-O(t)}`$.
For $`J`$ the Poisson jump count from $`x`$, Jensen gives
$`\mathbb E_x[J\mid X_t=z]\le t(e-1)-\log K_t(x,z)=O(t)`$.
For an adjacent $`x'`$ prepend the step to $`x`$ to obtain
```math
 K_t(x',z)\ge K_t(x,z)\frac{t}{D}
 \mathbb E_x[(J+1)^{-1}\mid X_t=z].
```
Jensen bounds the ratio below by a positive constant. Interchanging
the neighbors and using symmetry proves the Lipschitz claim, also
used in the [varentropy approach](https://arxiv.org/abs/2307.10066).

If $`g(x)=y`$, applying $`g`$ to a walk started at $`x`$ writes
$`(K_h F_t)(x,y)`$ as $`\mathbb E_y F_t(X_h,g(y))`$.
By symmetry $`(F_t K_h)(x,y)=\mathbb E_y F_t(X_h,x)`$.
Thus $`C(t,h)=O(R_*)`$, and one can also use the mean of the
pairwise minima against $`K_{t-h}(x,y)/N`$. Taking
$`m=\lfloor(t/(1+R_*))^{2/3}\rfloor`$ proves the asserted bound.
For the mean version it suffices to have a uniform $`o(L)`$ bound
on that mean over $`1\le h\le t/2`$ and choose $`m`$ with that bound
in place of $`R_*`$.

The unresolved step is to control the signed difference of the two
conditional expectations **before** taking absolute values, for
general transitive expanders. No existence assertion about expander
families with the extra symmetries is needed for these implications.
The finite martingale estimate and the conditional implications are
written arguments without independent review or Lean verification.

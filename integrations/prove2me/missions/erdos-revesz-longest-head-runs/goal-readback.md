# Statement of `Prove2MeErdosReveszLongestHeadRuns.longest_head_run_ties`

For every function k from the natural numbers (including zero) to the natural numbers, assume that for every natural n, if n > 0 then k(n) > 0. There is no restriction on k(0) and no monotonicity assumption.

Take the countable product of uniform volume measures on [0, 1], indexed by the natural numbers. A draw ω has a head at date t ≥ 1 exactly when ω(t − 1) < 1/2. Otherwise it has a tail, including at equality.

For each positive date t let S(ω,t) be t minus the last tail date among dates 1 through t, using zero for the last tail date if all those tosses are heads. For each positive n let

```math
L(\omega,n)=\max_{1\le t\le n} S(\omega,t),\qquad
M(\omega,n)=\#\{t\in\mathbb N:1\le t\le n,\ L(\omega,n)>0,\ S(\omega,t)=L(\omega,n)\}.
```

Thus M is the number of endpoints of tied longest positive head runs in the first n tosses, counting an endpoint at n as well. It is zero if the prefix contains no heads.

For each positive n put r = k(n) and define

```math
p_k(n)=\max\bigl(\{0\}\cup\{m\in\mathbb N:1\le m\lt n,\ k(m)\le k(n)\}\bigr),
\qquad w_k(n)=\min\left(1,\frac{r(n-p_k(n))}{n}\right).
```

With φ(y) = y − 1 − log(y) and log the natural logarithm, put

```math
P(n,r)=\inf_{h\in\mathbb N,\ h\ge 1}
\varphi\!\left(\frac{n}{2^{h+1}r}\right),\qquad
a_k(n)=\frac{w_k(n)(1/2)^r}{\sqrt r}\exp\!\bigl(-rP(n,r)\bigr).
```

The statement concerns the set of draws

```math
E_k=\{\omega:\ \forall N\in\mathbb N,\ \exists n\in\mathbb N,\quad
N\lt n\ \land\ k(n)\le M(\omega,n)\}.
```

For each such k, the product measure of Eₖ is **zero** if the real family j ↦ aₖ(j + 1), indexed by all natural j starting at zero, is summable. It is **one** otherwise. The summability condition asks for a real sum of that family, so the series starts at date 1. In the event, n may depend on the draw and on N. The same fixed k is used throughout.

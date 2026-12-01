# Continuation from an interval of small relative surplus

Let $D(n)=R(n)-n$ in the zero-pair convention of [Erdős #954](https://www.erdosproblems.com/954). The following implication is unconditional. For any sequence $X_j\to\infty$, if for one fixed $b>0$

```math
 \max_{0\le n\le bX_j}D(n)=o(X_j),
```

then for **every** fixed $B>0$ the same bound holds up to $BX_j$. Along those scales the rescaled positive-term counts converge, uniformly on bounded intervals of $t\ge0$, to $\sqrt{8t/\pi}$. This propagation statement does not show that the hypothesis holds on all scales, or give the fourth-root error rate.

## The continuum problem

Put $\mu_j=X_j^{-1/2}\sum_{i\ge1}\delta_{a_i/X_j}$. The [window and counting bounds](PROOF.md) give local boundedness of these measures. Every subsequence has a further vaguely convergent subsequence with a locally finite, atomless limit $\mu$ on the nonnegative axis. At zero, Theorem A bounds the limiting mass of $[0,h]$ by a constant times $\sqrt h$. At each positive point use Lemma 3 on a sufficiently small neighborhood whose right endpoint is at most twice its left endpoint, starting and ending at the first and last selected terms there.

Define

```math
 \Phi(x)=\tfrac12(\mu*\mu)([0,x]).
```

Then $R(\lfloor X_jx\rfloor)/X_j\to\Phi(x)$ locally uniformly along the convergent subsequence. Indeed the product measures converge on compacts against continuous tests, by approximation by sums of separated tests. A triangle boundary $u+v=x$ has zero product mass by atomlessness and Fubini. The zero-pairs and diagonal correction in the unordered count are $O(\sqrt{X_j})$ on each compact interval before dividing by $X_j$. Continuity of the limit upgrades pointwise convergence of these monotone cumulative counts to uniform convergence. The discrete lower bound and the resets at all selected terms give

```math
 \Phi(x)\ge x\quad(x\ge0),\qquad \Phi(x)=x\quad(x\in\mathop{\mathrm{supp}}\mu).
```

For the second assertion every neighborhood of a support point has positive limiting mass, hence contains selected points for all sufficiently large indices of the subsequence. These continuum conditions underlie an earlier [reduction for the weak question](https://github.com/lefttosolve2/open-math-agents/pull/152330).

## Rigidity from an initial interval

Let $`\sigma(dt)=c\,t^{-1/2}dt`$ on $t>0$, where $c=\sqrt{2/\pi}$. The beta integral gives $`\sigma*\sigma=2\,dt`$. Suppose that $\Phi(x)=x$ throughout $[0,b]$. Then $\mu=\sigma$ on $[0,b]$. Indeed $`(\mu-\sigma)*(\mu+\sigma)`$ vanishes on $[0,b)$. The second factor has zero as its left support endpoint. The Titchmarsh convolution theorem gives that the first factor vanishes on $[0,b)$, and neither measure charges $b$. For the integrable-function version of the theorem, take the two cumulative functions and cut them off past $2b$. Their convolution still vanishes on $[0,b)$ because taking the two primitives integrates the original convolution twice. The second cumulative function is positive on $(0,b)$. [Titchmarsh theorem, Theorem 1.1](https://arxiv.org/abs/2011.05420)

We show next that agreement on $[0,b]$ implies agreement on $[0,2b]$. Write $P$ for the cumulative unordered convolution of the restriction of $\sigma$ to $[0,b]$ with itself, including the factor $1/2$. Let $\nu$ be the restriction of $\mu$ to $(b,2b]$. For $b\le x\le2b$, two terms larger than $b$ cannot contribute, so

```math
 \Phi(x)=P(x)+2c\int_{(b,x]}\sqrt{x-v}\,d\nu(v).
```

The fixed prefix has a strictly concave pair-count function on $[b,2b]$. In fact for $b<x<2b$,

```math
 P'(x)=\frac{c^2}{2}\int_{1-b/x}^{b/x}\frac{ds}{\sqrt{s(1-s)}}.
```

This decreases strictly from $P'(b+)=1$ to zero because the interval contracts at both ends.

Suppose there is an open support gap to the right of $b$ within $[b,2b]$. Its left endpoint $a$ is a contact point, including the possibility $a=b$. If $a=b$, the formula in the gap is just $P(x)$, and strict concavity gives $P(x)<x$. If $a>b$, approach $a$ from the left. The inequality $\Phi(a)-\Phi(a-h)\le h$ follows from contact. In the integral for this difference all increments of $(x-v)_+^{1/2}$ are nonnegative. For $v<a$ their backwards difference quotients tend to $1/(2\sqrt{a-v})$. Fatou’s lemma yields

```math
 P'(a)+c\int_{(b,a)}(a-v)^{-1/2}\,d\nu(v)\le1.
```

There is no atom at $a$. For $x>a$ inside the gap there is no new mass. Apply the strict tangent bound to $P$ and the ordinary tangent bound to $\sqrt{x-v}$ at $x=a$ for each $v<a$. The last display implies $\Phi(x)-\Phi(a)<x-a$, contradicting $\Phi(x)\ge x$. Thus there is no gap on this interval. Closedness of the support and contact give $\Phi(x)=x$ throughout $[0,2b]$. Local convolution uniqueness now gives $\mu=\sigma$ there too. Iteration proves agreement on the whole half-line.

The hypothesis on $D$ forces $\Phi(x)=x$ on $[0,b]$ for every subsequential limit. The rigidity just proved identifies all limits with $\sigma$. The locally uniform convergence of both counts yields the stated conclusion. In particular, a noncanonical continuum profile would have positive surplus on open intervals arbitrarily close to zero. The argument leaves open whether such a profile arises, and whether sublinear surplus can still have peaks above the fourth-root scale.

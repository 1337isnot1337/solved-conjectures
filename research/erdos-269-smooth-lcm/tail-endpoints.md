# The endpoint exponent detects the reciprocal-logarithm rank

Use the notation of the [tail distribution theorem](repeated-tail-law.md). Write $V$ for the smallest real vector subspace defined over the rationals that contains $\alpha$. Its dimension $r$ equals the rational rank of the numbers $1/\log p_j$. The limiting distribution $\nu$ of the normalized tails has power-law mass at each endpoint. With $a=cG(0)/B$ and $b=cG(0)$, there are positive constants $K_-,K_+$ such that

```math
\nu([a,a+x])\sim K_-x^r,\qquad \nu([b-x,b])\sim K_+x^r
\qquad(x\downarrow0).
```

This applies directly to the series with multiplicities. In particular the exponent is at least two, with no higher-rank independence hypothesis.

## Directional expansions on the cube

Set $w_j=(p_j-1)b_j\sum_{k\ge1} L(kb_j)^{-1}$ and let $u$ approach zero in the closed positive orthant. Define two functions there by

```math
D_+(u)=\sum_jw_j u_j,\qquad
D_-(u)=\frac1B\left(\sum_j w_j u_j+
\int_0^\infty\left(\prod_{j:b_ju_j>s}p_j-1\right)ds\right).
```

Both are continuous and positively homogeneous, and both bound the norm of $u$ above and below up to positive factors. Then

```math
G(0)-G(u)=D_+(u)+o(\lVert u\rVert),\qquad
G(\mathbf1-u)-G(\mathbf1)=D_-(u)+o(\lVert u\rVert).
```

Indeed the positive jump times $kb_j$ of the unperturbed clocks are pairwise distinct by unique factorization. Advancing clock $j$ by $b_ju_j$ shifts its jumps to the left. At the unperturbed time $kb_j$ the integrand drops by $(p_j-1)/L(kb_j)$. On any fixed finite interval with endpoints away from positive jump times, sufficiently small displacements make the pieces swept out by different jumps disjoint. Their lost integrals are exactly displacement times jump height.

Delaying the positive jumps gives the same first-order sum, now divided by $B$ when expanding about $\mathbf1$. The additional contribution from the simultaneous initial clocks is exactly the displayed integral divided by $B$. Indeed before the first positive jump, each clock with $b_j u_j>s$ contributes $1$ in place of $1/p_j$. To justify both infinite sums uniformly, beyond a cutoff $H$ each changed segment lies within $O_P(\lVert u\rVert)$ of an unperturbed jump. There are $O_P(1)$ jumps per unit interval, and throughout that interval all integrands are $O_P(e^{-ds})$. Their total contribution is $O_P(e^{-dH}\lVert u\rVert)$, including segments meeting the cutoff. First send $u$ to zero and then $H$ to infinity. As a check, moving from the origin in direction $\alpha$ before the first wrap gives $G(t\alpha)=G(0)-t$, hence $\sum_j w_j/b_j=1$.

## Haar volumes at the endpoints

The expansions and coordinatewise monotonicity imply that the two cube corners are the unique maximizer and minimizer. For example any positive coordinate makes $G$ at most $G(\delta e_j)$ for some small $\delta>0$, strictly below $G(0)$. The identical argument applies from the other corner. Compactness therefore confines sufficiently small endpoint neighborhoods in value to the respective corner neighborhoods in phase.

The phase subtorus is $V/(V\cap\mathbb Z^d)$. Near either corner its representatives lying inside the cube identify, after reflection at the lower endpoint in value, with the cone $C=V\cap[0,\infty)^d$. Indeed the lift of the subtorus is the union of $V$ and its integer translates, and rationality of $V$ makes distinct parallel lifts locally separated. Coordinate faces have Haar measure zero. Haar probability on the lift is Euclidean $r$-volume divided by the covolume $v$ of $V\cap\mathbb Z^d$ in $V$.

It follows by squeezing between dilates using the uniform little-oh expansions that

```math
K_\pm=\frac{\mathrm{vol}_r(C\cap(cD_\pm)^{-1}([0,1]))}{v}.
```

The sections are bounded and have positive $r$-volume because $\alpha$ lies in the relative interior of $C$. Thus the limiting law encodes the rational rank in both endpoint exponents. The original irrationality question still concerns the unnormalized grid and remains open.

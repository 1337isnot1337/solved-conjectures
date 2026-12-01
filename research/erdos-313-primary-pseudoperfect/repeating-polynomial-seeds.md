# A repeating polynomial construction must use a constant gap

Let $R,T,Q,S$ be rational polynomials with $R$ and $T$ nonconstant. Suppose $R$ is positive for sufficiently large positive arguments and has no repeated root. Suppose $Q,S$ are greater than $R$ for all sufficiently large positive inputs and satisfy

```math
 (Q-R)(S-R)=R^2+1,\qquad R(T)=RQS.
```

These are the exact identities for a two-prime extension that returns to the same seed family. They follow already from equality at infinitely many distinct integer parameters. Squarefreeness of the polynomial is necessary if $R$ is to have positive squarefree integer values at infinitely many integers: a repeated nonconstant factor would give an integer polynomial $H$ of positive degree and a fixed integer $c>0$ with $H(t)^2\mid cR(t)$ on these inputs. The squarefree values would then bound $|H(t)|$ in terms of $c$.

**Theorem.** One of the gaps $Q-R,S-R$ is constant, for *every* degree of $R$. No irreducibility assumption on $Q$ or $S$ is required. With the constant gap called $d$, the parameter update has degree four. If $R$ has even degree, there is a rational polynomial $U$ such that $R=U(U+1)/d$. If $R$ has odd degree, all but one of the roots of $4dR+1$ have even multiplicity and the single remaining root is rational.

## The real fixed points exclude a balanced split

Write $D=Q-R$ and $E=S-R$. Since $DE=R^2+1$ has no real zeros and both gaps are eventually positive, $D$ and $E$ are positive on the entire real line. Consequently, for every real $t$,

```math
 2R+D+E\ge 2R+2\sqrt{R^2+1}>0.
```

The two identities imply

```math
 R(T)-R=R^2(2R+D+E).
```

The real zeros of this difference are exactly the real zeros of $R$, each of order two. Every real fixed point $z$ of $T$ is such a zero. At a fixed point, the order of $R(T)-R$ equals the order of $T-t$: the divided difference of $R$ at $T(t),t$ takes the nonzero value $R'(z)$. Thus every real zero of $T-t$ has even multiplicity.

Now put $r=\deg R$ and $b=\max(\deg D,\deg E)$. Since $\deg D+\deg E=2r$, one has $r\le b\le2r$. Leading coefficients are positive, so $\deg(RQS)=2r+b$, giving $\deg T=2+b/r$. There are only two possibilities, three and four. A cubic $T-t$ has a real root of odd multiplicity. This excludes degree three, forces $b=2r$, and leaves the other gap constant.

In particular the obstruction applies to polynomial seed families of unboundedly high degree, including families with reducible seeds and prime candidates that have real zeros. It also applies to rational-function formulas when all four functions take integer values on an unbounded set of integer parameters. Indeed the polynomial part of each rational function takes values in a fixed lattice $c^{-1}\mathbb Z$, and the proper fraction tends to zero. At such integer inputs the proper fraction must eventually vanish, making the original function polynomial.

## Shape of the remaining seeds

Let $V=R(R+d)$. The other gap is $(R^2+1)/d$. Substitution gives

```math
 dR(T)=V(V+1),\qquad (4dR+1)\circ T=(2V+1)^2 .
```

A nonconstant polynomial $H$ for which $H(T)$ is a square cannot have two distinct roots of odd multiplicity. Otherwise for two such roots $u,v$ the relatively prime polynomials $T-u,T-v$ would each be squares up to constants over the algebraic closure. Their nonzero constant difference would then factor as a difference of squares, impossible for two nonconstant polynomial squares. Apply this with $H=4dR+1$. If its degree is odd, the unique odd-multiplicity root is fixed by all conjugations over $\mathbb Q$. If its degree is even, all root multiplicities are even, so $H=cW^2$ over the rationals with $W$ monic. Since $cW(T)^2=(2V+1)^2$, $c$ is a rational square. Write $4dR+1=(2U+1)^2$ as claimed.

An even-degree candidate must further satisfy $U(T)=V$ or $U(T)=-1-V$. For degree two, $U$ is affine, and this gives exactly the previously classified updates. For every degree, any successful integer specialization makes $d$ a positive integer. With $d=1$ the construction is two standard Sylvester steps. For $d>1$ possible indefinitely integral seeds for an even starting product already form a set of measure zero at each prime dividing $d$. The theorem leaves individual exceptional seeds, updates depending on the step, higher-width extensions and non-nested solutions unresolved. [Quadratic classification and integral progressions](repeating-quadratic-seeds.md) · [Two-prime identity, Sondow–MacMillan](https://arxiv.org/abs/1812.06566) · [Full Erdős problem](README.md)

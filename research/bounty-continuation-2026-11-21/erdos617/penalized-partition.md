# A partition lemma with costs on pairs

Cinna Davis and OpenAI GPT-6.3 Astra, 12 December 2026. Supporting argument for [Erdős 617](cutoff.md). Written proof. No independent review or Lean verification.

## Statement

Fix an integer $r\ge1000$, put $\rho=1/r$ and measure a vertex set by $u(U)=\rho|U|$. In a finite simple graph on $Y$ let $W(U)$ count unordered nonedges of $U$ divided by $r^2$. Assign arbitrary nonnegative symmetric costs $\omega_{xy}$ to distinct pairs, putting $\omega_{xx}=0$. Write

```math
 \omega(U)=\sum_{\{x,y\}\subset U}\omega_{xy},\qquad
 \Omega(U)=\rho^2\omega(U),\qquad
 D_U(x)=\rho |N[x]\cap U|,\qquad
 \Phi(U)=2u(U)-\rho\sum_{x\in U}D_U(x).
```

Here $N[x]$ is the closed neighborhood. Let $k\ge1$ be an integer. Suppose

```math
 |I|-\omega(I)\le k\quad\text{for every independent set }I,\qquad
 u(Y)\le k+0.024,\qquad
 \Phi(Y)-12\Omega(Y)\ge k-\delta
```

with $0\le\delta\le0.028$. Then there is a partition of $Y$ into $k$ nonempty sets $H_j$ with

```math
 \sum_j\left((u(H_j)-1)^2+2W(H_j)\right)\le\delta.
```

The partition conclusion applies even when some independent sets contain more than $k$ points. The pair costs model the interference between changes of representatives in the application.

## A random independent set

In any induced graph on $U$ one can draw an independent set $J$ satisfying

```math
 \mathbb E|J|\ge\Phi(U),\qquad
 \Pr(x\in J)\le2\rho,\qquad
 \Pr(x,y\in J)\le4\rho^2\quad(x\ne y).
```

This is the random priority argument in [jacklarmer, Section 2](https://github.com/jacklarmer/erdos-617/blob/7e4ea144cb951fffea8f8f923d44999d8ae58ebc/cutoff8.md). Start an independent exponential clock of rate $\rho$ at every vertex. For $D=D_U(x)\lt2$, put $b_x=1/(2-D)$. Select $x$ if its clock is the first in its closed neighborhood and beats an independent private clock of rate $b_x-D=(1-D)^2/(2-D)$. Omit the private clock at rate zero. Points with $D\ge2$ keep their clocks but cannot be selected.

The individual probability is $\rho\max(2-D,0)$. Two adjacent points cannot both win. For eligible nonadjacent $x,y$ let $h$ be the total rate of the shared clocks. The first clock in the combined races must be $x$ or $y$ for both to win. Conditioning on which rings first and using memorylessness gives the joint probability

```math
 \rho^2\frac{1/b_x+1/b_y}{b_x+b_y-h}
 \le\rho^2\frac{(2-t)^2}{1-t(2-t)/2}\le4\rho^2 ,
 \qquad t=\min(D_U(x),D_U(y)).
```

Indeed $h\le t$ and $b_x,b_y\ge1/(2-t)$. The last comparison reduces to $t^2\ge0$.

## Choosing the parts

Maintain an independent set $L$ of centers and a remaining set $U$ disjoint from $N[L]$, initially empty centers and $U=Y$. For $x\in U$ define

```math
 h_x=\sum_{y\in L}\omega_{xy},\qquad
 w_x=\rho\sum_{y\in U}\omega_{xy},\qquad
 H=\rho\sum_{x\in U}h_x .
```

Use the potential

```math
 P_{A,B}(U,L)=\Phi(U)-A\Omega(U)-BH-\omega(L).
```

By applying the hypothesis to $L\cup J$ and taking expectations with the preceding probabilities,

```math
 P_{12,4.5}(U,L)\le P_{4,2}(U,L)\le k-|L|.
```

Write $P=P_{12,4.5}$. We keep $P\ge k-|L|-\delta$. We will count the increase of $P+|L|$ at each step. The sum of those increases cannot exceed $\delta$.

If $2w_x+h_x\ge0.93$ for some point, discard it from $U$, retaining it for the end. The increase of $P$ is

```math
 \rho\left(2D_U(x)-2-\rho+12w_x+4.5h_x\right)\ge 2.18\rho.
```

Otherwise, for nonempty $U$ and $|L|\lt k$, choose $v$ minimizing $D_U(x)+3w_x+2.25h_x$. Take $S=N[v]\cap U$ as the next part and set $s=u(S)$, $U'=U\setminus S$, $`L'=L\cup\{v\}`$. For either $(A,B)=(4,2)$ or $(12,4.5)$ we have

```math
 \begin{aligned}
 P(U,L)-P_{A,B}(U',L')
 &\le 1-(1-s)^2-2W(S)\\[2pt]
 &\quad +(B-6s)w_v+(1-4.5s)h_v .
 \end{aligned}
```

To see this, the difference for $\Phi$ alone is $2s+s^2-2W(S)-2\rho\sum_{x\in S}D_U(x)$ by counting incident edges. The decrease of $\Omega$ is at least $\rho\sum_{x\in S}w_x/2$. The decrease of $H$ is $\rho\sum_{x\in S}h_x-\rho\sum_{y\in U'}\omega_{vy}$. The last sum including its factor is at most $w_v$ and receives coefficient $B$ in the new potential. The cost on centers increases by $h_v$. Any remaining terms from lowering coefficients are nonpositive. The minimizing property bounds the resulting negative sum by $-2s(s+3w_v+2.25h_v)$.

First take $B=2$. The left side is at least $1-\delta$ by the invariant and the upper bound on $P_{4,2}$. If $s\lt1/3$ we would have

```math
 \delta\ge(1-s)^2-0.93(1-3s)\ge0.07 .
```

For $s\ge1/3$ both extra coefficients are nonpositive, so $s\ge1-\sqrt\delta>0.83$. Now using $B=4.5$ shows that the increase of $P+|L|$ is at least

```math
 (1-s)^2+2W(S)+(6s-4.5)w_v+(4.5s-1)h_v .
```

All terms are nonnegative. The invariant therefore persists.

## Stopping and reinsertion

The set $U$ cannot become empty before there are $k$ centers, since then $P=-\omega(L)\le0$ would contradict the invariant. When there are $k$ centers, the sum of their $h_v$ at selection, namely $\omega(L)$, is at most $\delta/(4.5\cdot0.83-1)\lt0.011$. Every remaining $x$ satisfies $h_x\ge1-\omega(L)$ by applying the hypothesis to $`L\cup\{x\}`$. Thus all remaining points qualify for the discard step.

The sum of the stated partition costs of the parts formed so far plus $2.18\rho$ per discarded point is at most $\delta$. Insert discarded points one at a time into a currently smallest part. Its mass $s$ is at most $1+0.024/k$. The cost increases by at most $(4s-2)\rho+\rho^2\le2.18\rho$, since there are at most $s/\rho$ new missing pairs. This finishes the proof.

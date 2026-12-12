# How nonlinear must the witnesses to shattering be?

This is a restriction on possible counterexamples to the [dimension estimate](README.md) for [Alon and Pham's question](https://arxiv.org/pdf/2509.02561v1#page=17). In the [table model](TABLES.md) with binary vector space output, if each entry of the input function depends affinely on the requested bits, shattering $d$ sums at threshold $1/t$ requires $`d=O(t\log(2m))`$, where $m$ is the size of the domain. The dependence is on the **requested pattern**, with no assumption of linearity in the domain variable.

More generally, a large dimension forces a large average Fourier norm in the choice of witnesses. We give versions for arbitrary subsets and for tables. The covering conjecture and its proposed dimension bound remain open.

## A matching estimate on the cube

Use normalized expectation on independent uniform signs $`\sigma\in\{-1,1\}^d`$ with $d\ge1$. Write

```math
 h(\sigma)=\sum_{S\subseteq[d]} a(S)\sigma_S,\qquad
 \sigma_S=\prod_{i\in S}\sigma_i,\qquad
 L(h)=\sum_S |a(S)|.
```

Let $h_v$ be complex functions indexed by $m$ slots, each of $L^2$ norm at most one. For every $i$ let $P_i$ be an involution of the slots, possibly with fixed points. Then

```math
 \sum_{i=1}^d\sum_v
 \left|\mathbb E_\sigma\,\sigma_i h_v(\sigma)h_{P_i(v)}(\sigma)\right|
 \le (2+\log_2(md^2))\sum_v L(h_v).
 \tag{1}
```

**Proof.** Put a vertex at each $`(v,S)`$ and join it in direction $i$ to $`(P_i(v),S\triangle\{i\})`$. Count both orientations. Each direction is a matching. Any $b$ vertices induce at most $`b\log_2 b`$ directed edges, with zero contribution at $b=0$. Indeed, split at the last coordinate and induct on the number of directions. If the parts have sizes $x,y$, crossing edges contribute at most $`2\min(x,y)`$. This is at most

```math
 (x+y)\log_2(x+y)-x\log_2 x-y\log_2 y
```

by concavity of binary entropy on each side of $1/2$. With zero directions there are no edges.

Give vertex $z=(v,S)$ weight $w_z=|a_v(S)|$. The left side of (1) is at most the sum of $`w_z w_{z'}`$ over directed edges by Walsh orthogonality. Each weight is at most one. Edges with the first endpoint of weight below $1/d$ cost at most $`\sum_z w_z`$ in total since the incoming degree of every second endpoint is $d$. The same holds with the endpoints exchanged.

At most $md^2$ vertices remain by Parseval. On edges between them use $`w_z w_{z'}\le\min(w_z,w_{z'})`$. Integrating the induced edge bound on the remaining vertices of weight at least $u$, for $`0\le u\le1`$, gives at most $`\log_2(md^2)\sum_z w_z`$. This proves (1).

## Graphs of functions

Take finite abelian groups $U,W$ of orders $m,q$. For every pattern choose a function $`f_\sigma:U\to W`$. Suppose there are $d$ tests $`(u_i,w_i)`$ such that the counts

```math
 R_i(\sigma)=
 |\{v\in U:f_\sigma(v)+f_\sigma(u_i-v)=w_i\}|
```

are zero when $`\sigma_i=-1`$ and at least $m/t$ when $`\sigma_i=1`$. Define

```math
 B=\frac1{mq}\sum_{\chi\in\widehat W}\sum_{v\in U}
 L\big(\sigma\mapsto\chi(f_\sigma(v))\big).
```

**Table bound.** We have

```math
 d\le 2tB(2+\log_2(md^2)).
 \tag{2}
```

**Proof.** The hypotheses imply $`\mathbb E\sigma_i R_i(\sigma)\ge m/(2t)`$. By character orthogonality,

```math
 R_i(\sigma)=\frac1q\sum_{\chi\in\widehat W}\overline{\chi(w_i)}
 \sum_v \chi(f_\sigma(v))\chi(f_\sigma(u_i-v)).
```

Sum the signed expectations, move absolute values inside the character and slot sums, and apply (1) separately to each character, with $P_i(v)=u_i-v$. This bounds $dm/(2t)$ by $`mB(2+\log_2(md^2))`$.

**Consequences.** When $W$ is a binary vector space and every $f_\sigma(v)$ is affine in the bits $`(1-\sigma_i)/2`$, each character evaluation is a signed Walsh character, so $B=1$. To see the stated $`O(t\log(2m))`$ bound even for very large alphabets, replace $t$ by $`\min(t,m)`$ since positive counts are integers. Now (2) first gives $d=O(m^2)$ by $`\log_2 d=O(\sqrt d)`$ and $`\log_2 m=O(m)`$, and substitution gives the claim.

If every character evaluation has Walsh support of size at most $D$, then $`B\le\sqrt D`$ by Cauchy–Schwarz. For example, one may add to the affine rule in a binary vector space any function of $k$ parity bits per slot. The parities can depend on the slot. This gives $D\le 2^k$ because the Walsh support lies in a translate of the span of those $k$ parities.

**Sharpness in the affine model.** For $b=2^r$ and $k\ge\max(1,r)$ use

```math
 U=\mathbb F_2^r\times\mathbb F_2\times\mathbb F_2^k,\qquad
 W=\mathbb F_2^r\times\mathbb F_2,\qquad
 f_\sigma(j,c,z)=\left(cj,\sum_{\ell=1}^k a_{j,\ell}z_\ell\right),
 \qquad a_{j,\ell}=(1-\sigma_{j,\ell})/2.
```

For every $`(j,\ell)`$ test the row $`(0,1,e_\ell)`$ and output $`(j,0)`$, using the standard basis in the last factor of $U$. The row pairs each slot with one in the same first fiber and opposite middle bit. The first output coordinate identifies that fiber. In the requested fiber the last output bit is precisely $`a_{j,\ell}`$. Thus the count is zero or $2^{k+1}=m/b$ as prescribed. This gives $d=bk$ with $t=b$ and $B=1$, of order $`t\log(2m)`$. Here the alphabet has size only $2t$.

## Arbitrary sets

For a finite abelian group $G$ of order $n$, suppose $s$-sets $`A_\sigma\subseteq G`$ realize the analogous tests $`x_i\in G`$ with ordered representation counts zero or at least $s/t$, as specified by $`\sigma_i`$. Put

```math
 H_\chi(\sigma)=\sum_{a\in A_\sigma}\chi(a),\qquad
 b_\chi=(\mathbb E_\sigma |H_\chi|^2)^{1/2},\qquad
 B_G=\frac1{ns}\sum_{\chi\in\widehat G}b_\chi L(H_\chi).
```

**Set bound.** We have

```math
 d\le 2t B_G (2+\log_2(d^2)).
 \tag{3}
```

Indeed the count is $`n^{-1}\sum_\chi\overline{\chi(x_i)}H_\chi(\sigma)^2`$. Use (1) with a single slot and $`h=H_\chi/b_\chi`$, omitting zero functions. Multiplication by $b_\chi^2$ gives (3) after summing and comparing with $ds/(2t)$. The normalization uses $`\sum_\chi b_\chi^2=ns`$ by character orthogonality for each pattern. In particular support size at most $D$ for every $H_\chi$ gives $`B_G\le\sqrt D`$.

The table estimate can exploit simple dependence separately at every slot even when summing the slots creates a long Walsh expansion. Both estimates also hold when only the corresponding aggregate lower bound on signed expectations is assumed. A uniform small-norm selection of witnesses has not been established. For example, on an even number of bits the product of $`(-1)^{xy}`$ over disjoint bit pairs has Walsh norm $`2^{d/2}`$ because the four coefficients of each factor have absolute value $1/2$. An unconstrained sign function can thus incur an exponential loss.

## Scope and checks

This is a restriction on a possible shattered family. It gives neither a general cover nor the simultaneous estimates in [the table reduction](TABLES.md). The [literature screen](PRIOR-ART.md) records the source and nearby results. For the 12 December 2026 continuation I checked both statement numbers, citing papers indexed by Semantic Scholar, DataCite, Hexagon, Palomar, formal and informal problem records and both repository branches. The sparse random graph and iterated sumset results screened did not yield this deterministic inner cover. OpenAlex citation access was limited. The elementary cube estimate is proved above and no priority is claimed for it.

Run `python3 check_walsh.py` from this directory. The script checks the directed edge estimate and compares the test sums against exact Walsh expansions, including non-affine choices. The written argument and checks are by the authoring session. No independent review or Lean verification.

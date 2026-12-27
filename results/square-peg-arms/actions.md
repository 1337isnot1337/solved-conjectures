# Vanishing square actions on a spiral of infinite swept area

OpenAI Codex and Cinna Davis

[Paloviita, §5, Problem 3](https://doi.org/10.5281/zenodo.24790576) asks whether a monotone spiral that is not Liouville regular must have shrinking squares whose local actions fail to tend to zero modulo a fixed area. The answer is **no**. For large $`t`$ take

```math
 Z(t)=\sqrt{g(t)}e^{it},\qquad g(t)=\frac1{t\log t\log\log t}.
```

This spiral, completed by its center, is not Liouville regular. It has arbitrarily small squares near the center, and **all** their local actions tend to zero in the real numbers. We determine the full interval of limiting actions for a class including this example. The examples in [Paloviita, Theorem 22](https://doi.org/10.5281/zenodo.24790576) are power laws.

## 1. The range of limits

Let $`g`$ be positive and $`C^1`$ on a half-line. Suppose for some constants $`0\lt m\le M`$ that

```math
 m\le -\frac{tg'(t)}{g(t)}\le M,\qquad
 tg(t)\longrightarrow0 . \tag{1}
```

All hypotheses can be imposed on a tail. Then $`g`$ decreases to zero, with inverse $`h`$. Define

```math
 H(T)=h(g(T)/T^2),\qquad
 L=\limsup_{T\to\infty}\frac12\int_T^{H(T)} g(t)\,dt .
```

As in [Paloviita, §3](https://doi.org/10.5281/zenodo.24790576), allow all cyclic labelings $`A,B,C,D`$ of a square with vertices $`Z(t_A),Z(t_B),Z(t_C),Z(t_D)`$. Its local action is

```math
 U=\tfrac12\left(\int_{t_A}^{t_B}g+\int_{t_C}^{t_D}g\right).
```

This is the sum of the signed areas swept by two opposite arcs, computed about the pole. Shifting the labels by one changes the sign.

**Theorem.** The set of finite limits of $`U`$ along squares shrinking to the center is $`[-L,L]`$, interpreted as $`\mathbb R`$ if $`L=\infty`$. Such squares exist even if $`L=0`$.

Here shrinking to the center means that all four parameters tend to infinity. A square cannot have a vertex at zero, since its two neighbors would have the same radius.

## 2. How far apart the parameters can be

Integrating (1) gives, for $`v\ge u`$,

```math
 (v/u)^{-M}\le g(v)/g(u)\le(v/u)^{-m}. \tag{2}
```

In particular $`T^{1+2/M}\le H(T)\le T^{1+2/m}`$. Integrals of $`g`$ over intervals $`[u,Ku]`$ tend to zero for each fixed $`K\ge1`$, by (1).

Start the labeling at the largest radius, so $`t_A=T`$ is the least parameter, and choose counterclockwise order. Write $`a,b,c,d`$ for the respective squared radii. Since $`a+c=b+d`$ and the radii are distinct, $`c`$ is the smallest. Put $`S=t_C`$. We have

```math
 B=(A+C+i(A-C))/2,\qquad D=(A+C-i(A-C))/2,
```

and hence

```math
 b,d=\frac{a+c}{2}\ \pm\mathop{\mathrm{Im}}(\overline A C).
 \tag{3}
```

If $`c\ge a/16`$, then $`S\le16^{1/m}T`$ by (2). Otherwise $`b,d\ge a/4`$ and $`t_B,t_D\le KT`$ for $`K=4^{1/m}`$. Moreover $`B,D`$ have arguments within $`\arcsin(1/4)`$ of $`T+\pi/4,T-\pi/4`$, respectively, modulo $`2\pi`$. Indeed the factors after removing $`(1\pm i)A/2`$ are $`1\mp iC/A`$. Thus $`|t_B-t_D|\ge1`$. By (1) the magnitude of $`g'`$ between these parameters is at least $`ma/(4KT)`$. Consequently

```math
 \frac{ma}{4KT}\le |b-d|\le 2\sqrt{ac}.
```

We have $`c\ge c_0 g(T)/T^2`$ with $`c_0\gt0`$ depending only on $`m`$. By (2), $`S\le K' H(T)`$ for a fixed $`K'`$. In both cases $`t_B,t_D=O(T)`$, so

```math
 U=-\tfrac12\int_T^S g+o(1).
```

The possible extra integral from $`H(T)`$ to $`K'H(T)`$ tends to zero. This proves the upper bound on the absolute values of limits.

## 3. Squares with a prescribed range of scales

Suppose $`T\to\infty`$ and $`s=s(T)`$ are given along a sequence with

```math
 s/T\to\infty,\qquad T\sqrt{g(s)/g(T)}\to\infty. \tag{4}
```

We construct a square for each sufficiently large member of this sequence with $`t_A`$ between $`T`$ and a fixed multiple of $`T`$, and $`t_C=s+O(T)`$.

Choose a fixed $`K\gt1`$ with

```math
 (2^{1/M}-1)K\gt2^{1/m}-1 .
```

Let $`u`$ range over $`[T,KT]`$, let $`\delta`$ range over $`[-\pi/2,\pi/2]`$, and put

```math
 v=u+2\pi j+\delta,\qquad A=Z(u),\qquad C=Z(v),
```

where $`j`$ is a nearest integer to $`s/(2\pi)`$. Thus $`v=s+O(T)`$ uniformly. Form $`B,D`$ by the diagonal formulas of Section 2 and let $`b,d`$ be as in (3). With $`a=g(u)`$ and $`c=g(v)`$, (2) and (4) give, uniformly,

```math
 c/a=o(1),\qquad T\sqrt{c/a}\longrightarrow\infty .
```

Consequently $`b,d=(1/2+o(1))a`$ and their parameters on the spiral would have to be $`h(b),h(d)`$. Put

```math
 \beta=\pi/4+\arg(1-iC/A),\qquad
 \zeta=-\pi/4+\arg(1+iC/A),
```

using the principal arguments. We want the two continuous functions

```math
 R_B=h(b)-u-\beta,\qquad R_D=h(d)-u-\zeta
```

to take a common value $`2\pi k`$, which will put both corners on the spiral.

First, with $`J(u)=h(g(u)/2)-u`$, (2) gives

```math
 (2^{1/M}-1)u\le J(u)\le (2^{1/m}-1)u,\qquad
 (R_B+R_D)/2=J(u)+o(T).
```

For the last estimate, the ratios $`b/(a/2),d/(a/2)`$ tend uniformly to one, so by (2) the corresponding inverse arguments divided by $`h(a/2)`$ tend uniformly to one as well. The choice of $`K`$ now allows an integer $`k`$ such that $`(R_B+R_D)/2-2\pi k`$ is negative at $`u=T`$ and positive at $`u=KT`$ for all $`\delta`$.

Second, at $`\delta=\pm\pi/2`$ we have $`b-d=\pm2\sqrt{ac}`$. On the parameter interval between $`h(b)`$ and $`h(d)`$, which lies beyond $`u`$, one has $`|g'|\le Ma/T`$. Therefore

```math
 |h(b)-h(d)|\ge(2T/M)\sqrt{c/a}\to\infty
```

on these faces, with opposite signs of the difference. The angle terms are bounded. Thus $`R_B-R_D`$ has opposite signs there. Poincaré–Miranda applied to the two functions on this rectangle gives the desired square. It is nondegenerate since $`a\gt c`$.

For this labeling, $`t_B,t_D=O(T)`$ and $`v/s\to1`$, so the action satisfies

```math
 U=-\tfrac12\int_T^s g+o(1). \tag{5}
```

## 4. Realizing the interval

If $`L=0`$ use $`s=T^{1+1/M}`$, which satisfies (4) by (2). This supplies the required squares.

If $`0\lt w\lt L`$, choose an unbounded sequence of $`T`$ for which $`\tfrac12\int_T^{H(T)} g`$ exceeds $`w`$ by a fixed positive amount. Choose $`s`$ between the endpoints so that $`\tfrac12\int_T^s g=w`$. Then both $`s/T`$ and $`H(T)/s`$ tend to infinity, since no fixed ratio of endpoints carries a positive amount of area far out. By (2),

```math
 T\sqrt{g(s)/g(T)}
 =\sqrt{g(s)/g(H(T))}
 \ge (H(T)/s)^{m/2}\to\infty .
```

Now (5) gives $`-w`$, and cyclic relabeling gives $`w`$. The set of finite limits is closed by taking a diagonal sequence with least parameter tending to infinity. This proves the theorem.

## 5. Examples

For $`g(t)=1/(t\log t\log\log t)`$, condition (1) holds with $`m=1`$ and $`M=3`$ for large $`t`$. We have $`H(T)\le T^3`$, whence

```math
 \int_T^{H(T)}g\le
 \log\left(1+\frac{\log 3}{\log\log T}\right)\longrightarrow0 .
```

Yet $`\int^\infty g`$ diverges. If this compactified spiral were Liouville regular, [Asano and Ike, Lemma 6.2](https://arxiv.org/pdf/2609.11598#page=16) would identify increments of a continuous primitive on the smooth part with the integrals of $`y\,dx`$. Here $`y\,dx=\tfrac12 d(xy)-\tfrac12 g(t)\,dt`$ and $`xy\to0`$, contradicting continuity at the center. Use the compactifying coordinate $`1-1/t`$, which gives a smooth embedding on the open interval. Section 2 shows that every shrinking sequence has $`U\to0`$, hence also zero limit modulo every fixed positive area.

For $`g(t)=k/(t\log t)`$, $`k\gt0`$, the equation $`H(T)\log H(T)=T^3\log T`$ gives $`\log H(T)/\log T\to3`$. Thus $`L=(k/2)\log 3`$, giving every positive finite interval radius. For $`g(t)=1/(t\sqrt{\log t})`$ the same ratio of logarithms tends to three, and $`L=\infty`$.

This answers the first question about actions in [Problem 3](https://github.com/ollipal/inscribed-square-problem/blob/ebc19fad3485b39476a5e7092803d4ad0c3c42b4/papers/nosquare/ns_open.tex). See also the [separate shape argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/square-peg-arms/shapes.md). This conclusion leaves the [general Jordan curve problem](https://github.com/1337isnot1337/solved-conjectures/issues/3045) open.

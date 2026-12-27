# A four-ball test with a relaxed diameter bound

This note uses the red and blue points in [issue 3041](https://github.com/1337isnot1337/solved-conjectures/issues/3041). Assume $`1.35\le c\le 1.4`$, and suppose the normalized compact pairs described in the [five-ball note](https://github.com/1337isnot1337/solved-conjectures/blob/138a0a3af6dfca7154b6d18ac87d8c87b03af569/research/besicovitch-half/README.md) exist along a sequence of thresholds tending up to $`c/2`$. We allow an additional centre chosen after finding a distant pair in the support.

Use red siblings $`p,f`$ at distance $`L\in[c,2]`$ and blue siblings $`y_1,y_2`$ at distance $`M\in[c,2]`$. Put $`T=c(L+M)`$.

**Lemma.** Let $`s+x=L`$ and $`v_1+v_2=M`$, with all four radii in $`[0,1]`$. Suppose $`\gamma,\delta>0`$ satisfy

```math
\begin{aligned}
\delta &\le (c-1)\gamma,
\quad x+\gamma+\delta\le 1,
\quad s\ge \gamma+\delta,
\\ 2L+2\gamma+\delta &\lt T+c\gamma,
\\ xs &> x(2\gamma+\delta)+\tfrac12(2\gamma+\delta)^2
          +\tfrac12 L\delta-\tfrac14\delta^2.
\end{aligned}
```

Then the following bounds cannot all hold.

```math
\begin{aligned}
|f-y_j|+x+v_j &\lt T,
\\ |p-y_j|+s+v_j &\lt T+\delta
\qquad (j=1,2).
\end{aligned}
```

For example, when $`L\le1.73`$ we can take $`s=1`$, $`\gamma=0.2`$ and $`\delta=0.07`$. In the last test the right side is $`0.505x+0.144225`$ and $`x=L-1\ge0.35`$. Also $`T-2L\ge c^2-2(2-c)\ge0.5225`$, whereas $`(2-c)\gamma+\delta\le0.2`$.

**Proof.** Put the four balls on the corresponding centres. At finite stages shrink each radius by twice the maximum displacement, as in the five-ball note. Count only the part on the corresponding side of the compact pair. The mass of their union is at least $`T-o(1)`$. Its diameter is therefore at least $`T-o(1)`$. The within-colour terms are at most $`2\max(L,M)+o(1)\lt T`$ for large indices. By the strict inequalities for $`f`$, a subsequence of nearly diametral pairs has one endpoint in the ball at $`p`$ and the other in the ball at some fixed $`y_j`$. Take their limits. Writing $`z`$ for the first limit and $`D=T-v_j`$ we get

```math
|z-p|\le s,\qquad |z-y_j|\ge D,\qquad |z-p|>s-\delta.
```

The final inequality follows from $`|p-y_j|\lt D-s+\delta`$. We claim

```math
|z-f|> x+2\gamma+\delta.
```

Indeed let $`m`$ be the midpoint of $`p,f`$. If the claim fails, the parallelogram identity gives

```math
\begin{aligned}
|z-m|^2
&\le \tfrac12\bigl(s^2+(x+2\gamma+\delta)^2\bigr)-L^2/4
\lt (L-\delta)^2/4.
\end{aligned}
```

The strict step is the last hypothesis. Using the two cross bounds for $`y_j`$ gives

```math
\begin{aligned}
|y_j-m|^2
&\le \tfrac12\bigl((D-s+\delta)^2+(D-x)^2\bigr)-L^2/4
\\ &=\bigl(D-(L-\delta)/2\bigr)^2
       +\tfrac14\bigl((s-x-\delta)^2-L^2\bigr)
\\ &\le\bigl(D-(L-\delta)/2\bigr)^2.
\end{aligned}
```

Here $`D\ge2c^2-1>1`$, $`L\le2`$ and $`0\le\delta\le s`$. The triangle inequality gives $`|z-y_j|\lt D`$, which proves the claim.

Now give the three red centres $`p,f,z`$ radii $`s-\gamma-\delta,\ x+\gamma+\delta,\ \gamma`$ respectively. Keep the blue radii. Each radius is at most one. The red balls are disjoint by the claim, the lower bound on $`|z-p|`$ and the equality $`|p-f|=L`$.

The target diameter is now $`T+c\gamma`$. All cross terms are strictly below it. The term at $`f`$ grew by $`\gamma+\delta`$, the term at $`p`$ decreased by the same amount, and the new term at $`z`$ is bounded by $`|p-y_i|+s+\gamma+v_i\lt T+\delta+\gamma`$ for either blue index $`i`$. The within-colour terms are at most $`\max(2M,2L+2\gamma+\delta)`$, using $`|z-f|\le L+s`$.

The point $`z`$ is the limit of actual red points of the compact pairs, so we can apply the same shrinking and leakage argument along this subsequence to the new five balls. Their mass bound contradicts the strict diameter bound. $`\square`$

The use of nearly diametral points matters here. The argument would fail if the first four balls were replaced just by their centres and a formal upper bound on the union diameter.

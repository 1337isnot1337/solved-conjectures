# A sparse criterion for Green 12 from three-step walks

Let $`A`$ have size $`m>0`$ in a finite abelian group $`G`$ of order $`N`$. Put $`p=m/N`$ and $`f=1_A/p`$. Let $`L`$ count labelled tuples of five rows and five columns with $`x_i+y_j\in A`$ whenever $`j-i=0,1,2`$ modulo five. [Green's Problem 12](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=9) asks whether $`D=L/(p^{15}N^{10})\ge1`$. We obtain a sufficient condition at arbitrarily small density. The unrestricted question remains open.

All expectations are uniform on the indicated spaces. A kernel on $`A`$ acts by averaging against the second variable. Thus the matrix in the usual orthonormal basis is its array of values divided by $`m`$. Operator norms, traces and Hilbert–Schmidt norms below use this convention. Write

```math
 r(h)=\mathbb E_{z\in G} f(z)f(z+h),\quad
 g=r-1,\quad x=\mathbb E_{h\in G}g(h)^2,\quad
 d=Np^2,\quad \gamma=\frac1{pd^2}.
```

Let $`J`$ be the projection onto constants on $`A`$. Define operators and numbers by

```math
\begin{aligned}
 P_s(u,v)&=f(u+v-s),\qquad E_s=P_s-J,
 \\ K(u,v)&=g(u-v),\qquad \kappa=\|K\|_{\rm op},
 \\ a&=\max_{s\notin A}\|E_s\|_{\rm op},\qquad
 H=\frac1N\sum_{s\notin A}\mathop{\mathrm{tr}}(E_s^6).
\end{aligned}
```

Write $`V=N^{-1}\sum_{s\notin A}\|E_s1\|^2`$.

**Theorem.** Suppose $`p,\kappa\le1/64`$ and either $`a\le1/16`$ or both $`a\le1`$ and $`V\le x/256`$. Then

```math
 D\ge (1-p)^2+\frac{15}{8d}+\frac{x}{2}+\gamma^2-2\kappa H.
```

In particular, if $`pd=Np^3\le1`$, then $`D\ge 1+1/(3d)+\gamma^2-2\kappa H`$. Indeed $`x\ge(1-p)^2/d`$ from $`h=0`$, and $`15/8+(63/64)^2/2>2+1/3`$. Hence in this range $`2\kappa H\le1/(3d)+\gamma^2`$ suffices for Green's bound.

A simpler sufficient condition in the same range is $`\kappa a^4d^{5/2}\le1/2`$. By the spectral theorem $`H\le a^4/p`$, since $`\mathbb E_{s\in G}\|E_s\|_{\rm HS}^2=1/p-1`$. The error is then at most $`\gamma/\sqrt d\le\gamma^2+1/(3d)`$.

## A pair of walks

For three rows put $`R(s,t,u)=\mathbb E_{z\in G} f(s+z)f(t+z)f(u+z)`$. On $`A`$ define $`\xi_{st}(v)=f(v+t-s)`$. Changing variables from $`z`$ to $`s+z`$ gives

```math
 (P_s\xi_{st})(u)=R(s,t,u),\qquad P_s^2(u,v)=R(s,u,v).
```

The five column integrals are the five consecutive triples on a cyclic list of rows. Order the rows as $`x',y,s,t,z'`$ and fix the column incident to $`z',x',y`$ at zero by translation. Those three rows now have independent uniform laws on $`A`$. The two triples containing $`y`$ besides the fixed column contribute $`R(x',y,s)R(y,s,t)`$. Integrating $`y`$ over $`A`$ gives $`(P_s^3\xi_{st})(x')`$. The two remaining triples give the reversed expression by integrating $`z'`$. Thus, with $`s,t`$ uniform on $`G`$,

```math
 F_{st}=P_s^3\xi_{st},\qquad
 D=\mathbb E_{s,t}\langle F_{st},F_{ts}\rangle.
```

When both $`s,t`$ lie in $`A`$, each of the four triple averages is at least $`1/(Np^3)`$ by taking its column equal to zero. These cases contribute at least $`p^2/(Np^3)^4=\gamma^2`$. We treat the cases with just one of $`s,t`$ in $`A`$ separately below.

From here on a subscript $`o`$ on an average restricts that group variable to $`G\setminus A`$ **without changing the denominator**. Thus $`\mathbb E_{oo}1=(1-p)^2`$. Put $`F^\pm_{st}=(F_{st}\pm F_{ts})/2`$. The exterior contribution is

```math
 \mathbb E_{oo}\big(\|F^+_{st}\|^2-\|F^-_{st}\|^2\big).
```

Two symmetries enter the proof. Both $`JP_s\xi_{st}`$ and $`J\xi_{st}`$ are unchanged by exchanging $`s,t`$, the first by the triple identity and the second by evenness of $`r`$. We use the first to bound the subtracted square and the second to estimate the retained square.

## Pairs on opposite sides of the set

For $`s\notin A`$ abbreviate $`E=E_s`$, $`P=P_s`$ and put

```math
 h_s=E1,\quad \delta_s=\langle1,h_s\rangle,\quad
 \rho_s=\|h_s\|,\qquad V=\mathbb E_{s,o}\rho_s^2,\quad Z=\mathbb E_{s,o}\delta_s^2.
```

Here $`h_s(u)=g(u-s)`$, so $`|\delta_s|\le\rho_s\le a`$. The unrestricted average of $`\delta_s`$ on $`G`$, using the same formula there, is zero. Averaging $`g(u-s)`$ on $`A\times A`$ gives $`\mathbb E_G rg=x`$. Hence $`\mathbb E_{s,o}\delta_s=-px`$. This also gives $`x=\langle1,K1\rangle\le\kappa`$.

Suppose now that $`t\in A`$. Then $`\xi_{st}`$ is column $`t`$ of the kernel $`P_s`$. Thus $`F_{st}`$ is column $`t`$ of $`P_s^4`$. In the other direction

```math
 F_{ts}=P_t^2 P_s\xi_{st}\ge
 \frac{1}{Np^3} JP_s\xi_{st}
 =\frac{(P_s^2 1)(t)}{pd}\,1.
```

Here $`P_t^2`$ is a triple on $`A`$ and we used the common first step. Average the product over $`t`$ in $`A`$ to obtain

```math
 \mathbb E_{t\in A}\langle F_{st},F_{ts}\rangle
 \ge\frac{\langle P_s^4 1,P_s^2 1\rangle}{pd}
 =\frac{\langle1,P_s^6 1\rangle}{pd}
 \ge\frac{1+6\delta_s}{pd}.
```

The last inequality follows by applying $`z^6\ge1+6(z-1)`$ to the self-adjoint operator $`P_s`$. Including the probability of $`t\in A`$ and the other ordering, these cases contribute at least

```math
 \frac{2}{d}(1-p-6px)\ge\frac{15}{8d}.
```

## The subtracted square

First assume $`a\le1/16`$. For fixed $`s`$ and unrestricted $`t`$, the mean of $`\xi_{st}`$ is $`1`$ and the covariance kernel is $`K`$. Consequently every operator $`B`$ on $`A`$ satisfies

```math
 \mathbb E_t\|B\xi_{st}\|^2
 =\|B1\|^2+\mathop{\mathrm{tr}}(BKB^*)
 \le\|B1\|^2+\kappa\|B\|_{\rm HS}^2 .
```

Subtract $`JP_s\xi_{st}`$ from $`F_{st}`$ before projecting onto the antisymmetric part. This projection is a contraction in the exterior average. We may then extend the resulting square to all $`t`$. The operator needed is

```math
 B=P^3-JP=\delta_s J+EJ+JE^2+EJE+E^2J+E^3.
```

The first two terms have Hilbert–Schmidt norm at most $`\rho_s`$ each. The next three have norm at most $`a\rho_s`$ each, using $`EJE=h_s\otimes h_s`$. Finally $`\|E^3 1\|\le a^2\rho_s`$. The sum of the first two terms applied to $`1`$ has squared norm $`\rho_s^2+3\delta_s^2`$. Each of the other terms applied to $`1`$ contributes to an error vector of total norm at most $`(3a+a^2)\rho_s`$. Bounding the cross term with $`\|\delta_s1+h_s\|\le 2\rho_s`$ gives

```math
\begin{aligned}
 \mathbb E_{oo}\|F^-_{st}\|^2
 &\le \mathbb E_{s,o}\mathbb E_t\|B\xi_{st}\|^2
 \\ &\le\big(1+(3a+a^2)(4+3a+a^2)+2\kappa(2+3a)^2\big)V+3Z+2\kappa H
 \\ &\le 2V+3Z+2\kappa H.
\end{aligned}
```

The middle line uses $`\|B\|_{\rm HS}^2\le2\|B-E^3\|_{\rm HS}^2+2\|E^3\|_{\rm HS}^2`$.

## The retained square

Write $`M_{st}=\langle1,F_{st}\rangle`$. Since $`\mathbb E_{t\in A}\xi_{st}=P_s1`$, we have

```math
 \mathbb E_{t,o} M_{st}
 =\langle1,P^3 1\rangle-p\langle1,P^4 1\rangle.
```

Expansion in $`J,E`$ gives

```math
\begin{aligned}
 \langle1,P^3 1\rangle
 &=1+3\delta_s+2\rho_s^2+\delta_s^2+\langle h_s,Eh_s\rangle,
 \\ \langle1,P^4 1\rangle
 &\le 1+4\delta_s+(6+4a+a^2)\rho_s^2 .
\end{aligned}
```

In the second line any word with $`j\ge2`$ copies of $`E`$ has absolute contribution at most $`a^{j-2}\rho_s^2`$, by applying the outermost two copies to constants. Since $`2-a-p(6+4a+a^2)\ge9/5`$, this proves

```math
 \mathbb E_{oo}M_{st}\ge(1-p)^2-3px+\frac95 V+Z.
```

Test the retained square against the symmetric function $`r(t-s)1`$. Completing the square and exchanging $`s,t`$ gives, with $`r,g`$ evaluated at $`t-s`$,

```math
 \mathbb E_{oo}\|F^+_{st}\|^2
 \ge \mathbb E_{oo}(2r M_{st}-r^2)
 =2\mathbb E_{oo}M_{st}-(1-p)^2+\mathbb E_{oo}g^2
       +2\mathbb E_{oo}g(M_{st}-r).
```

We have $`\mathbb E_{oo}g^2\ge(1-2p)x`$, by discarding first one variable in $`A`$ and then the other. For the last term set $`b_s=P_s^3 1-1`$. Telescoping $`P_s^3-I`$ gives

```math
 \|b_s\|=\|(I+P_s+P_s^2)h_s\|
 \le(3+3a+a^2)\rho_s\le \frac{13}{4}\rho_s .
```

Now $`M_{st}-r=\langle b_s,\xi_{st}-1\rangle+\langle b_s,1\rangle`$. The first term has unrestricted mean square in $`t`$ at most $`\kappa\|b_s\|^2`$ by the covariance identity. For the second, use $`\mathbb E_{t,o}g(t-s)=-p\delta_s`$. Cauchy–Schwarz gives

```math
 2\mathbb E_{oo}g(M_{st}-r)
 \ge-\frac{13}2\big(\sqrt{\kappa Vx}+pV\big).
```

Combining all three regions and subtracting the earlier square gives

```math
\begin{aligned}
 D&\ge (1-p)^2+\frac{15}{8d}+\gamma^2-2\kappa H
   +\Big(1-8p\Big)x+\Big(\frac85-\frac{13}2p\Big)V-Z
        -\frac{13}2\sqrt{\kappa Vx}
 \\ &\ge (1-p)^2+\frac{15}{8d}+\gamma^2-2\kappa H
    +\frac78 x+\frac{15}{32}V-\frac{13}{16}\sqrt{Vx}.
\end{aligned}
```

Here $`Z\le V`$. The last three terms are at least $`x/2`$, since $`4(3/8)(15/32)>(13/16)^2`$. This proves the first case.

## A second case with small exterior variance

Suppose instead $`a\le1`$ and $`V\le x/256`$. Before the numerical simplification, the estimate on the subtracted square is at most $`37V+2\kappa H`$, using $`Z\le V`$. The mean estimate still gives $`\mathbb E_{oo} M_{st}\ge(1-p)^2-3px`$, since $`2-a-p(6+4a+a^2)\ge0`$. In the last Cauchy–Schwarz estimate replace $`13/4`$ by $`7`$ in the bound for $`\|b_s\|/\rho_s`$ when $`\rho_s>0`$. Thus

```math
 D\ge (1-p)^2+\frac{15}{8d}+\gamma^2-2\kappa H
    +\frac78 x-38V-\frac74\sqrt{Vx}.
```

Finally $`7/8-38/256-7/64>1/2`$, as required.

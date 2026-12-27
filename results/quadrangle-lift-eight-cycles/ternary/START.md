# The two leading exponents in characteristic three

Let $`F=\mathbb F_q`$ with $`q=3^m`$ and $`m\ge2`$. We use the graph, the two path families and the notation of [Path moments](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/PATHS.md), Sections 1 and 2, with $`p=3`$ and $`d=1`$. Nothing in those two sections needs $`p\ge5`$. Put $`P_i=3^i`$ and $`L=(q-1)/2`$, so every ternary digit of $`L`$ is one. A digit equal to two is called a *two*, a digit equal to one a *one*.

Assume there is no simple eight-cycle, and delete the point exponents whose coefficient is constant. A total $`K`$ is admissible when it has digit two at every two of $`N`$, digit zero at every zero, and any digit at a one.

**The exponent $`q-1`$ does not occur.** Fix $`y_0`$ and $`y\ne y_0`$. Start the alternating steps of the first page at an arbitrary first coordinate, with directions $`y,y_0`$. They show that for $`f=g_y-g_{y_0}`$ the map $`x\mapsto f(x+h)-f(x)`$ is a permutation for every $`h\ne0`$. Take a nonzero linear map $`\ell:F\to\mathbb F_3`$, a primitive cube root of unity $`\zeta`$ and $`\pi=\zeta-1`$. The sum $`W=\sum_x\zeta^{\ell(f(x))}`$ satisfies $`W\overline W=q`$, by grouping pairs of inputs by their difference. Since $`3`$ is a unit times $`\pi^2`$ and conjugation preserves the order at $`\pi`$, the element $`\pi^m`$ divides $`W`$. Modulo $`\pi^2`$ we have $`W\equiv q+\pi\sum_x\ell(f(x))`$. As $`m\ge2`$ this gives $`\ell(\sum_xf(x))=0`$ for every $`\ell`$. So $`\sum_xf(x)=0`$, and $`x^{q-1}`$ has coefficient zero in $`f`$.

## 1. The point exponent

**Proposition 1.** Let $`N`$ have the largest digit sum among the remaining exponents, and be the largest such integer. Then $`N`$ has at least two twos.

*Proof.* The digit sum of $`N`$ is at least two and $`\sum_ya(y)=0`$ for $`a=a_N`$, by the first page. Let $`i`$ be a position where $`N_i=2`$, or any positive digit if there is no two. If there is at most one two, then $`K=2P_i`$ is admissible with the single split $`P_i+P_i`$ in positive indices. As in the proof of Proposition 1 there, the [two-moment lemma](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/MOMENTS.md) gives

```math
a(Y)=\big(\gamma+\alpha Y+\beta Y^2\big)^{P_i}.
\tag{1}
```

If there is no two, two positions $`i`$ are available. The spans of $`1,Y^{P_i},Y^{2P_i}`$ for them meet in the constants, so $`a`$ is constant. This was excluded.

*One two at $`i`$ and a one at $`j`$.* Take $`K=2P_i+2P_j`$. Both indices have digit one at $`j`$, and their digits at $`i`$ are $`(0,2),(1,1),(2,0)`$. All weights are one in the field. The first identity (3) of the first page becomes

```math
\mathcal H(E_{P_j+P_i})-\mathcal B(E_{P_j},E_{P_j+2P_i})=0 .
\tag{2}
```

Apply inverse Frobenius, so that $`a`$ becomes $`\gamma+\alpha Y+\beta Y^2`$, and put $`P=3^{(j-i)\bmod m}`$, where $`3\le P\le q/3`$. For the function $`Y`$ the three lists are $`V_r=(s-t)(\tau^{P+r}-\tau)`$ with $`r=0,1,2`$. Their sums vanish under $`s\mapsto-s`$. Since $`(s-t)^2\tau(1-\tau)=-C`$, we get

```math
V_1^2-V_0V_2=(s-t)^2\tau^{P+1}(1-\tau)^2=-C(\tau^P-\tau^{P+1}).
```

By $`\sum_{s\ne0}\tau^j=-1+(-1)^j\binom Lj`$ for $`1\le j\le q-2`$, the left side of (2) for the function $`Y`$ is

```math
C\left(\binom LP+\binom L{P+1}\right)=C\binom{L+1}{P+1}=2C\ne0 .
```

For $`\gamma+\alpha Y+\beta Y^2`$ each list is $`(\alpha+2M\beta)V_r`$ plus $`\beta`$ times a list independent of $`M`$. The coefficient of $`M^2`$ in (2) gives $`\beta=0`$, and then $`\alpha=0`$. So $`a`$ is constant, a contradiction.

*$`N=2P_i`$.* Now every remaining exponent has digit sum at most two. Write

```math
g_y(x)=B_y(x)+\sum_{k\le l}a_{kl}(y)x^{P_k+P_l},\qquad a_{lk}=a_{kl},
```

with additive maps $`B_y`$. We may omit the constants and a common function of $`x`$. For any $`k,l`$ take the coefficient of $`U^{2P_l}V^{2P_k}`$ in $`\mathcal H=0`$. All terms of an entry containing $`U`$ have the form $`U^{P_e}V^{P_h}`$. So both factors are $`U^{P_l}V^{P_k}`$, with coefficient a nonzero multiple of the list $`E_{P_k}`$ or $`J_{P_k}`$ for the function $`a_{kl}`$. Summing (1) of the first page over $`y`$ gives $`\sum_ya_{kl}(y)=0`$. By the two-moment lemma $`a_{kl}`$ is in the span of $`1,Y^{P_k},Y^{2P_k}`$, and by symmetry also in that for $`l`$. Hence $`a_{kl}`$ is constant for $`k\ne l`$. After removing a common function of $`x`$ again,

```math
g_y(x)=A(yx^2)+B(y^2x^2)+B_y(x)
```

with additive maps $`A,B`$ that do not depend on $`y`$. Injectivity of (1) of the first page says $`A(e)+B(\sigma e)\ne0`$ for all $`e\ne0`$ and all $`\sigma`$, where $`e=2(y-w)bc`$ and $`\sigma=y+w`$. With $`\sigma=0`$ this makes $`A`$ invertible. If $`B(h)\ne0`$, the choice $`e=A^{-1}(-B(h))`$, $`\sigma=h/e`$ is a contradiction. So $`B=0`$. Applying $`A^{-1}`$ to the last coordinates gives $`g_y(x)=yx^2+B_y(x)`$ with new additive maps. This is excluded by the [cubic obstruction](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/ternary/CUBIC.md). $`\square`$

Rotate the digits of all exponents so that a two of this exponent becomes the highest digit. **From now on $`N`$ is the largest remaining exponent in the ordinary order after this rotation**, and $`a=a_N`$. There is an exponent with top digit two and another two, so $`N\gt2\cdot3^{m-1}`$. The top digit of $`N`$ is two, $`N`$ has another nonzero digit, and $`\sum_ya(y)=0`$. If the top two were the only one, there would be a one, and the case of (2) above applies to this $`N`$ as well. Thus $`N`$ has at least two twos. Also $`N\lt q-1`$.

## 2. The direction exponent

Raising an extracted identity to a power of three rotates the digits of $`N`$, of all its indices, and of the exponents of $`a`$ together. We may do this after the extraction in $`U,V`$, and no maximality of the rotated $`N`$ is needed.

**Proposition 2.** In every rotation the largest exponent $`D`$ of $`a`$ satisfies $`L\lt D\lt q-1`$ and has at least two twos.

*Proof.* We have $`D\lt q-1`$ since $`\sum_ya(y)=0`$. Let $`X`$ be the sum of $`2P_i`$ over all twos of $`N`$. This total is admissible. Its identity, in any rotation, is

```math
\sum_{0\lt j\lt X,\ j\preceq X}\mathcal B(E_j,E_{X-j})=0
\qquad\text{for all }M,R\text{ and nonsquare }C,
\tag{3}
```

where $`j\preceq X`$ compares digits. All weights are one.

First we show that (3) fails for $`M=0`$, $`R=1`$ and $`a(Y)=Y^{P_i}`$, for any $`i`$. By a rotation it suffices to take $`a(Y)=Y`$. Then $`E_j=(s-t)(\tau^j-\tau)`$, and $`\sum_{j\preceq X}\tau^j=(1-\tau)^X`$. As for (5) of the first page, the identity reads

```math
0=\sum_{s\ne0}\left((1-\tau)^{X-1}+\tau^{X-1}-1\right)=-1-2\binom L{X-1} .
```

If $`X`$ has units digit zero then $`X-1`$ has units digit two. Otherwise $`X-1`$ still has a two elsewhere. In both cases the binomial vanishes, and $`0=-1`$ is false.

Suppose $`D\le L`$. Let $`P`$ be the largest power of three dividing every positive exponent of $`a`$. Then $`a(M+R)-a(M)`$ has no positive power of $`R`$ below $`R^P`$, and its coefficient at $`R^P`$ is a nonzero function of $`M`$. Fix $`M`$ where it is nonzero. The left side of (3) has degree at most $`2D\le q-1`$ in $`R`$ and vanishes on $`F`$, so its coefficient of $`R^{2P}`$ is zero. This is (3) for $`Y^P`$, a contradiction.

Suppose $`D`$ has at most one two. Let $`i`$ be its position, or that of any positive digit if there is no two. Then $`2D-2P_i`$ has digits at most two. Take the coefficient of $`M^{2D-2P_i}R^{2P_i}`$ in (3). The total degree $`2D`$ forces two copies of $`Y^D`$ without reduction. Each factor has a positive power of $`R`$, and the two powers add to $`2P_i`$. A carry in this sum would need a two of $`D`$ at a position other than $`i`$. So both powers are $`P_i`$, and we obtain a nonzero multiple of (3) for $`Y^{P_i}`$, a contradiction. $`\square`$

For $`m=2`$ Proposition 2 is already impossible, since $`D`$ would be $`q-1`$. So there is an eight-cycle for $`q=9`$, and $`m\ge3`$ from now on.

The [next page](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/ternary/TWO.md) excludes an identity (3) that retains exactly two twos of $`N`$, and the [last page](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/ternary/ALL.md) excludes the rest.

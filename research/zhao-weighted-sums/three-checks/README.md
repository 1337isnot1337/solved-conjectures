# What a first block must leave undecided

[Zhao's question](../README.md) · [The existing digit construction](../orthogonal/README.md) · [Source and checks](audit.md) · [Issue 1715](https://github.com/1337isnot1337/solved-conjectures/issues/1715)

**Method obstruction, 12 December 2026.** A natural route to the one-third exponent would encode $`k`$ parameters in two blocks. Use about $`k^2`$ places to force a common difference, then about $`k`$ for a square that detects inconsistent exchanges. The first step cannot fit, even if it uses an arbitrary nonlinear map with unrestricted carries. We quantify how much information it has to leave for the second block.

This does not give an upper bound below one third for the original question.

## Two versions

Let $`T`$ be a set of $`k\ge 2`$ integers. Give each $`t\in T`$ a first label $`P(t)\in[0,M)`$ and a second label $`L(t)\in[0,H)`$, both integers. Write

```math
W(x,y,z)=P(x)+2P(y)+3P(z),\qquad x,y,z\in T .
```

The first label has the **parameter condition** if equal values of $`W`$ force

```math
x-x'=y-y'=z'-z .
```

This is precisely what makes the final square factor in the [earlier construction](../orthogonal/README.md#2-separating-the-exchanges). A different condition, the **value condition**, requires $`P`$ injective and equal values of $`W`$ to force

```math
P(x)-P(x')=P(y)-P(y')=P(z')-P(z).
```

Neither condition prescribes particular digits. The earlier construction satisfies both.

**Theorem.** Under the parameter condition $`6M\ge k^{7/3}`$. Under the value condition $`6M\ge k^{8/3}`$. Thus a second block with $`H=k^{1+o(1)}`$ gives exponents at most $`3/10`$ and $`3/11`$ respectively in the product budget $`MH`$. The latter ceiling is about $`0.273`$. The known construction achieves about $`0.263`$.

More generally, in the value condition suppose that equal weighted sums in **both** labels are always trivial in Zhao's sense. Then

```math
6MH\ \ge\ k^2(k-1)\frac{H}{\sqrt{2H-1}}.
```

Consequently a construction of budget $`k^{3+o(1)}`$ in this model already has $`H=k^{o(1)}`$. Keeping the largest class of equal second labels yields a set of $`k^{1-o(1)}`$ first labels that solves the problem at the same exponent by itself. Indeed, in that class any collision in the first label is a collision in both. These statements include encodings $`1+P+ML`$, because exact equality in both blocks implies equality of the encoded sums with or without carries.

## A sumset estimate

Use the standard minimal growth argument of [Petridis](https://arxiv.org/abs/1101.3507). For nonempty finite integer sets $`A,B`$, write $`K=|A+B|/|A|`$. There is a nonempty $`X\subseteq A`$ with

```math
|X+B|\le K|X|,\qquad |X+B+B|\le K^2 |X|.
```

For completeness choose $`X`$ minimizing $`q=|X+B|/|X|`$. In forming $`X+C`$ from successive translates $`X+c`$, let $`Y`$ be the part of $`X`$ whose translate is already present. In forming $`X+B+C`$ in the same order, the part $`Y+B+c`$ is already present too. The increment is at most $`|X+B|-|Y+B|\le q(|X|-|Y|)`$. Summing gives $`|X+B+C|\le q|X+C|`$, and we take $`C=B`$.

Suppose $`a+2a'`$ determines the ordered pair in $`A^2`$. We get

```math
 |A+B|\ge |A|\,|B|^{1/3},\qquad
 |A+B|\ge |A|\,|B|^{1/2}\quad\text{if }B\subseteq A .
```

Indeed $`(u,v,b)\mapsto(u+b,v+2b)`$ is injective on $`X^2\times B`$. Subtracting the second output from twice the first gives $`2u-v`$, which also determines $`u,v`$ by moving terms across an equality. The image lies in $`(X+B)\times(X+B+B)`$, so $`|B|\le K^3`$. If $`B\subseteq A`$, the elements $`u+2b`$ alone are distinct and belong to $`X+B+B`$, so $`|B|\le K^2`$.

## Proof for the parameters

Fixing $`z=z'`$ in a collision makes the common difference zero. Thus $`P`$ is injective and $`P(x)+2P(y)`$ determines $`x,y`$. Also the value of $`W`$ determines $`d=x-y`$. Put

```math
 r_T(d)=|\{y\in T:y+d\in T\}|,\qquad
 B_d=\{P(y+d)+2P(y): y,y+d\in T\}.
```

We have $`|B_d|=r_T(d)`$. The sets $`3\cdot P(T)+B_d`$ for distinct $`d`$ are disjoint, where $`3\cdot A`$ denotes dilation. The first sumset estimate applies to $`3\cdot P(T)`$. Therefore

```math
6M\ge|\mathop{\mathrm{im}} W|
 \ge k\sum_d r_T(d)^{1/3}
 \ge k\,k^{-2/3}\sum_d r_T(d)=k^{7/3}.
```

In fact the same lower bound holds for $`6MJ`$ if $`P(x)+2P(y)`$ still determines $`x,y`$ and each $`W`$ permits at most $`J`$ different values of $`d`$. The proof counts each possible sum at most $`J`$ times. For $`M=k^{2+o(1)}`$ this forces some list to have size at least $`k^{1/3-o(1)}`$.

## Proof for the values

Now write $`A=P(T)`$, $`A_d=\{a\in A:a+d\in A\}`$ and $`r(d)=|A_d|`$. Again $`a+2b`$ determines $`a,b`$ in $`A^2`$. Group the sums by $`d=P(x)-P(y)`$. Each group is $`d+3\cdot(A+A_d)`$, and the groups are disjoint. This time we can use the stronger sumset estimate to get

```math
6M\ge \sum_d |A+A_d|\ge k\sum_d\sqrt{r(d)}.
```

We include the entropy step that improves the crude estimate from $`r(d)\le k`$. It uses the doubling estimate in the [proof of Lemma A.3 of Gowers, Green, Manners and Tao](https://afst.centre-mersenne.org/item/10.5802/afst.1839.pdf#page=29).

Take independent uniform $`X,Y,Z`$ on $`A`$. Write $`\mathcal H`$ for Shannon entropy in nats, $`h=\log k`$ and $`D=X-Y`$. Put $`U=Y-Z`$ and $`V=X-Y-Z`$. Then $`V-U=X-2Y`$ determines $`X,Y`$, and $`U`$ then gives $`Z`$. Hence

```math
 3h=\mathcal H(U,V)\le\mathcal H(D)+\mathcal H(V)
 \le 3\mathcal H(D)-h .
```

For the last inequality, adding the independent variable $`-Z`$ to $`D`$ cannot increase its mutual information with $`Y`$. By the chain rule, $`\mathcal H(V)-\mathcal H(X-Z)\le\mathcal H(D)-\mathcal H(X)`$, as required.

The probability of $`D=d`$ is $`r(d)/k^2`$. Jensen's inequality now gives

```math
 \sum_d\sqrt{r(d)}
 = k^2\,\mathbb E\big[r(D)^{-1/2}\big]
 \ge k^2\exp\!\left(-\frac{2h-\mathcal H(D)}{2}\right)
 \ge k^{5/3}.
```

This proves $`6M\ge k^{8/3}`$. As before, if $`a+2b`$ determines $`a,b`$ but each $`W`$ permits a list of at most $`J`$ value differences, we have $`6MJ\ge k^{8/3}`$. A first block with $`M=k^{2+o(1)}`$ must now allow lists as large as $`k^{2/3-o(1)}`$.

Finally suppose the two labels together give only trivial collisions. For each nonzero $`d`$, different representations $`P(x)-P(y)=d`$ must give distinct $`L(x)-L(y)`$. Otherwise $`(x,x,y')`$ and $`(x',x',y)`$ collide in both labels. The exchange would require $`x=y`$, contradicting $`d\ne0`$. Thus $`r(d)\le 2H-1`$ for $`d\ne0`$. Dropping $`d=0`$ in the sumset bound yields

```math
6M\ge k \sum_{d\ne0}\sqrt{r(d)}
 \ge \frac{k}{\sqrt{2H-1}}\sum_{d\ne0}r(d)
 =\frac{k^2(k-1)}{\sqrt{2H-1}},
```

which completes the proof.

## Allowing ambiguity in the two-input sum

Here is a version that does not assume unique decoding of $`P(x)+2P(y)`$. Keep $`P`$ injective, and let $`s`$ be the maximum number of ordered representations of such a sum. For each possible $`W`$, list the distinct pairs $`(x-y,y+z)`$ that give that output, or list just the distinct differences $`P(x)-P(y)`$. Let $`J_T,J_P`$ be the respective maximum lengths. We have

```math
 6M J_T s^{2/3}\ge k^{7/3},
 \qquad
 6M J_P s^{2/3}\ge k^{8/3}.
```

Fixing $`z`$ shows $`s\le\min(J_T,J_P)`$. For the second list we use the fact that $`P(x)+2P(y)`$ and $`P(x)-P(y)`$ together give both labels. Thus at $`M=k^{2+o(1)}`$ even allowing ambiguous two-input sums still requires $`J_T\ge k^{1/5-o(1)}`$ and $`J_P\ge k^{2/5-o(1)}`$.

**Proof.** For $`A=P(T)`$ or its nonzero dilate, the sumset estimates above now hold with $`|B|`$ replaced by $`|B|/s`$. For the square root this follows by counting the representations in $`X+2\cdot B`$ when $`B\subseteq A`$. For the cube root, in any subset $`X\subseteq A`$ there are at most $`s|X|^2`$ quadruples with $`2u-v=2u'-v'`$, by writing $`2u+v'=2u'+v`$. Consequently the map $`(u,v,b)\mapsto(u+b,v+2b)`$ on $`X^2\times B`$ has at most $`s|X|^2|B|`$ ordered pairs with equal output, including the diagonal. Once $`u,v,u',v',b`$ are fixed there is at most one $`b'`$. Cauchy–Schwarz gives at least $`|X|^2|B|/s`$ distinct outputs. Comparing with $`K^3|X|^2`$ proves the assertion.

For the parameters, $`|B_d|\ge r_T(d)/s`$. Apply the new cube root bound and count each output in at most $`J_T`$ groups. For the values, the same quadruple count on $`A`$ bounds the collision probability of $`X-2Y`$ by $`s/k^2`$ for uniform independent $`X,Y`$. Jensen gives $`\mathcal H(X-2Y)\ge 2h-\log s`$. Since $`U`$ is uniform on a translate of $`-A`$ given $`X,Y`$, we have $`\mathcal H(U,V)=\mathcal H(X-2Y,U)\ge 3h-\log s`$. Thus $`\mathcal H(D)\ge (4h-\log s)/3`$. This costs a factor $`s^{1/6}`$ in the estimate for $`\sum_d\sqrt{r(d)}`$. Together with $`s^{1/2}`$ in the square root sumset estimate and counting each output in at most $`J_P`$ groups, this proves the second assertion.

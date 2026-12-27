# Path moments and the two leading exponents

Let $`F=\mathbb F_q`$ with $`q=p^m`$, $`p\ge5`$ prime and $`m\ge2`$. Points $`(x,u,v,z)`$ and lines $`(y,s,t,r)`$ of two copies of $`F^4`$ are incident when

```math
u+s=xy,\qquad v+t=xy^2,\qquad z+r=g_y(x),
```

with an arbitrary function $`g_y(x)=g(x,y)`$. This page starts the proof that the graph contains a simple eight-cycle. Assuming there is none, it produces two exponents $`N,D`$ and two families of identities they must satisfy.

Put $`d=(p-1)/2`$, $`L=(q-1)/2`$, $`P_i=p^i`$. Exponents between zero and $`q-1`$ are written in base $`p`$, with the units position numbered zero. Binomial coefficients in $`F`$ are products over the digits (the digit rule). In particular $`\binom nk\ne0`$ in $`F`$ exactly when every digit of $`k`$ is at most that of $`n`$.

## 1. Two lists of distinct displacements

Moving from a point with first coordinate $`x`$ to the point with first coordinate $`x+b`$ on a line of direction $`y`$ adds $`b(1,y,y^2)`$ to the first three coordinates and $`g_y(x+b)-g_y(x)`$ to the last.

Take four nonzero steps whose consecutive directions differ, including the last and the first. If they close up, they form a simple eight-cycle. Opposite points cannot coincide, since two steps in different directions have independent displacements. If opposite lines coincided, the step between them would join two points of that line in another direction, which is impossible.

**Alternating steps.** The steps $`b,c,-b,-c`$ in directions $`y,w,y,w`$ close in the first three coordinates. If there is no eight-cycle, their last displacements never cancel for $`b,c\ne0`$ and $`y\ne w`$. Thus

```math
y\longmapsto g_y(b+c)-g_y(b)-g_y(c)+g_y(0)
\tag{1}
```

is injective, hence a permutation of $`F`$, for all $`b,c\ne0`$.

**Two-step paths.** Let $`\mathcal B(X,Y)=\sum_i X_iY_i+(\sum_i X_i)(\sum_i Y_i)`$ for lists of the same length and $`\mathcal H(X)=\mathcal B(X,X)`$. If the $`q-1`$ entries of $`X`$ are distinct then $`\mathcal H(X)=0`$, because $`-\sum X_i`$ is the one missing value and the squares of all elements of $`F`$ add to zero. Fix a nonsquare $`C`$ and use the index $`s\in F^\times`$, with

```math
t=C/s,\qquad \tau=\frac{-t}{s-t}=\frac1{1-s^2/C}.
```

Here $`s\ne t`$ and $`\tau\ne0,1`$. For $`U,V,M,R\in F`$ with $`V,R\ne0`$ consider two families, starting at first coordinate $`U`$.

* Directions $`M+Rs,\ M+Rt`$ with steps $`\tau V,\ (1-\tau)V`$. The first three coordinates move by $`V(1,M,M^2-R^2C)`$. Subtract $`g_M(U+V)-g_M(U)`$ from the last displacement.
* Directions $`M+Rs,\ M-Rs`$ with steps $`V/(2s),\ -V/(2s)`$. The first three coordinates move by $`(0,RV,2MRV)`$.

In each family the displacement in the first three coordinates does not depend on $`s`$, and different $`s`$ give different first directions and different last directions. Two equal last displacements would give a closed word as above. So each list has $`q-1`$ distinct entries and $`\mathcal H=0`$. If $`R=0`$ or $`V=0`$ all entries are zero. Therefore $`\mathcal H=0`$ holds as a function on all $`(U,V,M,R)\in F^4`$, and every coefficient of its reduced polynomial vanishes.

## 2. Extracting a point exponent

Write $`g_y(x)=\sum_{n=0}^{q-1}a_n(y)x^n`$. Terms with $`a_n`$ constant can be absorbed in the last point coordinate, and $`a_0`$ in the last line coordinate. We delete them. A Frobenius map on the last coordinates of both sides rotates the digits of all exponents $`n`$ and preserves the graph up to isomorphism.

For an exponent $`N`$ call $`K`$ *admissible* if its digits satisfy

```math
\max(0,2N_i-2d)\le K_i\le\min(2N_i,2d).
\tag{2}
```

Then $`2N-K`$ has the digits $`2N_i-K_i\in[0,2d]`$. If $`j+k=K`$ with $`\binom Nj\binom Nk\ne0`$, no carry occurs in this sum. At the lowest carry one would have $`j_i+k_i=K_i+p\gt2N_i`$.

We use two choices of $`N`$.

* **Digit sum.** $`N`$ has the largest digit sum among the remaining exponents, and is the largest such integer. In the reduced coefficient of $`U^{2N-K}V^K`$ the digit sums of the two exponents add to twice that of $`N`$. Carries, including those from $`X^q=X`$, only lower the digit sum. So both factors have the maximal digit sum, their exponents add to $`2N`$, and both are $`N`$.
* **Ordinary order.** $`N`$ is the largest remaining exponent. The total degree $`2N`$ forces both factors to be $`N`$ with no reduction. Here one may use any $`K`$ with $`0\le K\le q-1`$ and $`0\le2N-K\le q-1`$, admissible or not.

In either case put $`a=a_N`$. The coefficient of $`U^{2N-K}V^K`$ in $`\mathcal H=0`$ is

```math
\sum_{\substack{j+k=K\\j,k\ge1}}\binom Nj\binom Nk\,\mathcal B(E_j,E_k)=0,
\qquad
\sum_{\substack{j+k=K\\j,k\ge1}}\binom Nj\binom Nk\,\mathcal B(J_j,J_k)=0,
\tag{3}
```

with the lists

```math
\begin{aligned}
E_j(s)&=\tau^j\big(a(M+Rs)-a(M+Rt)\big)+a(M+Rt)-a(M),
\\ J_j(s)&=(2s)^{-j}\big(a(M+Rs)-a(M-Rs)\big).
\end{aligned}
```

**The sum of $`a`$.** If $`N`$ has digit sum at least two then $`\sum_{y}a(y)=0`$. Indeed summing (1) over $`y`$ shows that $`\sum_yg_y`$ is additive up to a constant, and additive functions are combinations of the powers $`x^{P_i}`$ by degree and dimension. The digit sum choice always has digit sum at least two, since otherwise every $`g_y`$ would be additive up to a constant and (1) would be constant.

## 3. The leading exponent has a large digit

**Proposition 1.** Let $`N`$ be either choice above, with digit sum at least two. Then $`N`$ has a digit at least $`d+2`$, or at least two digits equal to $`d+1`$ or more.

*Proof.* Suppose not. If $`N`$ has a digit $`d+1`$, let $`i`$ be its position. Otherwise let $`i`$ be the position of any positive digit. Then $`K=2P_i`$ is admissible, and $`P_i+P_i`$ is its only split with nonzero weight. By (3), $`\mathcal H(E_{P_i})=\mathcal H(J_{P_i})=0`$. Take $`R=1`$ and apply the inverse of the Frobenius map $`z\mapsto z^{P_i}`$ to the values. The [two-moment lemma](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/MOMENTS.md) applies to the resulting function, whose sum is zero, and gives

```math
a(Y)=\big(\gamma+\alpha Y+\beta Y^2\big)^{P_i}.
\tag{4}
```

If all digits of $`N`$ are at most one, two of them are positive and either can serve as $`i`$. The spans of $`1,Y^{P_i},Y^{2P_i}`$ for the two positions meet in the constants, so $`a`$ is constant, which was excluded.

Otherwise take $`i`$ with $`N_i\ge2`$, still using the digit $`d+1`$ if present. Then $`K=4P_i`$ is admissible because $`p\ge5`$. Its splits have indices $`(P_i,3P_i)`$, $`(2P_i,2P_i)`$ and $`(3P_i,P_i)`$. We again apply inverse Frobenius, so that $`\tau^{P_i}`$ becomes $`\tau`$. For (4) the list $`E_{P_i}`$ becomes constant in $`s`$, because $`\tau s+(1-\tau)t=0`$ and $`\tau s^2+(1-\tau)t^2=-st=-C`$. A constant list pairs to zero with every list of length $`q-1`$ under $`\mathcal B`$. As $`\binom{N_i}2\ne0`$, the list for index two has $`\mathcal H=0`$. For the function $`Y`$ this list is

```math
W_s=(s-t)(\tau^2-\tau)=\frac C{s-t},
```

and for (4) it is $`(\alpha+2M\beta)W`$ plus $`\beta`$ times a list that does not depend on $`M`$. We compute $`\mathcal H(W)`$. The sum of $`W`$ is zero by $`s\mapsto-s`$. Let $`b^2=C`$ in the quadratic extension, so $`b^q=-b`$. The logarithmic derivative of $`X^q-X`$ and its derivative give

```math
\sum_{s\in F}\frac1{s-b}=-\frac1{2b},\qquad
\sum_{s\in F}\frac1{(s-b)^2}=\frac1{4C},\qquad
\sum_{s\in F}\frac1{s^2-C}=-\frac1{2C}.
```

Since $`W_s=Cs/(s^2-C)=\tfrac C2\big((s-b)^{-1}+(s+b)^{-1}\big)`$, we get

```math
\mathcal H(W)=\frac{C^2}4\left(\frac2{4C}-\frac2{2C}\right)=-\frac C8\ne0 .
```

The coefficient of $`M^2`$ in the identity is $`4\beta^2\mathcal H(W)`$, so $`\beta=0`$. Then $`\alpha^2\mathcal H(W)=0`$, so $`\alpha=0`$ and $`a`$ is constant, a contradiction. $`\square`$

Apply Proposition 1 to the digit sum choice. It gives an exponent with a digit greater than $`d`$. Rotate all exponents so that this digit becomes the highest. **From now on $`N`$ is the largest remaining exponent in the ordinary order after this rotation.** Its top digit is greater than $`d`$, so $`N\gt L`$. Its digit sum is at least three. Thus Proposition 1 applies to it as well, $`a=a_N`$ is not constant, and $`\sum_ya(y)=0`$.

## 4. The leading direction exponent

Let $`D\ge1`$ be the degree of the reduced polynomial $`a(Y)`$. Since $`\sum_ya(y)=0`$ we have $`D\lt q-1`$.

**Proposition 2.** $`D\gt L`$.

*Proof.* Suppose $`D\le L`$. Let $`P=p^h`$ be the largest power of $`p`$ dividing every positive exponent of $`a`$. Then $`a(M+R)-a(M)`$ has no positive power of $`R`$ below $`R^P`$, and the coefficient of $`R^P`$ is a nonzero polynomial in $`M`$ of degree below $`q`$. Fix $`M`$ where it is nonzero. For admissible $`K`$ the first identity in (3) is a polynomial in $`R`$ of degree at most $`2D\le q-1`$ vanishing on $`F`$. Its coefficient of $`R^{2P}`$ is zero. This is the same identity for $`a(Y)=Y^P`$, $`M=0`$, $`R=1`$, up to a nonzero factor. Inverse Frobenius replaces $`Y^P`$ by $`Y`$ and rotates the digits of the indices of $`\tau`$. Relabel the digits of $`N`$ and $`K`$ accordingly in this proof. Condition (2) is preserved.

For the function $`Y`$ the entries of $`E_j`$ are $`(s-t)(\tau^j-\tau)`$. They sum to zero under $`s\mapsto-s`$. Put

```math
b_j=\binom Nj\binom N{K-j},\qquad B(X)=\sum_{j=0}^Kb_jX^j=\prod_iB_{N_i,K_i}(X^{P_i}),\qquad
B_{n,k}(X)=\sum_r\binom nr\binom n{k-r}X^r .
```

There is a digit $`N_i\gt d`$. For it $`2N_i-p\lt K_i\lt p`$, so $`B_{N_i,K_i}(1)=\binom{2N_i}{K_i}=0`$ and $`B(1)=0`$. By symmetry of the coefficients also $`B'(1)=\tfrac K2B(1)=0`$. Summing over all $`0\le j\le K`$ gives $`-2\tau B(\tau)`$. We remove $`j=0,K`$ and use $`(s-t)^2\tau(1-\tau)=-C`$. The identity becomes

```math
0=\sum_{s\ne0}\left(\frac{B(\tau)}{1-\tau}+b_0(\tau^{K-1}-1)\right).
\tag{5}
```

For $`1\le j\le q-2`$ we have $`\sum_{s\ne0}\tau^j=-1+(-1)^j\binom Lj`$, by formula (7) below with $`e=0`$.

*Smallest digits.* Take $`K_i=l_i=\max(0,2N_i-2d)`$. For $`n\gt d`$ and $`l=2n-2d`$ consecutive ratios give $`B_{n,l}(X)=\binom nl(1-X)^l`$. Hence $`B(X)=b_0(1-X)^K`$ with $`b_0\ne0`$. The list of values $`\tau`$ is symmetric under $`\tau\mapsto1-\tau`$, exchanging $`s`$ and $`t`$. As $`K`$ is even, (5) becomes

```math
1+2\binom L{K-1}=0 .
```

The binomial is nonzero and every digit of $`L`$ is $`d`$. If $`l_0=0`$ the units digit of $`K-1`$ would be $`p-1`$. So

```math
2\le l_0\le d+1,\qquad l_i\le d\quad(i\gt0).
\tag{6}
```

*Changing one digit.* Raise a single digit $`K_i`$ above $`N_i`$, keeping (2). Then $`b_0=0`$, and $`B(X)/(1-X)`$ is a polynomial vanishing at zero and one. Its coefficients are the partial sums of the $`b_j`$. By $`\sum_{r\ge j}(-1)^r\binom Lr=(-1)^j\binom{L-1}{j-1}`$ and $`1/L=-2`$, (5) gives

```math
0=\sum_jj\,b_j(-1)^j\binom Lj .
```

This sum is a product over the positions of $`F_{N_i,K_i}=\sum_r(-1)^r\binom dr\binom{N_i}r\binom{N_i}{K_i-r}`$, except that the units factor $`F^*`$ has an extra factor $`r`$ in each term. At the smallest digits these factors are $`\binom nl\binom{d+l}l`$ and $`d\binom nl\binom{d+l-1}{l-1}`$, respectively, and are nonzero by (6). A digit with $`l_i=0`$ gives one.

If some digit $`N_i\gt d`$ has $`i\gt0`$, change that one. Otherwise change the units digit, which is at least $`d+2`$ by Proposition 1. Write the chosen digit as $`n=d+r`$. Put $`P_n(X)=\sum_j(-1)^j\binom nj\binom djX^j`$. As functions of $`k`$, the factors $`F_{n,k}`$ and $`F^*_{n,k}`$ are the coefficients of $`X^k`$ in $`(1+X)^nP_n(X)`$ and $`(1+X)^nXP_n'(X)`$. The coefficient of $`Z^j`$ in $`P_n(Z-1)`$ is $`(-1)^j\binom nj\binom{n+d-j}{d-j}`$. It vanishes for $`j\lt r`$ but not for $`j=r`$. So the two polynomials vanish at $`-1`$ to order $`n+r`$ and $`n+r-1`$. By (6), $`2r\le d`$ in the first case and $`2r\le d+1`$ with $`r\ge2`$ in the second. The relevant order is therefore greater than $`n`$ and less than $`p`$.

If all the coefficients with $`n\lt k\lt p`$ vanished, the polynomial would be $`G_1(X)+X^pG_2(X)`$ with both degrees at most $`n`$. As $`X^p=(1+X)^p-1`$, the polynomial $`G_1-G_2`$ would vanish at $`-1`$ to order greater than $`n`$ and hence be zero. Then the order would be at least $`p`$. This is a contradiction. So some choice $`n\lt k\lt p`$, which satisfies (2), makes the product nonzero. $`\square`$

## 5. Identities for the pair

We have found exponents with $`N\gt L`$ having top digit greater than $`d`$, and $`L\lt D\lt q-1`$. Take integers $`K`$ and even $`H`$ with

```math
2N-(q-1)\le K\le q-1,\qquad 2D-(q-1)\le H\le q-1,\qquad K\ge1,\ H\ge2 .
```

In (3) take the coefficient of $`M^{2D-H}R^H`$. Its total degree $`2D`$ forces two copies of $`Y^D`$, without reduction. After removing the squares of the leading coefficients we obtain

```math
\sum_{\substack{j+k=K\\ r+l=H}}\binom Nj\binom Nk\binom Dr\binom Dl\,\mathcal B(X_{j,r},X_{k,l})=0,
\qquad j,k,r,l\ge1,
\tag{8}
```

for each of the two choices

```math
X_{j,r}=E_{j,r}(s)=t^r+\tau^j(s^r-t^r),\qquad
X_{j,r}=J_{j,r}(s)=(1-(-1)^r)\,2^{-j}s^{r-j}.
```

If $`K`$ and $`H`$ are chosen so that every split with nonzero weight is free of carries, (8) can be raised to a power of $`p`$. This rotates the digits of $`j,k,r,l,N,K,D,H`$ together and leaves the weights unchanged. No maximality is needed after the rotation.

**The first family.** Put $`u=s^2/C`$, so $`\tau=1/(1-u)`$, and $`I(j,e)=\sum_{s\ne0}\tau^ju^e`$. For $`0\le j\le q-1`$ and $`0\le e\lt L`$

```math
I(j,e)=(-1)^j\left(\binom{L+e}j-\binom ej\right)-[e=0],\qquad I(j,e+L)=-I(j,e).
\tag{7}
```

Indeed a value $`v\ne0,1`$ of $`\tau`$ occurs $`1-(1-1/v)^L`$ times, as $`u=1-1/v`$ must be a nonsquare. Expand $`v^j(1-1/v)^e`$ and the same expression with $`e+L`$ in powers of $`v`$. Summing over $`v\ne0`$ selects the exponent zero with the factor $`-1`$. For $`j=q-1`$ the two extra terms of index zero cancel. Removing $`v=1`$ gives the last term.

**The second family.** The product sum $`\sum_sJ_{j,r}J_{k,l}`$ vanishes unless $`r,l`$ are odd and $`H=K`$. The two single sums vanish unless $`r=j`$ and $`l=k`$, in which case their product cancels the product sum. So up to the factor $`-4/2^K`$ the pairing is

```math
[r\ \mathrm{odd}]\,[H=K]\,[r\ne j].
\tag{9}
```

The [next page](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/CASES.md) uses (8) to exclude every pair $`N,D`$.

# Adjacent quinary and septenary completions

There are infinitely many consecutive pairs $n,n+1$ in which **both** integers have all digits at most 2 in base 5 and at most 3 in base 7. The pairs can be taken with both ternary expansions beginning with a 1 followed by at least $\tfrac12\log_3\log n-O(1)$ zeros. One member of each pair also has an allowed ternary units digit. This gives simultaneous control at both ends of the expansion in the third prime. The intervening ternary digits are unrestricted.

## A complete difference interval with two exceptions

For $p=5,7$ and $i\ge2$, let $D_p(i)$ be the integers $u$ for which both $u$ and $u+1$ have only allowed digits in $i$ positions. The units digit of $u$ ranges from 0 to $(p-3)/2$ and the other digits range from 0 to $(p-1)/2$. Its maximum is $U_p(i)=(p^i-3)/2$.

Put $P=5^i$ and $Q=7^j$, where $i,j\ge2$, $P/5\le Q$ and $Q/7\le P$. Then $D_5(i)-D_7(j)$ contains all integers of $[-U_7(j),U_5(i)]$ except the two at distance 4 from an endpoint.

The small power gap used in the proof has a short exact certificate. For $a,b\ge2$,

```math
\lvert5^a-7^b\rvert\ge24 .
```

For $M=9\cdot43\cdot49=18963$, both $5^{44}\equiv5^2$ and $7^{44}\equiv7^2\pmod M$. With both exponents between 2 and 43 inclusive, the possible even differences between $-22$ and 22 modulo $43\cdot49$ are only $-16,16$. Modulo $9\cdot43$ the possible even differences in the same interval are $-20,-18,-12,-8,-6,-2,0,4,18,22$. The lists are disjoint. Multiplication preserves the two recurrences from exponent 2 onward, so this checks all exponents. The [integer-only verifier](check_pair_windows.py) enumerates all 42 by 42 exponent residues for the combined modulus.

Reflect $D_7(j)$ about the midpoint of its hull. It suffices to show that the sums of our two digit sets fill $[0,T]$ except for $4,T-4$, with $T=U_5(i)+U_7(j)$. After using all weights 1, 5 and 7, the sums are those of a number from $[0,3]$, zero to two copies of 5, and zero to three copies of 7. Direct addition gives precisely $`[0,34]\setminus\{4,30\}`$.

Add the remaining place values in increasing order. Just before a new distinct value $w$ is added, let $P',Q'$ be the first powers in their respective bases still unused, counting the first omitted power if a base is exhausted. The comparability hypotheses ensure the other power is at least $w$. The total so far is $T'=(P'+Q')/2-3$. Since both powers now have exponent at least two, the certificate gives $T'-w=\lvert P'-Q'\rvert/2-3\ge9$. Thus the interval $[5,T'-5]$ and its shift by $w$ overlap or are adjacent as integer intervals. The translated sums extend the central interval to $[5,T'+w-5]$. The first four and last four integers remain covered by reflection, while 4 and its reflection cannot be formed because every new weight is at least 25. Further copies of $w$ only increase the available overlap. This proves the difference statement by induction.

## Forcing a pair just above three nearly equal powers

For integers $u,v$ and $R\ge100(1+\lvert u-v\rvert)$ there are $m,m+1$ such that both $m-u,m+1-u$ are base-5 good and both $m-v,m+1-v$ are base-7 good, with all four increments in $[R,CR]$ for an absolute constant $C$.

Choose powers $P=5^i,Q=7^j$, both at least $R$ and at most $C_0 R$, for which $1\le P/Q\le 11/10$. Such a constant $C_0$ exists since irrational rotation by $\log_7 5$ visits every fixed open arc with bounded gaps. Indeed the inverse iterates of the arc cover the circle by density, and compactness gives a finite subcover. Start the search at the first power of 5 above $2R$, using the lower power of 7 for $Q$. The selected powers have exponents at least two. We look for a common point in $u+P+D_5(i)$ and $v+Q+D_7(j)$. The difference of the starts has absolute value at most $Q/10+R/100$. Both tail maxima are at least $(Q-3)/2$. Thus the required difference lies more than 4 from every endpoint of the difference interval. The preceding lemma supplies $m$; the defining property of each tail supplies $m+1$. Both increments stay between $R$ and $2C_0R$.

There are arbitrarily large $k$ for which $X=3^k$ has powers $U=5^a$ and $V=7^b$ within $O(X/\sqrt{k})$ of it. This follows by simultaneous Dirichlet approximation of $\log_5 3,\log_7 3$, exactly as in the [two-base window proof](two-base-windows.md). Set $u=U,v=V$ and take $R$ to be the ceiling of $100(1+\lvert U-X\rvert+\lvert V-X\rvert)$. The constructed pair is above $X$ and within $O(X/\sqrt{k})$ of it. The additions to $U$ and $V$ lie below their respective leading powers for large $k$, so both members satisfy the entire quinary and septenary restrictions. The increment above $X$ gives the asserted ternary prefix for both. Finally two consecutive integers cannot both have residue 2 modulo 3. This proves the claim about the ternary units digit. Proving a simultaneous condition throughout the middle would be necessary to settle [Graham’s conjecture](https://www.erdosproblems.com/376).

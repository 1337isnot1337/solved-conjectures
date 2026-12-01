# Propagating a finite residue cover to arbitrarily large integers

There are infinitely many integers with every base-5 and base-7 digit allowed, with their four lowest ternary digits all in $`\{0,1\}`$, and with a 1 followed by at least $\tfrac12\log_3\log n-O(1)$ zeros at the top of their ternary expansion. A second consequence is that **every** prescribed class modulo 9 occurs infinitely often among the two-base integers with that growing leading block.

The proof below gives a sufficient condition for any terminal modulus and any requested residue set. The present certificate does not give a bound uniform in the length of the ternary suffix.

## The covering condition

Let $A_p(i)$ contain all allowed $i$-digit integers in base $p$ with zero padding. For $P=5^i,Q=7^j$ the maximum of $A_5(i)+A_7(j)$ is $T=(P+Q)/2-1$. Fix a positive modulus $m$ and a nonempty residue set $E$. Call an integer $s$ covered if for every shift $u$ there exist $x\in A_5(i),y\in A_7(j)$ with $x+y=s$ and $u+x\in E\pmod m$. Suppose that at a starting pair $(i_0,j_0)$ every integer in $[M,T-M]$ is covered, and

```math
\lvert5^a-7^b\rvert\ge4M\qquad(a\ge i_0,\ b\ge j_0).
```

Assume that the starting powers are the first omitted powers of a single increasing list of weights (with whole groups of equal weights included). Then the same cover holds at all larger comparable depths $i\ge i_0$, $j\ge j_0$ with $5^{i-1}\le7^j$ and $7^{j-1}\le5^i$. Indeed, merge the additional powers in ascending order. Before adding a new weight $w$, the smaller of the next two powers is $w$ even if one of the lists is exhausted, by comparability. The total $T'$ used so far satisfies $T'-w\ge2M-1$. Adding a quinary coin translates both the sum and the quinary residue by $w$. Adding a septenary coin translates only the sum. Coverage for every shift makes both operations preserve coverage. The old interval and its translate by $w$ therefore cover the new central interval without an integer gap. Further copies extend it in the same way.

Reflecting the septenary variable about $(Q-1)/2$ converts the result to a difference cover. Thus, if the two starts $u,v$ have difference more than $M$ inside both endpoints of the allowed difference range, the digit sets based at $u,v$ have a common integer of the desired residue. Specifically the sum target is $v-u+(Q-1)/2$, and the common integer is $u+x$.

## A certificate independent of the final height

Both certificates start at $(i_0,j_0)=(9,7)$, with $T=1388333$. This is the sorted prefix through weight $5^8=390625$. For $m=81$ take the sixteen residues with four allowed ternary digits. The computed central interval has $M=112143$. For $m=9$ take $`E=\{0\}`$, giving every individual residue by translation, with $M=112205$.

The verifier keeps one bitset per quinary residue $r$, whose set bits are attainable sums. It begins with sum and residue zero. For each coin, it takes the union of the old rows with their copies shifted in sum by the coin and in residue by its quinary contribution. At the end it takes, for each $u$, the union of rows with $r+u\in E$, then intersects these unions over $u$. This is exact integer arithmetic. [Reproducible certificate](check_suffix_cover.py)

For clarity, the bound for **all** later powers in the certificate has a finite independent justification. For $D\le10^{20}$ and $a,b\ge1$, if $\lvert5^a-7^b\rvert\le D$, then

```math
\max(5^a,7^b)\le520079D.
```

To see this, write $B=\max(a,b)$ and $\Gamma=a\log5-b\log7$. The two-logarithm bound of Laurent, Mignotte and Nesterenko, with degree one and heights $\log5,\log7$, gives

```math
\log|\Gamma|>-100\max\{21,\log(2B)+1\}^2.
```

Here the original coefficient is $24.34\log5\log7<100$ and $a/\log7+b/\log5<2B$. For $B\ge10^5$ the quantity on the right in absolute value is less than $B$, since $100(\log(2B)+1)^2/B$ decreases there and is already below one. But $\max(5^a,7^b)\ge5^B$ and the assumed gap gives $|\Gamma|\le2D/5^B<\exp(-B)$ in this range. Thus $B<10^5$. [Original two-logarithm bound, Corollary 2](https://doi.org/10.1006/jnth.1995.1141) · [Ddamulira and Luca, Theorem 3.6, with constants](https://pure.mpg.de/rest/items/item_3181483/component/file_3181484/content#page=7)

Put $c=215075$ and $d=260039$. The rational logarithm intervals in the verifier give $|\log_7 5-c/d|<1/(2\cdot10^5d)$. They follow by summing the first 72 positive terms of the series for $`2\mathop{\mathrm{arctanh}}((p-1)/(p+1))`$ and bounding its remainder by a geometric series. As $c,d$ are coprime and $0<a<d$, we have $|ac/d-b|\ge1/d$ and hence $|\Gamma|>1/(2d)$. The inequality $|\Gamma|\le D/\min(5^a,7^b)$ now proves the asserted power bound. Checking the remaining bounded lists of integer powers verifies the required gaps for both values of $M$.

## Returning to the ternary prefix

In the [translated-window argument](adjacent-completions.md), choose the same comparable tail powers, increasing the lower bound for the window scale to exceed $100(M+1)$ and the two starting powers $5^9,7^7$. This costs a constant for these fixed certificates. The required difference then has more than $M$ slack on both sides. The cover supplies one integer with the specified ternary suffix, after including the entire quinary starting point in the residue shift. A near coincidence of $3^k,5^a,7^b$ as in that argument controls the leading ternary digits. This proves both assertions at arbitrarily large scales. The size of a certificate as $m$ grows, and the positions between the two controlled blocks, are still open issues for the full conjecture.

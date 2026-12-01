# A power-law lower bound for the two complete bases 5 and 7

For all sufficiently large $X$, at least $X^{1/20000}$ positive integers up to $X$ have every base-5 digit at most 2 and every base-7 digit at most 3. The proof also gives this many choices up to a constant factor in a central translated tail problem of comparable size. At a positive proportion of quinary digit positions two different choices of higher digits can be completed while keeping room for the next choice.

Write $A_p(i)$ for the set of integers with $i$ allowed digits, padded with zeros. Its maximum is $(p^i-1)/2$. We use the elementary [interval lemma](two-base-windows.md) for the sum $A_5(i)+A_7(j)$, which fills its integer hull when $5^{i-1}\le7^j$ and $7^{j-1}\le5^i$. This also follows directly by reflecting the septenary summand in the difference form of that lemma.

## Cutoffs with separated later powers

Set $l=1.499$, $h=1.501$ and $\alpha=\log_7 5$. Call $i$ suitable if there is a $j$ with $P=5^i$, $Q=7^j$, $l\le Q/P\le h$, and

```math
|5^{i+d}-7^{j+e}|\ge14P\qquad(d,e\ge2).
```

The suitable indices have lower natural density greater than $1/2000$. Indeed the ratio condition alone has density $\log_7(h/l)$ by irrational rotation, and there is at most one choice of $j$. For $2\le d\le8$ every $r\in[l,h]$ satisfies $|5^d-r7^e|\ge14$ for $e\ge2$. Each range is finite since $l7^e\ge5^d+14$ suffices for all larger $e$. The [rational verifier](check_branching.py) checks all the smaller values.

If the inequality fails at a lag $d\ge9$, then $`\|(i+d)\alpha\|<16\cdot5^{-d}`$, with the norm denoting distance to the nearest integer. Indeed $7^{j+e}/5^{i+d}$ differs from one by less than $14\cdot5^{-d}$; apply $|\log(1+x)|\le2|x|$ and $\log7>7/4$. The upper density lost to these lags is at most $32\sum_{d\ge9}5^{-d}=40/5^9$. Here the infinite union requires justification.

By the lower bound for linear forms in two fixed logarithms there are constants $c,C>0$ such that $`\|n\alpha\|\ge c n^{-C}`$ for all $n\ge1$. Thus a bad lag for $1\le i\le T$ must have $d=O(\log T)$ for large $T$. If $d>T$, the inequalities would imply $c(2d)^{-C}<16\cdot5^{-d}$, which is impossible for large $d$. For $d\le T$ the bound follows on using $i+d\le2T$. [Baker and Wüstholz](https://doi.org/10.1515/crll.1993.442.19)

Uniformly over circle intervals $I$ and starting shifts $z$, the number of $1\le i\le T$ with $z+i\alpha\in I$ is at most $T|I|+O(T^{1-\gamma})$ for some $\gamma>0$. For a direct proof let $q$ be the largest convergent denominator at most $\sqrt T$. The fixed-logarithm bound implies that the next denominator is $O(q^C)$, so $q\gg T^{1/(2C)}$. In each block of $q$ indices the points are within $1/q$ of a translated grid of spacing $1/q$ and hence at most $q|I|+4$ lie in $I$. The final block costs at most $q$. This proves the stated error for some $\gamma>0$. Summing it over $O(\log T)$ lags gives $o(T)$. Finally $\log_7(h/l)\ge(h-l)/(2h)$ and $(h-l)/(2h)-40/5^9>1/2000$.

## Two choices in a central interval

Fix a suitable cutoff with $P\ge100$. The lower digits have total capacity $T_0=(P+Q)/2-1$. Define their central interval to be $[P/20,T_0-P/20]$. Starting with these lower digits, expose the next two quinary and next two septenary places. Their separate contributions are $aP+bQ$ with $a\in A_5(2)$ and $b\in A_7(2)$. Including the lower digits, the new total capacity is $T_1=(25P+49Q)/2-1$.

For **every** real $s\in[3P,T_1-3P]$ there are at least two distinct pairs $(a,b)$ for which $s-aP-bQ$ lies in the lower central interval. At $Q/P=3/2$ the doubled normalized heads $2a+3b$ fill all of $[0,96]\cap\mathbb Z$ except $1,95$, by the finite digit lists. Put $z=s/P$. The interval $[z-1.15,z-0.10]$ lies inside $[1,47]$ and has length $1.05$, so it contains at least two half-integers arising from different heads. For the actual ratio, each head moves by at most $24/1000$. Each resulting normalized remainder lies between $0.076$ and $1.174$. These bounds lie inside the lower central interval divided by $P$, since $P\ge100$ and $Q/P\ge1.499$.

Now extend to any larger comparable cutoffs containing these four new places. If $T'$ is the total just before a new distinct weight $w$, then $T'-w=|P'-Q'|/2-1$, where $P',Q'$ are the first unused quinary and septenary powers, including a first omitted power if necessary. Comparability makes the smaller of the two equal to $w$. Both powers are at least their respective cutoffs times $5^2,7^2$, so suitability gives $T'-w\ge7P-1\ge6P$. The interval $[3P,T'-3P]$ and its translate by $w$ overlap. Hence all of $[3P,T'+w-3P]$ still has two higher-digit choices leaving the lower remainder in $[P/20,T_0-P/20]$. This persists for every copy of the weight. In particular adjoining higher digits never requires changing the digits of the two possible lower blocks once they are chosen. For an integer $s$ all remainders are integers.

## Iteration and return to the integers

Take large comparable outer cutoffs $`P_*=5^a,Q_*=7^b`$ with $`P_*\le Q_*<7P_*`$. Put $`T_*=(P_*+Q_*)/2-1`$. Among the suitable $i\le a-4$ with $5^i\ge100$, greedily select indices in increasing order at mutual spacings of at least three. One selection rules out at most the next two integer indices. For all large $a$ this yields at least $a/6000-O(1)$ selections, by the strict lower density bound. If $P,P'$ are consecutive selected quinary powers, then $P'/P\ge125$ and the septenary ratio is at least $125l/h>49$. Each successive parent contains the four required higher places of its child. The outermost pair has this property as well because of the four-index margin and $`Q_*\ge P_*`$.

Start with any integer $`s\in[P_*/20,T_*-P_*/20]`$. At every step the parent's central interval is contained in the interval trimmed by $3P$ at the child's scale, since $P'/20\ge3P$. The two-choice lemma gives two different higher-digit pairs reducing to the child's central interval. Continuing independently at each node gives at least $2^{a/6000-O(1)}$ distinct complete higher-digit pairs. At the smallest cutoff, comparability and the exact integer interval lemma complete every residual. Two branches that choose different higher digits yield different full representations by uniqueness of the base expansions. Thus this bound holds for representations of *every* such $s$ as $x+y$ with $x\in A_5(a)$ and $y\in A_7(b)$.

For $`P_*`$ the largest power of 5 at most $X$, take $`Q_*`$ the least power of 7 at least $`P_*`$. The integer $`s=(Q_*-1)/2`$ is in the required central interval. In every representation, $`x=(Q_*-1)/2-y`$ has all septenary digits allowed by reflection and already has all quinary digits allowed. Different representations give different $x\le X$. Discarding zero and using $\log_5(2)/6000>1/20000$ proves the claimed power lower bound. The argument does not make every ternary digit of these integers admissible.

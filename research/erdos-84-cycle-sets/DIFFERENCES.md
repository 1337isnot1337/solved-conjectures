# How many positive difference sets can an interval support?

For $`A\subseteq\mathbb Z`$ let $`\Delta(A)=\{x-y:x,y\in A,\ x>y\}`$. Write $`d(m)`$ for the number of distinct sets $`\Delta(A)`$ from subsets of an interval of $`m`$ integers.

**Theorem.** As asked in [Botsford, *A lower bound for the number of cycle spectra of graphs*, Section 16, p. 23](https://zenodo.org/records/22966207/files/bound_paper.pdf#page=23),

```math
                       d(m)=\Theta(2^{m/2}).
```

In his graph formulation this counts the spectra of a path on $`m`$ vertices with an additional vertex joined to any subset of the path. Every cycle uses exactly two edges at the additional vertex and the path between their other ends. Its length is a positive difference plus two.

The lower bound follows by taking zero and an arbitrary subset of the upper half of $`\{0,\ldots,m-1\}`$. The differences at least $`\lceil m/2\rceil`$ recover the arbitrary subset. For the upper bound normalize the endpoints of a nonsingleton set to be $`0,n`$, and count the resulting distinct difference sets by $`O(2^{n/2})`$. Summing this geometric bound for $`n\lt m`$ and adding the empty difference set suffices.

## 1. Stability with an exponential error

Fix $`\delta=1/100`$. For each difference set with endpoints $`0,n`$ choose one representation $`A`$. Put $`D=\Delta(A)`$. All but $`O(2^{(1/2-\rho)n})`$ of the distinct sets, for some absolute $`\rho>0`$, have one of the following descriptions.

* **Interval.** After reflecting if necessary, every point of $`A`$ except 0 lies in $`[(1/2-\delta)n,n]`$. Also $`D`$ contains every positive integer at most $`(1/2-\delta)n`$.
* **Parity.** The set $`A`$ lies in one parity class except for one point $`x`$ of the other parity, with $`\min(x,n-x)\le\delta n`$. Also $`D`$ contains every positive even integer at most $`(1-\delta)n`$.

Here and below, a real bound on an integer is interpreted literally. All the estimates allow an absolute rounding error in counts of positions.

### The large containers

Suppose the assertion fails. There is then a sequence with at least $`2^{n/2-o(n)}`$ exceptional outputs. Apply the [two-copy container argument](BOUNDARY.md#2-two-counting-tools) to the independent set consisting of $`A`$ and the missing differences $`[1,n]\setminus D`$. Passing to one of the $`2^{o(n)}`$ containers gives sets $`P_0\subseteq[0,n]`$ and $`B_0\subseteq[1,n]`$ with

```math
 A\subseteq P_0,\quad [1,n]\setminus D\subseteq B_0,\qquad
 \#\{(a,b):a,b\in P_0,\ a-b\in B_0\}=o(n^2).
```

The count in this container is still at least $`2^{n/2-o(n)}`$. Since either the input or the missing differences determine an output, both container sets have size at least $`n/2-o(n)`$.

Use [Green's arithmetic removal lemma, stated as Theorem 1 by Král’, Serra and Vena](https://arxiv.org/pdf/0804.4847#page=1), on $`P_0,-P_0,-B_0`$ in the cyclic group of order $`3n+1`$. There is no wraparound in the equation. After deleting $`o(n)`$ entries from each, intersect the two surviving copies of the first set after undoing the sign. We have $`P\subseteq P_0`$ and $`B\subseteq B_0`$ losing $`o(n)`$ entries, with $`\Delta(P)\cap B=\varnothing`$. Since $`|\Delta(P)|\ge |P|-1`$, both $`|P|,|B|`$ are $`n/2+o(n)`$, and

```math
                         |P-P|=2|P|+o(n).
```

We give the short inverse argument. Translate $`P`$ to minimum zero and divide by the gcd of the differences. Denote the resulting set by $`T`$, put $`b=\max T`$, and project $`T`$ modulo $`b`$ to $`R`$. Thus $`|R|=|T|-1`$. The set $`T-T`$ contains $`T`$ and $`T-b`$, whose union has size $`2|T|-1`$ and projects to $`R`$. Hence $`|R-R|\le |R|+o(n)<3|R|/2`$ for large $`n`$. For each $`d\in R-R`$, the intersection $`R\cap(R+d)`$ has size at least $`2|R|-|R-R|>|R|/2`$, by intersecting two translates of $`R`$ inside $`R-R`$. It follows that $`R-R`$ is closed under subtraction, since for two such differences the intersections in $`R`$ overlap. It is therefore the full cyclic group by the gcd normalization. Thus $`b=|T|+o(n)`$.

It follows that before normalization $`P`$ is contained in an arithmetic progression $`Q\subseteq[0,n]`$ of size $`n/2+o(n)`$, whose step is necessarily one or two. There are $`o(n)`$ possible input positions outside $`Q`$, since $`P_0\setminus P`$ is that small. Fix the actual outlier set $`F=A\setminus Q`$ at a cost of $`2^{o(n)}`$ choices. We still have at least $`2^{n/2-o(n)}`$ distinct exceptional outputs.

### What a large family forces

Use independent fair bits on $`Q`$ to count all choices of $`A\cap Q`$, keeping $`F`$ fixed. A prescribed difference with at least $`\alpha n`$ pairs in $`Q`$ is missing with probability at most $`(3/4)^{\alpha n/2}`$. Indeed the pairs form paths of maximum degree two along that difference and contain a matching of at least half their number. A union bound over the differences shows that with exponentially few exceptions the saturation in the relevant description holds. For step one all lengths up to $`(1/2-\delta)n`$ have linearly many pairs. For step two this holds for the even lengths up to $`(1-\delta)n`$. We can discard those exceptional inputs at negligible cost.

There is a second useful consequence of the two counts. If $`J`$ is a set of $`\Omega(n)`$ distinct positive differences, with two distinct positions of $`Q`$ assigned to each $`d\in J`$ such that

1. all $`2|J|`$ positions are different, and
2. inclusion of **either** assigned position in the input forces $`d\in D`$ using a point of $`F`$,

then the large count is impossible provided $`J`$ consists of positions where the output has to be free. More precisely we need $`|J\setminus B_0|=o(n)`$. For independent input bits the fraction of pairs with at least one present is at least $`5/8`$ except with probability $`\exp(-\Omega(n))`$ by the binomial tail bound with mean fraction $`3/4`$. Thus $`|D\cap J|\ge 5|J|/8`$ except for exponentially few inputs. On the output side the free bits of $`D`$ on $`B_0`$ would have to realize that threshold with fair bits of mean $`1/2`$ on $`J\cap B_0`$, again exponentially unlikely. Since both the input and output have only $`n/2+o(n)`$ available bits, neither group can account for the required count.

For step one the set $`B_0`$ contains all but $`o(n)`$ differences in the upper half. Indeed $`\Delta(P)`$ is disjoint from $`B`$, is contained in $`[1,|Q|-1]`$ and fills that interval up to $`o(n)`$ holes. For step two the same conclusion holds for the **odd** differences since $`\Delta(P)`$ fills the evens up to $`o(n)`$ holes.

### Step one

The interval $`Q`$ must have an endpoint within $`o(n)`$ of an endpoint of $`[0,n]`$. Otherwise, on a subsequence, the largest $`\alpha n`$ distances for some $`\alpha>0`$ can only come from $`F`$ alone, and those outputs are fixed on $`\alpha n-o(n)`$ of the free bits. Reflect so that $`Q`$ has right endpoint $`n-o(n)`$. Its left endpoint is $`n/2+o(n)`$, so $`0\in F`$.

If $`A`$ contains a second position $`0\lt y<(1/2-\delta)n`$, this is also in the fixed $`F`$. For every integer $`d`$ between $`(1/2+\delta/4)n`$ and $`(1/2+\delta/2)n`$ the positions $`d,d+y`$ belong to $`Q`$ for large $`n`$. Either position forces difference $`d`$ using $`0`$ or $`y`$. Take disjoint pairs from at least half these distances by the path matching bound. This gives the impossible set $`J`$ above. Thus we are in the interval description.

### Step two

The progression $`Q`$ covers one parity class except for $`o(n)`$ positions at the ends. Opposite-parity points all belong to $`F`$. If there are none, all odd differences are missing. If there is just one at distance greater than $`\delta n`$ from each endpoint, the largest $`\delta n/2-O(1)`$ odd differences are missing. In both cases too many free bits are fixed.

If there are two such opposite-parity points $`x,y`$, choose for each a direction toward a farther endpoint. For all odd $`d`$ in $`[n/8,n/4]`$ the two positions reached by moving $`d`$ steps belong to $`Q`$. They coincide for at most one $`d`$. Each position occurs in at most two pairs as $`d`$ varies, so a greedy selection gives linearly many disjoint pairs. These give the impossible $`J`$. The remaining case is exactly the parity description. This completes the stability proof.

## 2. Counting the interval case without a polynomial loss

Set $`m=\lfloor n/2\rfloor`$ and $`b=\min(A\setminus\{0\})`$ after reflection. If $`b\ge m`$, there are at most $`2^{n-m+1}`$ inputs altogether. Otherwise write $`p=m-b\ge1`$. We have $`p\le\delta n`$. Define

```math
 M=m-5p,\qquad L=n+1-2M.
```

Thus $`L=10p+1`$ or $`10p+2`$, and $`M\ge L`$ for all sufficiently large $`n`$. We first pay for inputs missing some difference $`1\le d\lt M`$. In the interval $`[b,n]`$ of size $`\ell=n-b+1`$ there are $`\ell-d`$ pairs at distance $`d`$. The matching bound shows that the number of such inputs is at most

```math
 \sum_{1\le d\lt M}2^\ell(3/4)^{(\ell-d)/2}
   \ll 2^{m+p}(3/4)^{3p}
   = O(2^{m-\Omega(p)}),
```

because $`\ell-M\ge6p`$ and $`2(3/4)^3<1`$.

Otherwise all differences below $`M`$ are present. Write

```math
 A=\{0\}\cup(M+X)\cup V\cup(2M+U),
 \qquad X,U\subseteq I_L,\quad V\subseteq[M+L,2M-1],
```

where $`I_L=\{0,\ldots,L-1\}`$. The differences at least $`M+L`$ are precisely $`V\cup(2M+U)`$. In $`[M,M+L)`$ they are

```math
 M+\big(X\cup((U-X)\cap I_L)\big).
```

Indeed the latter differences arise from zero and a window point, or from a header point and a window point. This is the plain boundary decomposition in [Botsford, Section 10](https://zenodo.org/records/22966207). The output in parentheses uses only plain sources and has a representation with source $`b-M=4p\le L/2-p`$. By [the strict boundary estimate (8)](BOUNDARY.md#4-removing-the-outer-positions) there are at most

```math
 2^{M-L} O(2^{3L/2-2\gamma p})=O(2^{n/2-2\gamma p})
```

possibilities for $`D`$. Both bounds sum geometrically over $`p`$.

## 3. Counting the parity case

Fix the parity class and the exceptional point $`x`$. Let $`q=\min(x,n-x)`$. For each $`q`$ there are at most two choices of $`x`$. The remaining input lies in the opposite parity class of size $`n/2+O(1)`$.

We record a useful estimate for any real $`T`$ with $`0\le T\le n`$. The number of inputs for this $`x`$ missing some positive even difference at most $`n-T`$ is

```math
                         O(2^{n/2-cT}) \tag{1}
```

for some absolute $`c>0`$. Indeed the available pairs for even $`d`$ number at least $`(n-d)/2-O(1)`$. Use the matching estimate as before, then sum the geometric series over even $`d\le n-T`$.

Take $`T=q/2`$. Among the other outputs there are at most $`q/4+O(1)`$ undetermined even differences. The odd differences cannot exceed $`n-q`$ because they use $`x`$. Thus there are at most $`2^{n/2-q/4+O(1)}`$ such outputs. Summing this and (1) over $`q`$ proves the required bound.

Combining the stability estimate and the two counts proves the theorem. Exponential savings at each boundary keep the final factor bounded.

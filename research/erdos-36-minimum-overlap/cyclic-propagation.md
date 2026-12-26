# Ordinary distance exchanges through long maximizing runs in Erdős #36

**Partial theorem.** A [separate Codex review](https://github.com/1337isnot1337/solved-conjectures/issues/1278#issuecomment-8085745509) caught a boundary term in (4) and checked the proposed repair. The correction and two regression cases are included below. This was an internal review.

For a partition with opposite end colors, orient it with red on the left and blue on the right. If all negative maximizing shifts are isolated, nonnegative ordinary distance exchanges strictly lower the peak. The positive maximizing runs can have any length. The theorem below also treats some words with arbitrarily long runs of maxima on **both** signs.

The [two-sign argument](both-signs.md) gives a change of the cell means for isolated negative maxima. Its ordinary implementation has a span condition. Here every term is already an ordinary distance exchange on the original partition. The construction needs neither a rank assumption nor a preliminary weak move. It does require the specified orientation and the negative-side test below. We do not resolve finite attainment or determine the constant.

## A test on the negative maximizing runs

Use $`L=2n`$ unit cells numbered from zero to $`e=L-1`$, with red and blue indicators $`a,b`$ each of mass $`n`$ and zero off the board. Assume $`a_0=b_e=1`$. Write
```math
[u,v]_k=\sum_i u_i v_{i+k},\qquad C(k)=[a,b]_k,\qquad m=\max_k C(k).
```
A contact is an integer $`k`$ with $`C(k)=m`$. Zero is inactive. For a contact and for board indices $`j`$, respectively, put
```math
D_s(k)=2m-C(k-s)-C(k+s),\qquad
h_j=b_j+a_{e-j},\qquad g_j=2-h_j=a_j+b_{e-j}.
```

**Theorem.** At each negative contact $`k=-j`$, let $`r`$ be the distance to the nearer end of its run, so $`r`$ is the largest integer with $`C(k+i)=m`$ for $`|i|\le r`$. Suppose
```math
\begin{aligned}
2D_1(k)&>g_j &&(r=0),
\\ g_j&=0\quad\text{and}\quad D_{r+1}(k)>g_{j-r}+g_{j+r} &&(r\ge1).
\end{aligned}
\tag{1}
```
Then a nonnegative sum of the distance directions
```math
V_s(i)=\sum_{\substack{t=i\pm s\\0\le t\le e}}(a_t-a_i),\qquad 1\le s\le e,
```
added to $`a`$ gives a balanced profile in the unit box with peak strictly below $`m`$. Thus this partition cannot attain the limiting ratio by the continuous formulation. [Erdős, Problem 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://arxiv.org/abs/1609.08000) · [White, (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

Isolated negative contacts automatically pass since $`D_1\ge2`$. A negative run passes at all its members if $`g_j=0`$ throughout it. This says that the cells at its magnitudes are blue and their reflections are red. The first line of (1) also permits a pair of ties with $`g_j=1`$ at each end. The second line allows nonzero penalties at the ends of longer runs if the overlap drops far enough just beyond them.

## Circular differences and the first move

For a change $`v`$ supported on the board, define
```math
B_v(k)=[v,b]_k-[a,v]_k,\qquad A_v(k)=[v,v]_k,\qquad
Q(u,v)(k)=[u,v]_k+[v,u]_k .
```
The exact overlap change is $`B_v-A_v`$. Let
```math
T=V_e=\mathbf e_e-\mathbf e_0,\qquad
U_s=V_s+V_{L-s},\qquad W=pU_1+T .
```
Here $`\mathbf e_i`$ is a unit vector and $`p=5`$. We will also give a shorter choice with $`p=2`$ under an extra condition. On the board $`U_s`$ is the second difference of $`a`$ with cyclic indices. It is zero outside. Coincident distances have their coefficients added.

Let $`\Delta_s f(q)=f(q-s)+f(q+s)-2f(q)`$ on the full integer line. For $`s\le q\le e`$ we have
```math
\begin{aligned}
B_{U_s}(q)&=2\Delta_s C(q)+E_s(q),
\\ E_s(q)&=\sum_{i=0}^{s-1}\big(
 a_{L-s+i}b_{q+i}+b_{s-1-i}a_{e-q-i}
\\ &\qquad\qquad{}-a_i b_{q-s+i}-b_{e-i}a_{e-q+s-i}\big).
\end{aligned}
\tag{2}
```
Indeed using $`\Delta_s a,\Delta_s b`$ in the red and blue slots gives twice the second difference of $`C`$. Restoring cyclic indices inside the board adds the first two terms, from the left red and right blue edges. Removing the exterior values at $`-s+i`$ and $`e+s-i`$ subtracts the last two. The other edges have no partner at this lag. For $`B_{U_s}(-q)`$ interchange $`a,b`$ on the right, including in $`C`$. This works because interchanging the colors negates the cyclic direction and reverses the measured lag.

Since $`B_T(j)=-h_j`$ and $`B_T(-j)=g_j`$, (2) at $`s=1`$ gives at contacts
```math
\begin{aligned}
B_W(j)&=-2pD_1(j)-p h_{j-1}-h_j,
\\ B_W(-j)&=-2pD_1(-j)+(p+1)g_j .
\end{aligned}
\tag{3}
```
For a **positive** contact $`k=j`$, define its radius $`r`$ as the largest nonnegative integer with
```math
C(j+i)=m\quad (|i|\le r),\qquad
h_\ell=0\quad (j-r\le\ell\le j+r-1).
```
For a negative contact use the radius in (1). In either case $`1\le j-r\le j+r\le e`$ and $`r\le n-1`$. By (1) and (3) the slope is strictly negative for radius zero and zero for positive radius. In the negative radius-zero case use integrality and $`g_j\le2`$ to get $`2pD_1>(p+1)g_j`$ for either choice of $`p`$.

## The first surviving product

Fix a contact $`k=\pm j`$ of radius $`r\ge1`$. For $`1\le s\le r`$, abbreviate
```math
d=D_{s+1}(k),\qquad \ell=j-s,\qquad G=g_\ell+g_{j+s}.
```
For the negative sign we also need the left boundary term
```math
H=\begin{cases}
g_\ell & s=1,
\\ -b_1 a_\ell-a_{e-1}b_{e-\ell} & s\ge2.
\end{cases}
```
Then $`B_{U_s}(k)=0`$ and
```math
\begin{array}{c|cc}
 & Q(U_1,U_s)(k) & Q(T,U_s)(k)
\\ k=j & 2(d+h_{j-s-1}) & h_{j+s}
\\ k=-j & 2(d-G)+g_\ell-H & -G .
\end{array}
\tag{4}
```

To see this, apply (2) at magnitudes $`j-1,j,j+1`$. For the positive sign the three boundary sums are
```math
-h_{j-s-1},\quad 0,\quad 0.
```
In the two additions the only possible index above the solid block is $`j+s`$, with multipliers $`a_e=b_0=0`$. In the subtractions only $`j-s-1`$ can fall below the block, with multipliers $`a_0=b_e=1`$. For the negative sign the corresponding three sums after interchanging colors are
```math
H,\quad 0,\quad g_{j+s}.
```
Indeed $`g_u=0`$ throughout $`j-r+1\le u\le j+r-1`$ by (1) at the interior contacts. At $`q=j-1`$ and $`s=1`$ the two additions give $`g_\ell`$. For $`s\ge2`$ their indices $`q+i`$ are all in the zero block. The subtractions with $`i=0`$ vanish because $`b_0=a_e=0`$. Those with $`i=1`$ sample $`q-s+1=\ell`$ and give $`-b_1 a_\ell-a_{e-1}b_{e-\ell}`$. Every later subtraction samples the zero block. At $`q=j`$ only the subtractions with $`i=0`$ can reach outside the block, again with zero multipliers. At $`q=j+1`$ only the last additions can do so, with multipliers $`b_e=a_0=1`$.

The central slope now vanishes for either sign. In $`-\Delta_1 B_{U_s}(k)`$ the contribution from the overlap counts is $`2d`$ since every count at distance at most $`s`$ is maximal.

On the full line,
```math
\Delta_1 a=U_1+\mathbf e_{-1}-\mathbf e_e,\qquad
\Delta_1 b=-U_1+\mathbf e_L-\mathbf e_0 .
```
Consequently for $`v=U_s`$,
```math
Q(U_1,v)(k)=-\Delta_1 B_v(k)+v_{L-k}-v_{-k}-v_{k-1}+v_{e+k}.
```
The four corrections sum to $`v_{L-j}-v_{j-1}=h_{j-s-1}`$ on the positive side and $`v_{e-j}-v_j=-G`$ on the negative side. Also $`Q(T,v)(k)=v_{e-j}-v_j`$ for either sign. Substituting the cyclic differences gives (4).

The correction $`g_\ell-H`$ in (4) is nonnegative. It vanishes if $`s=1`$ or $`g_\ell=0`$, in particular whenever $`s\lt r`$. Both columns vanish for $`s\lt r`$. For $`s=r`$ we have
```math
Q(W,U_r)(k)>0 .
\tag{5}
```
On the positive side at least one of $`d,h_{j-r-1},h_{j+r}`$ is positive by maximality. On the negative side $`d-G\ge1`$ and $`G\le4`$, so $`Q(W,U_r)(k)\ge2p(d-G)-G>0`$. Also $`A_T(k)=0`$ since $`j\lt e`$. Thus at $`s=1`$,
```math
A_W(k)=\tfrac12 p^2 Q(U_1,U_1)(k)+p Q(T,U_1)(k).
```
This is zero for $`r>1`$ and strictly positive for $`r=1`$. In the negative case of radius one it is $`p^2(d-G)-pG\ge p(p-4)>0`$ for $`p=5`$.


For $`i,s\ge1`$ one further cancellation is
```math
Q(U_i,U_s)(k)=0\qquad (i+s\lt r).
\tag{6}
```
Indeed $`B_{U_s}`$ vanishes at $`k,k-i,k+i`$ by (2), since every required count is maximal and all the boundary terms vanish. In $`\Delta_i B_{U_s}(k)`$, replacing $`\Delta_i a,\Delta_i b`$ by $`U_i,-U_i`$ can only affect the strips $`[-i,i-1]`$ and $`[L-i,L+i-1]`$. At a positive lag the partners inside the board lie in $`[j-i,j+i-1]`$ or its reflection. At a negative lag they lie in $`[j-i,j+i]`$ or its reflection. On these intervals $`U_s`$ vanishes since every needed cell is in a constant block. This proves (6), as the replacement gives $`-Q(U_i,U_s)(k)`$.

## Combining the distances

Let $`R`$ be the largest radius and put
```math
v(t)=tW+\sum_{s=2}^R t^{2s+2} U_s .
\tag{7}
```
At contacts of radii zero and one the leading terms of the change are respectively $`tB_W(k)`$ and $`-t^2 A_W(k)`$. For $`r\ge2`$ the leading term is
```math
-t^{2r+3} Q(W,U_r)(k).
```
Indeed all linear terms through $`s=r`$ vanish, as do the earlier mixed terms with $`W`$. Products between two summands of the sum in (7) with $`i+s\lt r`$ vanish by (6). All others have degree at least $`2r+4`$. This proves strict descent at every contact.

**Shorter powers.** If $`g_j=0`$ throughout every negative run of length at least three, one may use $`p=2`$ and replace $`2s+2`$ by $`2s`$ in (7). Now $`G=0`$ for every use of (4) on the negative side. This permits the smaller coefficient in (5) and the square. Also (6) holds through $`i+s=r`$. For negative lags we now have constant blocks up to and including both endpoints. For positive lags the partner interval already ends at $`j+i-1`$ and every boundary term in (2) still vanishes. Thus the leading degree at $`r\ge2`$ is $`2r+1`$.

For either choice take
```math
t=\frac{1}{2L(L+11)(L+12)} .
```
All directions are balanced and point into the box. At any cell the sum of absolute coefficients of $`v(t)`$ is at most $`11+2R\le L+11`$, so the box holds. Since the entries of the linear functional $`B`$ have magnitude at most one, the sum of absolute coefficients of the overlap change at any lag is at most $`L(L+11)(L+12)`$. A leading negative integer coefficient dominates the later terms, which after division by its power of $`t`$ have magnitude at most $`1/2`$. At inactive integer lags the entire change is at most $`1/2`$ in magnitude and the initial slack is at least one. The new overlap interpolates affinely between integer lags. This proves the theorem.

## Examples and exact checks

Each word below passes the [endpoint test](end-depths.md) with all 15 red and 15 blue cells covered. Each has $`m=7`$.

* `100110101111111000000100011010` has contacts $`-6,1,6,\ldots,16`$. No single integer distance has negative slope at every contact. The shorter construction has radii $`1,2,3,2,1`$ at shifts 10 through 14. At shift 12 the change starts with $`-6t^7`$. Taking $`t=1/8`$ in $`tW+t^4U_2+t^6U_3`$ gives normalized peak $`751618963/1610612736\lt7/15`$ at 12.
* `101100101111111000000100001110` has contacts $`-5,-4,4,5,7,\ldots,16`$. The shorter construction at $`t=1/16`$ gives normalized peak $`1970324830617599/4222124650659840`$ at 12. Here distances 5, 6 and 7 also work separately to first order.

For both words the distance columns have rank 28. An integer normal to them takes the same nonzero value on both $`X,Y`$ of [the two-sign argument](both-signs.md), respectively $`-996`$ on the first word and $`11341805`$ on the second. Thus no affine mixture of those two changes lies in the distance span.

* `100011000111111101100000011010` has negative contacts at magnitudes $`2,3,4,6,7,9`$. At $`-3`$ the neighboring penalties are both one and $`D_2=3`$. The general choice $`p=5`$ gives leading change $`-15t^2`$ there. A positive contact at 10 also has radius one.
* `100001101000110011111111010000` has negative contacts at magnitudes 9 through 11 and positive contacts at 2 through 4, 6, 7 and 9. No single distance has strictly negative slopes at all these contacts. Replace each cell by $`q`$ copies. Affine interpolation of the original overlap, rescaled by $`q`$ in both coordinates, gives negative magnitudes $`[9q,11q]`$ and positive contacts $`[2q,4q]\cup[6q,7q]\cup\{9q\}`$ at integer lags. Every original maximizing pair supplies one for each copy at the scaled lag, so endpoint coverage persists. The new $`g_j`$ is the old one at $`\lfloor j/q\rfloor`$, hence vanishes throughout the negative interval. At $`-10q`$ the shorter construction has radius $`q`$ and leading degree $`2q+1`$ for $`q\ge2`$. This unbounded order concerns the displayed path only.

The [review of (4)](https://github.com/1337isnot1337/solved-conjectures/issues/1278#issuecomment-8085637677) identified the missing left boundary contribution in an earlier version. Two 26-cell regression cases test the exact coefficient at radius two. On `10000000111101001111101100` at $`-6`$ the swapped boundary sums are $`0,0,1`$ and the change in (7) is $`-23t^7-2t^{12}`$. On `10000011100110110001111010` at $`-4`$ the sums are $`-1,0,1`$ and the change is $`-28t^7-8t^{12}`$. In both cases $`g_\ell=1`$. Every cell of the second word is an endpoint of a maximizing pair.

Run `python3 -I -O -B check_cyclic_propagation.py` from this directory. The [verifier](check_cyclic_propagation.py) checks 34,656 contacts of all 17,577 balanced words with the stated end colors through 18 cells. It replays the full signed peak for all 17,305 passing words, including 52 with a negative run of at least three contacts. It also checks the examples, the span obstructions and sample dilations on both signs. These exact author checks are separate from mathematical review.

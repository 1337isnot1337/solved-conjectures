# Dense quasi-Sidon sets with few differences

**Theorem.** For every sufficiently large integer $`N`$ one can choose $`A_N\subset[1,N]\cap\mathbb Z`$ with
```math
|A_N|=(1+o(1))\sqrt N,\qquad
|A_N+A_N|=(1/2+o(1))N,\qquad
|A_N-A_N|=o(N).
```
The same conclusion holds with $`|A_N|=\lfloor\sqrt N\rfloor`$.

This gives a negative answer to the [density-scale triple-difference question, note 726521](https://lefttosolve.com/api/desk/board?problem=Erdos840.erdos_840&since=726520). Write $`\rho_A(d)=|\{(a,b)\in A^2:a-b=d\}|`$. For **every fixed** $`m\ge1`$ the sets above satisfy
```math
\sum_{d\ne0}\max(\rho_{A_N}(d)-m,0)=(1+o(1))N.
```
Indeed the sum lies between $`|A_N|(|A_N|-1)-m|A_N-A_N|`$ and $`|A_N|(|A_N|-1)`$. In particular the proposed conclusion for $`m=2`$ fails at $`c=1`$. This removes one possible route to an upper bound in [Erdős 840](https://www.erdosproblems.com/840). It does not determine the extremal constant.

[Ruzsa (1992)](https://doi.org/10.1007/BF00050906) already obtained almost maximal sumsets and small difference sets without the diameter requirement, with power savings in both errors. The extra condition here is that the ambient interval has length asymptotic to the **square** of the number of points. See [Jamar Johnson, Sections 1 and 3](https://doi.org/10.5281/zenodo.24760322) for the distinction and the attribution of the question to MBimrose.

## Idea

Use many labels with distinct unordered label sums. For each pair of different labels we give the two sets a private block of digits. In this block their graphs are a cyclic Sidon construction and its reflection. Their **sum** therefore decodes almost every pair, while their **difference** loses a factor close to two per digit from independent exchanges. All other labels need graphs that add injectively to each of these two and to one another. We build them by shifting the input digits around a cycle, omitting two consecutive links in a different place for each graph. The second omission handles an unknown carry.

Every block has to work for all label pairs. We first hold the number of labels fixed while making the digits large. Only then do we let the number of labels tend to infinity.

## Labels and coordinates

Let $`t+1`$ be a prime with $`t\ge4`$ and set $`L=t(t+1)`$. Choose $`t`$ labels $`h_i\in[0,L-1]`$ that are Sidon modulo $`L`$. Such labels are given by the [modular construction proved here](repeated-period.md#cyclic-set-and-its-extension) with $`p=t+1`$.

Take one block for each unordered pair of labels. Each block has $`k=2(t-2)`$ coordinates. Order the blocks arbitrarily and concatenate their coordinate lists, giving $`D=k\binom t2`$ coordinates in all. Within a block let $`j^-`$ denote the cyclic predecessor of $`j`$, so the first coordinate has the last as predecessor. **Only this subscript wraps within a block.** Ordinary integer carries run in the concatenated order, starting at the first coordinate.

For a large real scale $`H`$, choose distinct primes $`p_j\le H`$ with $`p_j/H\to1`$ as $`H\to\infty`$. This is possible by the prime number theorem with $`t`$ fixed. Put
```math
r_j=p_j-1,\qquad R=\prod_j r_j,\qquad P=\prod_j p_j,\qquad Q=RP.
```
The primes all exceed $`H/2`$, so none divides any $`r_j`$. Indeed $`r_j`$ is even and strictly below twice each prime. Thus $`R,p_1,\ldots,p_D`$ are pairwise coprime.

An input is a vector $`x`$ with digits $`0\le x_j\lt r_j`$. Identify it with
```math
X(x)=\sum_{j=1}^D x_j\prod_{a\lt j}r_a\in[0,R-1].
```
For each label $`i`$ define a function $`U_i(x)\in[0,Q-1]`$ by the Chinese remainder theorem,
```math
U_i(x)\equiv X(x)\pmod R,\qquad
U_i(x)\equiv F_{i,j}(x)\pmod{p_j}\quad(1\le j\le D).
```
Distinct inputs give distinct outputs even just modulo $`R`$.

### Choosing the graphs

Choose $`t`$ distinct positive integers $`a_i`$ such that $`a_i-a_l`$ divides $`a_l`$ whenever $`i\ne l`$. To increase the size of any such list, adjoin zero and then translate the list by a positive common multiple of all nonzero differences. This preserves the divisibilities. Start from the singleton $`\{1\}`$. The divisibility condition also holds between zero and any one positive entry.

Fix primitive roots $`g_j`$ modulo $`p_j`$. In the block belonging to $`i\lt l`$, set
```math
F_{i,j}(x)=g_j^{x_j},\qquad
F_{l,j}(x)=-g_j^{r_j-1-x_j}.
```
Call these the two special labels of the block. For each of the other $`t-2`$ labels $`v`$ allocate its own disjoint pair of consecutive positions in this block, using the first two positions for one label, the next two for another, and so on. Set $`F_{v,j}(x)=b_{v,j}x_{j^-}`$. Take $`b_{v,j}=0`$ at the two positions allocated to $`v`$ and $`b_{v,j}=a_v`$ elsewhere. In particular any two ordinary labels have different coefficients at every position. All graph values are taken modulo the corresponding $`p_j`$.

## Recovering two inputs from their sum

Fix different labels $`i,l`$. We claim that the set of residues
```math
\{U_i(x)+U_l(y)\bmod Q:x,y\text{ inputs}\}
```
has size $`(1-o(1))R^2`$ as $`H\to\infty`$ for fixed $`t`$. The coordinates modulo the primes provide all the graph sums. Modulo $`R`$ we observe digits $`z_j`$ with
```math
x_j+y_j+e_j=z_j+r_j e_{j+1},\qquad e_1=0,\qquad e_j\in\{0,1\}.
```
The final carry is discarded. We show injectivity on a set of input pairs of proportion $`1-o(1)`$ by decoding each block given its incoming carry. This also determines the outgoing carry.

**Two special labels.** Work from the beginning of the block and order the labels with the positive sign first. The known incoming carry determines $`s=x_j+y_j\bmod r_j`$. The graph sum at this position is
```math
g_j^{x_j}\big(1-g_j^{r_j-1-s}\big)\pmod{p_j}.
```
Except when $`s=r_j-1`$, this determines $`x_j`$ and then $`y_j`$ and the next carry. The exception has proportion $`1/r_j`$.

**One special and one ordinary label.** Call the special input $`x`$. At the ordinary label's two consecutive zero positions $`a,a+1`$, the graph sums determine $`x_a,x_{a+1}`$ directly, since each of the two special functions is injective. Exclude $`y_a=r_a-1`$, a proportion $`1/r_a`$. Then $`0\le y_a+e_a\le r_a-1`$. Even if $`e_a`$ is unknown, we have
```math
e_{a+1}=\mathbf{1}_{z_a\lt x_a}.
```
So we recover $`y_{a+1}`$ and its outgoing carry. At each later position the preceding ordinary digit is known, so the graph sum determines the special digit, and the ordinary digit and next carry follow. If $`a`$ is not first, resume at the beginning of this block using the given incoming carry and the now known last ordinary digit. Continue to $`a-1`$, then recover $`y_a`$ using $`e_a`$. If $`a`$ is first we already have $`e_a`$. The argument includes the case that $`a+1`$ is last.

**Two ordinary labels.** Process a position $`j`$ knowing $`e_j`$. Read the graph sum at its cyclic successor in the block. With $`r=r_j`$ and $`p`$ the prime at that successor, we know
```math
x_j+y_j\bmod r,\qquad a x_j+b y_j\bmod p
```
where $`a\ne b`$ and $`b/(a-b)`$ is an integer. The two moduli may differ. Let $`K`$ exceed every absolute quotient of this form among our fixed coefficients including zero. Keep only digits strictly more than
$`B=(K+2)(1+|p-r|)`$ away from both $`0`$ and $`r`$. This omits a proportion $`o(1)`$ because $`p/r\to1`$.

For a second retained digit pair giving the same observations, write changes as $`u,v`$. Then
```math
u+v=h r,\qquad h\in\{-1,0,1\},\qquad
u\equiv -\frac b{a-b} h(r-p)\pmod p
```
for sufficiently large primes. The representative on the right has absolute value less than $`B`$. Every other representative has absolute value at least $`p-K|r-p|\gt r-2B`$, impossible since $`|u|\lt r-2B`$. Therefore $`|u|\lt B`$. If $`h\ne0`$, then $`|v|\gt r-B`$, again impossible. So $`h=0`$ and $`u=v=0`$. This recovers the digits and the next carry.

For fixed $`t`$ only finitely many exceptions were removed, each of proportion tending to zero. This proves the claim.

## Why differences behave differently

For the same labels $`i\lt l`$, consider $`U_i(x)-U_l(y)`$ modulo $`Q`$. At each of the $`k`$ positions of their own block, just the unordered pair
```math
\{x_j,r_j-1-y_j\}
```
with repetitions allowed determines both the **integer** digit difference $`x_j-y_j`$ and the prime residue $`g_j^{x_j}+g_j^{r_j-1-y_j}`$. This is because the digit difference is the sum of the two displayed entries minus $`r_j-1`$. In particular all exchanges preserve the difference modulo $`R`$, regardless of borrowing. No other block uses any of these digits. Keeping the ordered digit pairs elsewhere, the number of possible differences modulo $`Q`$ is at most
```math
R^2\prod_{j\ \mathrm{in\ this\ block}}\frac{r_j+1}{2r_j}
=(2^{-k}+o(1))R^2.
```
Passing to integer differences of representatives in $`[0,Q-1]`$ costs a factor at most two for the **whole** product.

## The integer set and all interval lengths

For fixed $`t`$ and any sufficiently large integer $`N`$, take $`H=(N/L)^{1/(2D)}`$ and choose the $`D`$ largest primes at most $`H`$. Then $`LQ\le N`$ and $`LQ/N\to1`$. Put
```math
A=\{1+h_i+L U_i(x): 1\le i\le t,\ x\text{ an input}\}\subset[1,N].
```
The size is $`n=tR`$. Distinct unordered label pairs give disjoint sums by reduction modulo $`L`$. Counting only pairs of different labels for the lower bound and using the difference estimate for each ordered pair of different labels gives
```math
|A+A|\ge \binom t2 (1-o(1))R^2,\qquad
|A-A|\le tR^2+t(t-1)(2^{1-k}+o(1))R^2.
```
Here the first difference term allows *all* same-label input pairs. Also $`R/P\to1`$, so $`n/\sqrt N\to t/\sqrt L=\sqrt{t/(t+1)}`$.

Take $`t`$ to infinity through primes minus one sufficiently slowly. Explicitly, for each successive $`t`$ choose a strictly increasing threshold beyond which the errors in $`n/\sqrt N`$ and the two estimates after division by $`n^2`$ are at most $`1/t`$. Use that $`t`$ up to the next threshold. The difference ratio tends to zero, the sum ratio tends to $`1/2`$ by the trivial upper bound, and the size ratio tends to one. Finally adding or deleting $`o(\sqrt N)`$ elements to get the exact size changes either count by $`o(N)`$, as required.

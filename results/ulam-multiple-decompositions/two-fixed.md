# Two initially fixed positions in the sparser range

Use [the sparse estimate's parameters and score rule](two-sparse.md), with $`x_0\le x\le q+1`$ and $`q\ge7`$. Then $`(q-1)T\ge Z`$. We prove that every weight function admits a suitable order with
```math
 b_1=b_2=b_{q+1}=0,\qquad b_3=\cdots=b_q=b=(C-T)/(q-2).
```
Write $`E=Z-C+b=T+G+b`$. We have $`b\ge G`$ and $`T-b\ge G`$, so $`E\le2T`$ and $`E\le C-b`$. Indeed $`b\ge(q^2-3q-2)/(q-2)`$ and $`G\le1+\eta(q+1)`$. Also $`(q-1)T\ge C+T+G`$ gives $`T-b\ge(T+G)/(q-2)\ge G`$.

Call y exceptional when $`W(V\setminus\{y\})\lt E`$. Every other position has all increments at most $`C-b`$.

## Starting with a pair

Suppose the first pair P includes all exceptions and has at least three outside positions y with $`W(y\mid P)\le T`$. Use the score rule from step three. A one-step failure is impossible. For a longer failure the score run in (4) there has length d at least two. For $`2\le d\le q-3`$ its lower bound $`d(C-db)`$ is at least Z. By concavity it suffices to check the endpoints. The respective differences from Z are
```math
 (q-6)b-G,\qquad (q-5)T-b-G ,
```
both nonnegative.

For $`d=q-2`$ the run takes all positions but the final one after P. At least two of the selected positions have increment at most T over P, so their positive scores must use a prefix of length at least three, adding at least b each to the bound. We have
```math
 (q-2)T+2b\ge Z .
```
Indeed $`Z-(q-2)T`$ equals T at $`x_0`$ and then decreases faster than $`2b`$. At $`x_0`$, $`b=((q-3)T-G)/(q-2)`$ and $`(q-4)T\ge2G`$. This rules out all failures.

When there are no exceptions, the necessary pair P exists. From any pair close under adjoining y if there is a pair Q already present with $`W(y\mid Q)>T`$. No closure is V, since a listing from the starting pair by successive such adjunctions would cost more than $`(q-1)T\ge Z`$. If every pair had fewer than three low outside positions, each closure would have size at least $`|V|-2`$ after the first round. Any two such closures intersect in at least two positions. Choose a smallest closure U. Its intersection with any other closure is closed and contains a pair, so contains a closure of at least its size. Thus U lies in every closure. Starting with a pair containing its whole complement would reach V, a contradiction.

## Placing an exception third

Suppose there are one or two exceptions. Consider a first pair P containing all exceptions except one, y. We can force y into step three if $`W(y\mid P)\le C-b`$. Indeed, start the score rule at step four. Of the other remaining positions at most one has increment above T over P, because $`W(V\setminus\{y\})\lt E\le2T`$. Every such increment is below E.

A first failure must have $`j\ge4`$ and $`i\le j-2`$. If the run ending at j starts later than step four, the previous bounds apply. Otherwise put $`d=j-3`$. If $`i=2`$, the failing increment over P forces $`Q_j\lt E-T\le2b`$, hence $`j\ge q-1`$ and $`d\ge2`$. For $`i\ge3`$ we also have $`d\ge2`$. Formula (4) can lose at most b, since at most one positive score can come from prefix two. Such a loss is possible only for $`j\ge q-1`$, so $`d=q-4`$ or $`q-3`$. At the latter endpoint the surplus $`(q-5)T-b-G`$ is at least b. At the former it is
```math
 (q-6)(T+b)-G\ge b .
```
Thus forcing this step is valid.

It remains to find a start. If there is only y, try every outside pair P. If all fail the test to put y third, take the two positions of smallest successive increments starting from y. By increasing increments under this minimum rule,
```math
 C-b\lt W(P+y)\le W(y)+2(Z-W(y))/q .
```
Thus $`Z-W(y)\lt qE/(q-2)\lt3T`$. Start with any pair containing y. At most two remaining positions have increment above T, so at least three are low as required.

If there are two exceptions z and y, try all starting pairs z,t omitting y. If all fail, take t minimizing the increment over z,y. The same argument gives
```math
 C-b\lt W(zty)\le W(zy)+(Z-W(zy))/(q-1).
```
Thus $`Z-W(zy)\lt (q-1)E/(q-2)\lt3T`$, and z,y is a suitable starting pair.

## Three or more exceptions

Choose the first three positions so that at least three exceptions remain. Over this prefix at most one remaining position can have increment above T, since two such positions together would still omit an exception but have combined weight above $`2T`$. Choose two remaining exceptions with low increments there as the last two positions. Over the first pair at most one later position has increment above T by the same argument. In position $`q-1`$ put a remaining position of low increment over the pair. There is room since $`q\ge7`$. Fill the other slots arbitrarily.

Every required increment on an interval with positive total rate uses a set omitting at least one of the last two exceptions, hence has weight below $`E\le T+2b`$. The only smaller caps to check are T and $`T+b`$ for the final two positions over prefixes through length three, and $`T+b`$ at the preceding position over prefixes through length two. These follow by construction. This proves suitability.

# Uncrossing homogeneous transversal banks of a six-shore

Every inclusion-minimal cyclic six-shore in a smallest five-flow counterexample that becomes bipartite after two edge deletions, with the ten resulting socket owners pairwise at distance at least five, is split by a cyclic bond of width **seven through eleven**. The remaining crossing width-twelve alternative in the [unbalanced sign-change reduction](SIGN-CHANGES-AT-ORIGINAL-SOCKETS-OF-AN-UNBALANCED-SIX-SHORE.md#a-two-deletion-shore-of-either-balance) would violate the following compatibility theorem. It applies to arbitrarily many native vertices and any number of same-color defects.

## Compatibility of the three-socket traces

Let $`H`$ be a simple connected cubic fragment with six original sockets, four at $`U`$ and two at $`W`$ in a vertex signing. Suppose all $`m`$ monochromatic internal edges have both ends at $`U`$. Open them to form the bipartite graph $`F`$ and assume its socket owners are pairwise at distance at least five. For a split of $`H`$ into two connected parts containing cycles, its width means the number of internal crossing edges plus the smaller number of original sockets on either side. With the original sockets attached to a connected exterior, the smaller bank gives a physical bond of precisely that width.

Let $`X,Y`$ be connected banks with connected cyclic complements in $`H`$, each bank itself cyclic. Require each to contain three original $`U`$ sockets and no $`W`$ socket, to meet each defect in exactly one endpoint, and to have every boundary incidence on its inside at $`U`$. If $`X,Y`$ have the same width at most eighteen and contain different triples of the four original $`U`$ sockets, **there is a split of strictly smaller width**. In particular, when their width is the minimum over all such connected cyclic splits with no signing or terminal restrictions, their original three-socket traces must agree.

Suppose there is no smaller split. The two banks and their respective complements each have the stated physical width, since each contains three original sockets. An old socket owner lying in any of these banks must have both its native neighbors in that bank. Otherwise it is a leaf, since a connected cyclic bank has no isolated vertex. Moving that leaf reduces the physical width of the bank by one and preserves connectedness and a cycle on each side. The other bank acquires the leaf along a native crossing edge. This would give a smaller split.

Put $`A=X\cap Y`$ and $`D=H\setminus(X\cup Y)`$. Each has two original sockets. They are at $`U`$ in $`A`$ and at $`W`$ in $`D`$. Let $`j`$ count the defects for which $`X`$ and $`Y`$ contain the same endpoint. Then $`A`$ and $`D`$ each contain one endpoint of each of these $`j`$ defects and no other defect endpoint. No full defect belongs to either corner.

For any native set $`P`$ put $`\Delta(P)=|P\cap U|-|P\cap W|`$. Since $`X`$ is bipartite internally and all physical boundary incidences there are at $`U`$, its physical width is $`3\Delta(X)`$. Write the common width as $`3s`$, so $`\Delta(X)=\Delta(Y)=s`$ and $`s\le6`$. The same degree sum over $`H`$, counting its internal defects twice, gives
```math
             \Delta(H)=(2+2m)/3\ge2.
```
Indeed $`m`$ is a nonnegative integer and this expression is an integer, so $`m\ge2`$. Write $`t=\Delta(A)`$. Inclusion-exclusion gives $`-\Delta(D)=2s-\Delta(H)-t`$.

Every $`W`$ vertex of $`A`$ has all three neighbors in $`A`$. Every $`U`$ vertex of $`D`$ has all its proper neighbors in $`D`$, including the $`j`$ vertices where opening a defect removed one incidence. In the original fragment the smaller-corner physical widths therefore satisfy
```math
               d(A)=3t,\qquad d(D)=-3\Delta(D)+2j .
```
On $`D`$ the $`j`$ defect ends are its only boundary incidences at $`U`$. All other boundary incidences there lie at $`W`$. If either corner contains a cycle, its physical width is at least $`3s`$. Indeed the complement of $`A`$ in $`H`$ is the union of the connected complements of $`X,Y`$ with both original $`W`$ sockets in their intersection. Likewise the complement of $`D`$ is the union of $`X,Y`$ with both common original $`U`$ sockets in the intersection. Each complement is connected and contains a cycle. Any cyclic component of the corner has connected complement in $`H`$, because each other corner component touches the original connected complement. Its own physical width is no larger than the total corner width, with at most two old sockets on its side.

## The two forest bounds

The two old $`U`$ owners in $`A`$ each retain both native neighbors there by the leaf move. All four neighbors are distinct $`W`$ vertices by the separation in $`F`$. If $`A`$ is a forest with $`c_A`$ components, counting its internal edges at $`W`$ gives $`t=|A\cap W|+c_A`$. This is at least six. If the two owners are in different components, then $`c_A\ge2`$. If they are in one tree, their path has even length at least six. Its vertex three steps from the first owner is a $`W`$ outside the four endpoint neighbors, since the tree has no chord.

Likewise the two original $`W`$ owners in $`D`$ retain four distinct $`U`$ neighbors, none among the $`j`$ defect endpoints. If $`D`$ is a forest with $`c_D`$ components its internal edge count is $`3|D\cap U|-j`$, so
```math
              -\Delta(D)=|D\cap U|+c_D-j\ge6 .
```
For the inequality, if the owners lie in one tree the $`U`$ vertex three steps along their path differs from the four endpoint neighbors. Its distance at most three from the first old owner also excludes it from the defect endpoints. If they lie in different components the two components supply the needed additional count.

Thus $`t\ge s`$ whether $`A`$ is cyclic or a forest. If $`D`$ is cyclic, then its lower width gives
```math
       3s\le 6s-3\Delta(H)-3t+2j
           =6s-2-2(m-j)-3t ,
```
forcing $`t<s`$. If $`D`$ is a forest, then $`t\le2s-\Delta(H)-6<s`$ as $`s\le6`$. Both alternatives contradict the lower bound from $`A`$.

## Consequence for two bipartizing edges

Take the crossing width-twelve banks forced in the four-majority-socket case when no width-eleven-or-smaller cyclic bond splits the original six-shore. They satisfy all hypotheses with $`m=2`$, $`s=4`$ and different old triples. The strict descent produces a split of width at most eleven. The six-majority-socket case already satisfies this bound, as do both balanced profiles. Every bank obtained is a proper cyclic subset of the initial minimal cyclic six-shore. Its physical width is therefore at least seven. This descent applies to a separated two-deletion six-shore. Further reductions would have to handle the resulting shores, whose number of sockets can exceed six.

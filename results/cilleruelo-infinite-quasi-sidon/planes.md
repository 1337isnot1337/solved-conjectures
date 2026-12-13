# The plane used for reading words

This part of the [construction](README.md) explains how one plane can carry different information for each possible partner. We give the details because the number of labels will grow, while the proportion of available points we can afford to spend must stay bounded below.

## Simultaneous projections

In a plane over a large prime field $`\mathbb F_P`$ take one direction $`d_i=s_i(1,m_i)`$ per label, with distinct slopes and nonzero multipliers. Interpret a coordinate in the field as a real number modulo one by dividing its least nonnegative representative by $`P`$. The following property is available for any fixed finite label set and accuracy $`\rho\gt0`$, for all sufficiently large primes $`P`$.

For each $`i`$, prescribe an arbitrary point of the real two-dimensional torus for each partner $`j\ne i`$. There exists a single $`v\in\mathbb F_P^2`$ whose coordinates in **every** ordered basis $`(d_i,d_j)`$ approximate the prescribed pair to accuracy $`\rho`$ in each circle. The directions can be fixed before any targets are given.

To prove this, use $`v=(0,t)`$. The coefficients of $`t`$ in the bases are
```math
 \frac{-1}{s_i(m_j-m_i)},\qquad \frac{1}{s_j(m_j-m_i)}\qquad(j\ne i).
```
For fixed $`i`$ these rational functions in formal variables are linearly independent over the rationals. Vary the $`s_j`$ first to kill the coefficients in the second list, then vary each $`m_j`$ in the first list. Any fixed finite collection of nonzero integer relations can thus be avoided simultaneously for every $`i`$ over large prime fields. After clearing denominators there are only finitely many nonzero polynomials to avoid, including the slope and multiplier conditions. Each polynomial of degree $`d`$ vanishes on at most a fraction $`d/P`$ of the tuples, by induction from the univariate root bound.

For each $`i`$ the average over $`t`$ of any nonconstant Fourier monomial in the scaled coordinates vanishes if its frequency relation is avoided. For the given accuracy it suffices to do this for finitely many frequencies. Cover the torus of all the coordinates by a finite fine grid, take nonnegative continuous functions of positive integral supported in small neighborhoods of the grid points, and approximate them uniformly by trigonometric polynomials to less than half their respective integrals. The averages of the functions are then positive. Choosing the grid and neighborhoods small enough proves the property. In particular the size threshold does not depend on the length of a list of requests for different points $`v`$.

## Points in the plane

Use the [finite coding lemma](roles.md) for the stage width $`W`$, the required finite range of tags, and an error tending to zero with $`W`$. Write $`M,Z`$ for its parameters. The direction index is the principal label together with the stage number modulo three. Use disjoint direction lists for these three classes. At a change of plane there can also be directions used only for a full line in a neighboring stage. Give these separate indices.

A mark at level $`n`$ within the stage, with its fixed word $`w\in I_n`$, progression index $`x`$ and labels, has two additional independent parameters
```math
 0\le z\lt Z,\qquad 0\le r\lt\left\lfloor\frac{\delta P}{M 2^n}\right\rfloor,\qquad \delta=10^{-13}.
```
All parameters here are integral. Its point is $`v+r d_i`$, where the offset $`v`$ is chosen by simultaneous projection for that mark before varying $`r`$. Take $`\rho=\delta/(M2^W)`$ and $`P`$ large enough that all displayed upper bounds for the counts of $`r`$ are at least 2. Thus the number of choices in the plane is between two absolute positive constants times $`P/2^n`$.

We next specify the targets for the offset in each partner basis. They are given in the order of the two roles below, interchanging the coordinates when necessary. After adding the points and multiplying the scaled coordinates by $`M`$, the error from both approximations and the travel $`r d_i`$ in the coordinate belonging to a mark at level $`n`$ is at most $`3\delta 2^{-n}`$. Distances after this multiplication are modulo $`M`$. The other mark's travel is along its own axis. The points are packed into the integers by $`(u,v)\mapsto u+2Pv`$, using least nonnegative representatives. The integer sum gives both field-coordinate sums.

## In one stage

Take distinct principal labels, ordered in a fixed manner to give the roles $`X,Y`$. Write the words as $`w\in I_a`$ and $`v\in I_b`$ in that order. Here $`v`$ denotes a word, not a plane offset. Usually take the tags of the two roles to be 1 and 2. In a stage with two label positions take the tags to be the secondary labels. The unordered pair of tags is known. We omit pairs with equal secondary labels in such a stage.

Define two binary fractions for a word $`w\in I_a`$. Write $`w_j`$ for bit $`j`$, starting at the least significant bit. For $`0\le j\lt a`$, the bit at place $`2^{-j-1}`$ in $`E(w)`$ is $`w_{2j}`$ exclusive-or $`(j\bmod 2)`$. For $`O(w)`$ use $`w_{2j+1}`$ with the same alternating mask. In both fractions set the bit at place $`2^{-a-1}`$ to 1 and all later bits to zero. This last 1 indicates the level.

The targets multiplied by $`M`$ are
```math
 X_{a,i}(z)+(0,O(w)/4),\qquad
 Y_{b,j}(z')+(E(v)/4,0),
```
where the two maps are from the coding lemma and $`i,j`$ here denote the tags. These prescriptions do not need the other word, the other tag or the other scale. They are independent of the progression indices. All terms except the two fractions are integers. Rounding each sum coordinate to the nearest integer modulo $`M`$ gives the sum in the coding lemma. The residuals give $`E(v)`$ to error at most $`12\delta 2^{-a}`$ and $`O(w)`$ to error at most $`12\delta 2^{-b}`$.

Suppose the integer $`w+v`$ has been read. Its size gives $`k=\max(a,b)`$ by $`4^k\le w+v\lt4^{k+1}`$. If the levels differ the sum is below $`(3/2+3/8)4^k`$, whereas equal levels give at least $`2\cdot4^k`$. Hence the code tells us which level is larger, and also assigns the tags.

If $`a\ge b`$, we read $`E(v)`$ exactly because its grid spacing among levels at most $`a`$ is $`2^{-a-1}`$. Its terminal bit gives $`b`$. We now show the coarser observation of $`O(w)`$ distinguishes all relevant prefixes of length $`b`$. Among candidate words we have $`|w-\tilde w|=|v-\tilde v|\lt4^b`$, so the integers obtained by dropping the first $`2b`$ low bits of $`w,\tilde w`$ differ by at most one. If the first $`b`$ fraction bits differ, two fractions closer than $`2^{-b-3}`$ would have to be in neighboring cells of length $`2^{-b}`$, with the next three bits 111 and 000 respectively. This is impossible. If any of those three places is terminal or beyond it, that place agrees. Otherwise a change in all three selected bits of two consecutive integers forces the first two selected bits, before masking, to be equal within each integer. Indeed the carry in adding 1 changes a string of trailing ones and the first zero. The alternating mask makes those first two selected bits different. This proves separation, with ample margin for the stated errors.

Thus we have the low $`b`$ even-position bits of $`v`$ and the low $`b`$ odd-position bits of $`w`$. Successive subtraction from $`w+v`$, starting with the units bit and carrying as usual, supplies the missing bit at each of the first $`2b`$ positions. Since $`v\in I_b`$, these positions determine $`v`$, then $`w`$. This includes $`b=0`$. If $`b\gt a`$, first read $`O(w)`$ and then use the same separation argument for $`E(v)`$ and the first $`a`$ bits. Again both words follow.

With both scales known, the coding lemma recovers $`z,z'`$. The upper part of the integer sum, with the words and shifts removed, gives the progression indices by coprimality as detailed in the [main proof](README.md). The offsets are now fixed, and subtraction gives the travel parameters by linear independence of the directions. Only the exceptional pairs in the coding lemma have been omitted in this step.

For fixed labels, word and progression index, all the points of one mark are distinct. Indeed project against any other principal label in this stage. Different $`z`$ give different integer cells by injectivity in the coding lemma, with the same fractional shift and negligible travel. For fixed $`z`$ the travel parameters are distinct modulo $`P`$.

## Consecutive stages

Use the earlier direction first. For a common active plane the targets multiplied by $`M`$ are
```math
 (z+\tau(w,x),0),\qquad (0,z').
```
Here $`\tau`$ is from the [transition argument](joins.md) for the two principal labels. The older direction index tells the younger mark which prescription to use, and conversely. For the omitted early levels of the older stage take any value in $`[1/4,1/2]`$. The first coordinate determines $`z`$ and gives $`\tau`$ to error at most $`3\delta 2^{-n}`$ at the old level $`n`$. The second gives $`z'`$. There is no wrap ambiguity because the fractional part of the first target lies in $`[1/4,1/2]`$, and the second is read by nearest-integer rounding modulo $`M`$. By the transition argument both words and progression indices follow. Subtract the known offsets to read the travel parameters.

At a switch of active plane, the older mark is active in the old plane and the younger uses a full line there, with direction index specific to its principal label. Thus the first coordinate in the old plane still gives $`z,\tau`$, with zero contribution from the other line. In the new plane the older mark uses a full line and the younger is active. Take the younger target as above using **its own** grid size. Its coordinate gives $`z'`$. After reading the words and indices, subtraction in the respective planes determines both line parameters and both travel parameters. Each full line goes through zero.

The preceding, current and following stages have different classes modulo three. Thus all the requests concerning one offset use distinct partner directions, and the simultaneous projection property applies.

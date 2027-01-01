# Redrawing nine or ten colours of a Steiner system

This applies the [square estimate](README.md) at the prescribed root. The support comparison follows [Krystian Boruszewski’s redraw argument at orders 51 and 52](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/steiner-redraws.md). The square bounds below also use the ordinary edges of the old matchings.

Let a Steiner triple system on 33 points have $`P`$ Pasch configurations. Adjoin the root $`0`$. For distinct ordinary points $`x,y`$ write $`x*y`$ for the third point of their block. Match $`0`$ with $`d`$ and match each $`x\ne d`$ other than the root with $`d*x`$ to form colour $`d`$. Redraw the union of any $`r`$ colours as $`r`$ perfect matchings in any way. Name the new colours by their root mates, still the same set $`C`$ of $`r`$ points. Write $`U`$ for the $`33-r`$ retained colours.

A Pasch consists of four blocks on six points, of the form $`axu,ayv,bxv,byu`$. The three opposite pairs are $`ab,xy,uv`$. See [Grannell and Lovegrove, section 1](https://grannell.net/Papers/maxpasch.pdf) for the definition and the existence of systems without Pasches at order 33. Write $`P_{UU},P_{UC}`$ for counts of incidences of Pasches with opposite pairs of the indicated colour classes. Their sum is at most $`3P`$. In the old factorization each colour pair has a root square. Every other square for colours $`a,b`$ gives a Pasch as above, uniquely determined in either direction by the square with its colour pair, or by the Pasch with its chosen opposite pair $`ab`$.

Let $`m`$ be the number of distinct forbidden triples after the redraw, $`n_2`$ the number carrying exactly two labels and $`S`$ the sum of the square counts over colour pairs. Write $`\lambda`$ for the number of ordinary edges in redrawn matchings that keep their original colour after the naming by root mates. Put $`t=16r-r(r-1)`$. Then

```math
m\le176+16r-\lambda,\qquad n_2\ge t-\lambda.
```

Indeed only the $`16r-\lambda`$ edges that change colour can introduce new triples. At least $`t`$ old blocks contain exactly one point of $`C`$ by counting the $`16r`$ incidences with $`C`$ and subtracting twice the $`\binom r2`$ pairs. These blocks retain two labels each, and any third label costs one of the $`\lambda`$ unchanged edges. The same reasoning shows that at most $`2\lambda`$ mixed colour pairs have a root square. For retained $`a`$ and redrawn $`d`$ such a square forces the new colour $`d`$ to pair $`a`$ with $`a*d`$.

## Root hexagons

For fixed $`d\in C`$ denote its new matching by $`D`$. If $`a\in U`$ gives a root hexagon with $`d`$, it runs

```math
0,\ d,\ a*d,\ c,\ D(a),\ a,\ 0.
```

Here $`c=a*D(a)`$ belongs to $`C`$ as the old colour of the redrawn edge $`\{a,D(a)\}`$. It differs from $`d`$ on this hexagon. Also $`D(c)=a*d`$ determines $`a`$. Thus at most $`r-1`$ retained partners per redrawn colour give a root hexagon. Every mixed pair with seven squares must have a root square or a root hexagon. In particular at least $`r(34-2r)-2\lambda`$ mixed pairs have at most six squares. Adding the retained and redrawn pairs gives

```math
S\le3696-6\binom{33-r}{2}-r(34-2r)+2\lambda+P_{UU}.
```

## Counting pairs of ordinary edges

For each $`d\in C`$ there are 16 ordinary edges of $`D`$. Two such edges can form a square with at most two retained colours, one per possible pairing across them. Count one per pair provisionally, thus $`120r`$ in all. There are two deductions.

* At least $`t-\lambda`$ pairs have the same old colour. Indeed, among the edges whose colour changes, there are at most $`r(r-1)`$ ordered classes of old and new colours, and $`h`$ edges in a class give at least $`h-1`$ pairs. Remove the provisional count for **all** pairs with the same old colour. Any actual square on such a pair with retained colour $`a`$ is an old nonroot square between $`a`$ and that old colour. Adding them back costs at most $`P_{UC}`$, since the two old edges determine their current matching.
* For each edge $`e=\{x,y\}`$ changing from colour $`p=x*y`$ to $`d`$, pair it with the edge $`f`$ of $`D`$ incident to $`p`$. This is another ordinary edge and has old colour $`q\ne p`$. No retained colour can make a square across the pair. Such a colour would pair $`p`$ with $`x`$ or $`y`$, forcing the other edge of that colour to meet the root. Each unordered pair here is counted once. A second orientation would mean $`q\in e`$, whence $`e`$ and $`f`$ would both contain $`p*q`$. So these are $`16r-\lambda`$ further deductions.

For distinct old colours, any second square across the same pair gives an old nonroot square between the two retained colours, using the two cross pairings. This costs at most $`P_{UU}`$. The two remaining edges of that four-set recover the pair of redrawn edges, so there is no repetition. Adding the root squares, the retained pairs and the pairs within $`C`$ now gives

```math
S\le \binom{33-r}{2}+7\binom r2+88r+r(r-1)
        +4\lambda+2P_{UU}+P_{UC}.
```

## Substitution

Apply $`m-0.045n_2+0.0165S+137281p\ge365.55`$. In each case the resulting coefficient of $`\lambda`$ on the left is negative, so the worst upper bound on the cost before $`137281p`$ is at $`\lambda=0`$.

| Redrawn colours | Square bound | Sufficient incidence bound | Sufficient Pasch bound for any set | Cost at incidence limit |
| ---: | --- | --- | --- | ---: |
| 9 | $`1896+2\lambda+P_{UU}`$ | $`P_{UU}\le1060`$ | $`P\le353`$ | 365.534 |
| 10 | $`1538+4\lambda+2P_{UU}+P_{UC}`$ | $`2P_{UU}+P_{UC}\le443`$ | $`P\le73`$ | 365.5365 |

The last sufficient bounds follow from $`P_{UU}\le3P`$ and $`2P_{UU}+P_{UC}\le6P`$. In particular the second row covers every redraw of ten colours of any anti-Pasch system at order 33. In that case the cost is at most $`358.227`$.

### Choosing the colours

For at most **676 Pasches** one can fix nine colours in advance and then allow every redraw of them. Indeed a uniform choice leaves both endpoints of a given opposite pair untouched with probability $`24\cdot23/(33\cdot32)`$. The expected $`P_{UU}`$ is less than 1061, so the first incidence bound is attainable.

For at most **107 Pasches** there is such a choice of ten colours. Give each colour degree equal to its number of occurrences in opposite pairs, with multiplicity. The sum of degrees is $`6P\le642`$, and the sum on retained colours is $`2P_{UU}+P_{UC}`$. Redraw ten colours of degree at least 20 if possible. This leaves at most 442. Otherwise include every colour of degree at least 20 and fill arbitrarily to ten. At most $`23\cdot19=437`$ remain.

The proofs in [WildRedrawSquares](../WildRedrawSquares.lean), [WildRedrawTen](../WildRedrawTen.lean) and [WildRedrawSelect](../WildRedrawSelect.lean) use ordinary squares directly. [WildSupportRedraw](../WildSupportRedraw.lean) gives counts assuming the estimate, including the order of quantifiers in the choice of colours. The correspondence with Pasches above is a written argument.

[The example check](steiner_redraws.py) uses [Bose's construction](https://www.eecs.uottawa.ca/~lucia/courses/7160-17/slides/04SteinerTripleSystems.pdf#page=11) on the midpoint quasigroup modulo 11. It verifies that each of the 528 original colour pairs has only the root square, so the system has no Pasches. In the example all 160 ordinary edges of ten chosen colours change colour. It attains $`m=336`$ and $`n_2=70`$, with 323 squares. The check uses only the Python standard library.

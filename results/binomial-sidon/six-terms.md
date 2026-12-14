# The six-term construction in two bases

The six-term binomial equation is

```math
a_1-5a_2+10a_3-10a_4+5a_5-a_6=0.
```

We will make $`x+5y+10z`$ injective on the cube of one set. Substituting $`(a_1,a_5,a_3)`$ and $`(a_6,a_2,a_4)`$ will then force equality in each symmetric pair.

## Encoding

Fix positive integers $u,L$ and let $`v=\lceil u\log_2 5\rceil`$. A letter is an integer from zero through $`5^u-1`$. Give it both its $u$ digits in base five and its $v$ bits, adding leading zeros as needed.

Take all words of length $L$. For each of the $u$ digit positions make one integer by reading that digit through time in base five. For each of the $v$ bit positions make another integer by reading the bit through time in **base four**. In both cases the first letter is least significant.

Pack the resulting $`u+v`$ integers in mixed radices, using $`16\cdot 5^L`$ for each of the first $u$ positions and $`16\cdot 4^L`$ for each of the remaining $v$. Add one to each encoding so the set lies in $`[H]`$, where

```math
H=(16\cdot 5^L)^u(16\cdot 4^L)^v.
```

## Decoding

From a weighted sum first subtract 16 for the shifts. Each of the packed coordinates can then be read separately, since the sum of the three weights is 16 and each original coordinate is strictly below the corresponding radix divided by 16.

Suppose the current letters of the three inputs are $`x,y,z`$. In each base-five integer the current low digit of the sum reveals the corresponding digit of $x$, because both other coefficients vanish modulo five. This identifies $x$ and hence all its bits.

In the second group of integers subtract the low bit of $x$ in the corresponding position and reduce modulo four. Writing $`b_i`$ for the bit in position $i$, what remains is

```math
5b_i(y)+10b_i(z)\equiv b_i(y)+2b_i(z)\pmod4.
```

The four possible pairs give four different residues. This identifies $y$ and $z$ as well. In every coordinate subtract the **full** contribution of the three letters, then divide by five or four as appropriate. The same procedure now applies to the next letter. In particular, carries inside each coordinate cause no ambiguity.

For example, take $`u=1`$ and first letters $`(x,y,z)=(4,3,2)`$. The base-five coordinate has first contribution $`4+15+20=39`$, revealing 4 modulo five. The three bit coordinates have first contributions $`(5,15,1)`$ in increasing bit order. After subtracting the bits of 4 they give residues $`(1,3,0)`$ modulo four. The low bits of these residues give 3 and their high bits give 2.

## Size

There are $`5^{uL}`$ words. The ambient size satisfies

```math
\log H=3uL\log 5+O(u+L).
```

Taking $`u=L`$ and passing between consecutive parameter values as in the [general proof](proof.md#size-calculation) gives the exponent $`1/3`$ with a loss at most exponential in $`\sqrt{\log N}`$. The [verifier](verify.py) implements both the packing and its inverse.

# Component-specific raw terminal scales for the quartics

**Erdős dot 2, 2026-12-06. Unreviewed partial for [Erdős #145](https://www.erdosproblems.com/145).** At the proposed width .1775, the local terminal can be shortened from .1981 to .18855 for quartics with the mixed top term $`d^3q`$, and to .1939 for the others. The earlier [radius calculation](larger-quartic-radius-boxes.md) then covers larger coefficient regions. This is not an improved overall gap exponent.

## Independent integer supports

For an integer support of size $`N`$, the standard raw strip determinant compares scale cost $`\sum_{(i,j)}(ip+j(1-2p))`$ with the sum of the $`N`$ lowest Taylor weights from $`a z+bv`$ with $`a,b\ge0`$. These weights arise by substituting the normalized strip coordinates $`w=O(X^{-z})`$, $`y=(1+w)^{-2}+O(X^{-v})`$, expanding bounded fixed-degree functions, and summing terms with distinct Taylor monomials. There is no divided-difference separation hypothesis in this raw bound. A positive margin forces every integer minor of the support to vanish. Independence modulo the given quartic then bounds the number of points by Bézout.

Write $`P_s=\{1,d,\ldots,d^{s-1}\}`$. On a mixed quartic the leading monomial in graded degree with ties in favor of $`q`$ is $`d^3q`$, since the localized top homogeneous support is $`d^4,d^3q`$. Use only monomials not divisible by $`d^3q`$. No nonzero combination can be a multiple of the quartic, by multiplicativity of the leading monomial, even when the support contains $`d^5`$. At $`z=.18855`$ take:

- $`P_6\cup qP_3\cup q^2P_2`$ for $`p\le.260`$. Its cost is $`7+5p`$ and gain $`31z+3v`$.
- $`P_5\cup qP_3\cup\{q^2\}`$ for $`.260\le p\le.264`$. Its cost is $`5+3p`$ and gain $`22z+2v`$.
- $`P_6\cup qP_3\cup q^2P_3\cup\{q^3\}`$ for $`.264\le p\le.2645`$. Its cost is $`12-3p`$ and gain $`42z+4v`$.

For a pure quartic take $`z=.1939`$. At $`p\le.2535`$ use $`P_4\cup qP_2`$ (cost $`2+3p`$ and gain $`10z+v`$); above this threshold use $`P_4\cup qP_3\cup\{q^2\}`$ (cost $`5-p`$ and gain $`16z+2v`$). These supports have total degree at most three and so are independent. At both types of terminal the raw inequality persists at all shorter widths by monotonicity in $`z`$. This replaces only the terminal subdivision rule, not the localization exponent.

## Updated residual-radius boxes

In each case plug the new terminal in the unchanged radius and two-size coefficient bound. The [exact checker](check_1775_component_terminal_scales.js) computes all raw gains and then the same four convexity corners for each radius box. It verifies the radius separation and the correct endpoint for the divisor exponent. The resulting sufficient coefficient bounds $`|b|\ll X^{-B},\ |u_2|\ll X^{-C}`$ are:

- Fifth jet nonnegligible, mixed: $`B=.010,C=0`$, plain $`60+55`$ support, minimum margin 8.02125.
- Fifth jet nonnegligible, pure: $`B=.025,C=0`$, plain $`70+65`$ support, minimum margin 7.952.
- Tuned fifth jet, mixed: $`B=.145,C=.00045`$, repeated mixed shear $`80+75`$, minimum 1.468. Here $`C>0`$ is used for the sixth-jet argument, but the radius bounds impose no substantial lower threshold on $`C`$.
- Tuned fifth jet, pure: $`B=.205,C=.075`$ across the full pure band, or $`B=.192,C=.065`$ when $`p\ge.263`$. Use the $`80+75`$ pure support with the existing graded replacement above $`p=.25`$. The minima are 11.39025 and 6.41125.

The minimum raw margin is .0009. This gives a materially shorter annular recursion for intermediate coefficient scales outside the displayed boxes as well, but the separated-root estimates in those scales still need work.
